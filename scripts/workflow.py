#!/usr/bin/env python3
"""SilicaMine workflow controller (issue-label state machine).

Stages are encoded as GitHub labels:

    stage:0-direction   direction / background
    stage:1-survey      theme candidate survey (issue registered)
    stage:2-novelty     G0 novelty check
    stage:3-mining      G0-G5 execution (branch + PR)
    stage:4-review      independent review
    stage:done          merged / closed

Auxiliary labels: status:blocked, status:needs-human, kind:theme, kind:task,
area:*, priority:*.

Authentication: GITHUB_TOKEN or GH_TOKEN (repo scope).  Without a token the
read-only commands (`issues`, `prs`, `next`, `board`, `tick`, `check`,
`dispatch`, `labels --dry-run`) still work on a public repository; the write
commands (`labels`, `set`, `create`) require a token or `--dry-run`.

Usage:
    python3 scripts/workflow.py board
    python3 scripts/workflow.py issues
    python3 scripts/workflow.py next --json
    python3 scripts/workflow.py tick
    python3 scripts/workflow.py set 12 2
    python3 scripts/workflow.py create --title "[theme] ..." --body-file body.md
    python3 scripts/workflow.py dispatch 12
    python3 scripts/workflow.py check anytime-refinement
    python3 scripts/workflow.py labels --dry-run
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORKFLOW_DIR = ROOT / "research" / "workflow"
API = "https://api.github.com"

STAGES = [
    ("stage:0-direction", "0 direction", "方向性・背景の検討"),
    ("stage:1-survey", "1 survey", "テーマ候補調査と issue 登録"),
    ("stage:2-novelty", "2 novelty", "新規性確認（G0）"),
    ("stage:3-mining", "3 mining", "G0–G5 実施（ブランチ + PR）"),
    ("stage:4-review", "4 review", "独立査読とマージ"),
    ("stage:done", "done", "完了"),
]
STAGE_INDEX = {name: i for i, (name, _, _) in enumerate(STAGES)}

# How many stage-3/stage-4 items may be in flight at once.  Every one of them
# can run `lake build`; more than two concurrent Mathlib builds exhaust the
# reference host (observed: 7.7 GB / 4 cores, full swap, OOM-killed builds and
# hour-long imports).  Override with SILICAMINE_WIP_LIMIT.
WIP_LIMIT = int(os.environ.get("SILICAMINE_WIP_LIMIT", "2"))
STAGE_NAMES = [name for name, _, _ in STAGES]

LABELS = [
    # stage labels
    ("stage:0-direction", "1d76db", "Stage 0: direction / background"),
    ("stage:1-survey", "5319e7", "Stage 1: theme candidate survey"),
    ("stage:2-novelty", "b60205", "Stage 2: novelty check (G0)"),
    ("stage:3-mining", "0e8a16", "Stage 3: G0-G5 execution (branch + PR)"),
    ("stage:4-review", "fbca04", "Stage 4: independent review"),
    ("stage:done", "6a737d", "Done: merged / closed"),
    # status
    ("status:blocked", "d93f0b", "Blocked; do not dispatch"),
    ("status:in-progress", "1d76db", "Claimed by an agent; do not dispatch again"),
    ("status:needs-human", "e99695", "Needs a human decision"),
    # kind
    ("kind:theme", "c5def5", "Theme candidate"),
    ("kind:task", "bfd4f2", "G0-G5 implementation task"),
    # area
    ("area:core", "f9d0c4", "Core circuit / refinement"),
    ("area:arith", "fef2c0", "Arithmetic"),
    ("area:protocol", "c2e0c6", "Protocols / CDC"),
    ("area:approx", "d4c5f9", "Approximate arithmetic / timing"),
    ("area:spec", "e6e6e6", "Specification / RTL bridge"),
    ("area:tooling", "ededed", "Tooling / workflow"),
    # priority
    ("priority:high", "b60205", "High priority"),
    ("priority:normal", "fbca04", "Normal priority"),
    ("priority:low", "0e8a16", "Low priority"),
]

AGENTS = {
    "stage:0-direction": "general",
    "stage:1-survey": "explore",
    "stage:2-novelty": "general",
    "stage:3-mining": "general",
    "stage:4-review": "general",
}


# ---------------------------------------------------------------------------
# GitHub plumbing
# ---------------------------------------------------------------------------

def token() -> str | None:
    for var in ("GITHUB_TOKEN", "GH_TOKEN"):
        value = os.environ.get(var)
        if value:
            return value
    # Fall back to an authenticated `gh` CLI, if present.
    gh = shutil.which("gh")
    if gh is None:
        candidate = Path.home() / ".local" / "bin" / "gh"
        gh = str(candidate) if candidate.exists() else None
    if gh is None:
        return None
    try:
        out = subprocess.run(
            [gh, "auth", "token"], capture_output=True, text=True, timeout=10
        )
        if out.returncode == 0 and out.stdout.strip():
            return out.stdout.strip()
    except (FileNotFoundError, subprocess.SubprocessError):
        pass
    return None


def repo() -> str:
    explicit = os.environ.get("GITHUB_REPOSITORY")
    if explicit:
        return explicit
    try:
        url = subprocess.check_output(
            ["git", "remote", "get-url", "origin"], cwd=ROOT, text=True
        ).strip()
    except (subprocess.CalledProcessError, FileNotFoundError):
        return "kyama17/SilicaMine"
    m = re.search(r"github\.com[:/]([^/]+/[^/.]+)(?:\.git)?$", url)
    return m.group(1) if m else "kyama17/SilicaMine"


def api(method: str, path: str, payload: dict | None = None) -> object:
    url = API + path
    data = None if payload is None else json.dumps(payload).encode()
    headers = {
        "Accept": "application/vnd.github+json",
        "User-Agent": "SilicaMine-workflow",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if token():
        headers["Authorization"] = f"Bearer {token()}"
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            body = resp.read().decode("utf-8", "replace")
            return json.loads(body) if body else None
    except urllib.error.HTTPError as exc:
        detail = exc.read().decode("utf-8", "replace")[:500]
        raise SystemExit(f"GitHub API {method} {path} failed: {exc.code} {detail}")


def need_write(dry_run: bool) -> bool:
    if dry_run:
        return False
    if not token():
        raise SystemExit(
            "write operation needs GITHUB_TOKEN (or GH_TOKEN); use --dry-run to inspect"
        )
    return True


# ---------------------------------------------------------------------------
# Remote state
# ---------------------------------------------------------------------------

def fetch_issues(state: str = "open") -> list[dict]:
    issues = api("GET", f"/repos/{repo()}/issues?state={state}&per_page=100")
    return [i for i in issues if "pull_request" not in i]


def fetch_prs(state: str = "open") -> list[dict]:
    return api("GET", f"/repos/{repo()}/pulls?state={state}&per_page=100")


def labels_of(item: dict) -> list[str]:
    return [l["name"] for l in item.get("labels", [])]


def stage_of(labels: list[str]) -> str | None:
    for name, _, _ in reversed(STAGES):
        if name in labels:
            return name
    return None


def priority_key(labels: list[str]) -> int:
    if "priority:high" in labels:
        return 0
    if "priority:normal" in labels:
        return 1
    if "priority:low" in labels:
        return 2
    return 1


def selectable(item: dict) -> bool:
    labels = labels_of(item)
    return not ({"status:blocked", "status:needs-human", "status:in-progress"} & set(labels))


def stage_order(stage: str | None) -> tuple[int, int]:
    """Stage is only a tiebreaker; stage 0 (long-term direction) is last."""
    idx = STAGE_INDEX.get(stage or "stage:1-survey", 1)
    return (1 if idx == 0 else 0, idx)


def in_progress(items: list[dict]) -> list[dict]:
    """Items an agent is actually working on (blocked ones are not counted)."""
    out = []
    for item in items:
        labels = set(labels_of(item))
        if "status:in-progress" not in labels:
            continue
        if {"status:blocked", "status:needs-human"} & labels:
            continue
        out.append(item)
    return out


def heavy_in_progress(items: list[dict]) -> list[dict]:
    """Mining/review items, the ones that actually build and run Lean."""
    return [i for i in in_progress(items)
            if stage_of(labels_of(i)) in ("stage:3-mining", "stage:4-review")]


def choose_next(issues: list[dict], prs: list[dict],
                max_heavy: int | None = None) -> dict | None:
    limit = WIP_LIMIT if max_heavy is None else max_heavy
    if limit >= 0 and len(heavy_in_progress(issues)) >= limit:
        # Do not pile more Lean builds onto a saturated host: Mathlib imports
        # at 7.7 GB / 4 cores with a full swap already take an hour and have
        # been OOM-killed.
        return None
    candidates = [i for i in issues if selectable(i)]
    # Order: priority, then issue number, then stage (stage 0 last on a tie).
    candidates.sort(key=lambda i: (
        priority_key(labels_of(i)),
        i["number"],
        *stage_order(stage_of(labels_of(i))),
    ))
    if candidates:
        return {"kind": "issue", **candidates[0]}
    reviews = [p for p in prs if "stage:4-review" in labels_of(p) and selectable(p)]
    if reviews:
        reviews.sort(key=lambda p: p["number"])
        return {"kind": "pr", **reviews[0]}
    return None


# ---------------------------------------------------------------------------
# Agent dispatch
# ---------------------------------------------------------------------------

def dispatch_prompt(item: dict) -> str:
    labels = labels_of(item)
    stage = stage_of(labels)
    num = item["number"]
    title = item.get("title", "")
    kind = item.get("kind", "issue")
    agent = AGENTS.get(stage or "", "general")
    body = (item.get("body") or "")[:4000]

    common = f"""\
SilicaMine workflow item: {kind} #{num} "{title}"
Stage: {stage or "(unlabeled; treat as stage 0/1 triage)"}
Suggested agent: {agent}
URL: {item.get('html_url','')}

Git hygiene: for stage 0-2 work, run `git switch main` first and never commit
to another task's branch; stage-3 work uses its own `task/<id>` branch.

Work the item according to `docs/workflow.md` and `AGENTS.md`.  The label
`stage:*` is the source of truth; when the stage's exit criteria are met,
move the label with:

    python3 scripts/workflow.py set {num} <stage-number>

Before starting any work, claim the item so the monitor does not dispatch it
twice:

    python3 scripts/workflow.py claim {num}

If you are blocked, add `status:blocked` (and `status:needs-human` when a
decision is required) and post the reason as a comment.

Item body (truncated):
---
{body}
---
"""

    per_stage = {
        "stage:0-direction": """\
Stage 0 (方向性の検討):
- Follow Morihata's memo: background → technical challenge → prior art → idea.
- Produce 3–5 candidate directions, each with the challenge, the closest
  prior art, and a first lemma that would show the idea is feasible.
- Promote the chosen candidates to stage 1 issues (one issue per candidate).
""",
        "stage:1-survey": """\
Stage 1 (テーマ候補調査):
- Survey the literature with live APIs (arXiv, OpenAlex, Crossref) and the
  local registry (`python3 scripts/mine_map.py check "<topic>" --external`).
- Fill the theme template: 背景 / 技術的課題 / 着想 / 先行研究 / 関連研究 /
  新規性の確実さ / kill criterion / first lemma / venue / size.
- Do not claim novelty yet; that is stage 2.
""",
        "stage:2-novelty": """\
Stage 2 (新規性確認):
- Write `research/tasks/<id>/G0_novelty.md` with the query log, prior-art
  table and an explicit classification (verified-novel-candidate /
  REFORMALIZATION / DUPLICATE / engineering).
- State what would falsify the claim (確実な新規性, per the memo).
- Create `contract.json` and `blueprint.md`; abort on DUPLICATE.
- Move to stage 3 only if the contract lint passes.
""",
        "stage:3-mining": """\
Stage 3 (G0–G5 実施):
- Work in an isolated branch/worktree (`task/<id>`); freeze definitions.
- G2: `lake env lean research/tasks/<id>/sketches/Skeleton.lean`.
- G3: `lake build`, `bash scripts/verify.sh`.
- G4: `python3 scripts/audit_runner.py research/tasks/<id>` (vacuity + ≥3
  killed mutants).
- G5: registry, lemma index, paper section, dashboards.
- Open a PR with the template and move the issue to stage 4.
""",
        "stage:4-review": """\
Stage 4 (査読):
- Act as an independent reviewer with a fresh context: do not edit the proofs.
- Check: contract fidelity, frozen definitions, `verify.sh`, audit vacuity and
  mutant kills, paper claims vs index, and the introduction test from the memo
  (background / challenge / prior art / idea / result / novelty).
- Request changes (comment + `status:needs-human`) or approve and merge.
- After merge, set `stage:done` and close the issue.
""",
    }
    return common + "\n" + per_stage.get(stage or "", per_stage["stage:0-direction"])


# ---------------------------------------------------------------------------
# Commands
# ---------------------------------------------------------------------------

def cmd_labels(args: argparse.Namespace) -> None:
    existing = {l["name"]: l for l in api("GET", f"/repos/{repo()}/labels?per_page=100")}
    for name, color, desc in LABELS:
        payload = {"name": name, "color": color, "description": desc}
        if name in existing:
            if args.dry_run:
                print(f"update {name}")
            else:
                need_write(False)
                api("PATCH", f"/repos/{repo()}/labels/{urllib.parse.quote(name)}", payload)
                print(f"updated {name}")
        else:
            if args.dry_run:
                print(f"create {name}")
            else:
                need_write(False)
                api("POST", f"/repos/{repo()}/labels", payload)
                print(f"created {name}")


def cmd_issues(args: argparse.Namespace) -> None:
    for item in fetch_issues("all" if args.all else "open"):
        print(f"#{item['number']:>4}  {','.join(labels_of(item)) or '-':<50}  {item['title']}")


def cmd_prs(args: argparse.Namespace) -> None:
    for item in fetch_prs("all" if args.all else "open"):
        print(f"#{item['number']:>4}  {','.join(labels_of(item)) or '-':<50}  {item['title']}")


def cmd_next(args: argparse.Namespace) -> None:
    item = choose_next(fetch_issues(), fetch_prs())
    if item is None:
        print(json.dumps({"idle": True}) if args.json else "idle: no actionable item")
        return
    out = {
        "kind": item.get("kind", "issue"),
        "number": item["number"],
        "title": item["title"],
        "stage": stage_of(labels_of(item)),
        "labels": labels_of(item),
        "url": item.get("html_url", ""),
        "agent": AGENTS.get(stage_of(labels_of(item)) or "", "general"),
        "prompt": dispatch_prompt(item),
    }
    if args.json:
        print(json.dumps(out, ensure_ascii=False, indent=2))
    else:
        print(f"{out['kind']} #{out['number']} [{out['stage']}] {out['title']}")
        print(f"agent: {out['agent']}")
        print(out["prompt"])


def cmd_tick(args: argparse.Namespace) -> None:
    WORKFLOW_DIR.mkdir(parents=True, exist_ok=True)
    issues = fetch_issues()
    item = choose_next(issues, fetch_prs())
    payload = {
        "generated_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
        "idle": item is None,
        "wip": {
            "heavy_in_progress": len(heavy_in_progress(issues)),
            "limit": WIP_LIMIT,
        },
    }
    if item is not None:
        payload.update({
            "kind": item.get("kind", "issue"),
            "number": item["number"],
            "title": item["title"],
            "stage": stage_of(labels_of(item)),
            "labels": labels_of(item),
            "url": item.get("html_url", ""),
            "agent": AGENTS.get(stage_of(labels_of(item)) or "", "general"),
            "prompt": dispatch_prompt(item),
        })
    (WORKFLOW_DIR / "next.json").write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(payload, ensure_ascii=False, indent=2))


def cmd_board(args: argparse.Namespace) -> None:
    issues = fetch_issues()
    done = [i for i in fetch_issues("closed") if "stage:done" in labels_of(i)][:10]
    issues = issues + done
    prs = fetch_prs()
    by_stage: dict[str, list[dict]] = {name: [] for name in STAGE_NAMES}
    for item in issues:
        stage = stage_of(labels_of(item)) or "stage:0-direction"
        by_stage.setdefault(stage, []).append(item)
    print("| Stage | Issues |")
    print("| --- | --- |")
    for name, title, _ in STAGES:
        items = by_stage.get(name, [])
        cell = "<br>".join(f"#{i['number']} {i['title'][:60]}" for i in items) or "—"
        print(f"| {title} | {cell} |")
    if prs:
        print("\n| PR | Labels | Title |")
        print("| --- | --- | --- |")
        for p in prs:
            print(f"| #{p['number']} | {','.join(labels_of(p))} | {p['title'][:70]} |")


def cmd_set(args: argparse.Namespace) -> None:
    stage = _normalise_stage(args.stage)
    payload = {"labels": [stage]}
    if args.dry_run:
        print(f"would move #{args.number} to {stage}")
        return
    need_write(False)
    issue = api("GET", f"/repos/{repo()}/issues/{args.number}")
    current = labels_of(issue)
    for old in current:
        if old in STAGE_NAMES or old == "status:in-progress":
            api("DELETE", f"/repos/{repo()}/issues/{args.number}/labels/{urllib.parse.quote(old)}")
    api("POST", f"/repos/{repo()}/issues/{args.number}/labels", payload)
    print(f"#{args.number} -> {stage}")
    # KILL feedback hook: append a structured lesson for the next seed prompt.
    # Best-effort only — feedback must never break the label transition.
    if stage == "stage:done" and os.environ.get("SILICAMINE_SEED_FEEDBACK", "1") != "0":
        try:
            comments = api("GET", f"/repos/{repo()}/issues/{args.number}/comments?per_page=100")
            blob = " ".join([str(issue.get("body") or "")] +
                            [str(c.get("body") or "") for c in comments])
            # A task whose PR landed is MERGED even if one sub-candidate was
            # KILLed in its comments; only an issue closed without a merge is KILL.
            verdict = ("MERGED" if re.search(
                           r"MERGED|merged PR|PR #\d+ merged|merged（PR|merge 済み", blob)
                       else "KILL" if re.search(
                           r"KILL|kill|DUPLICATE|prior-art-saturated|saturated", blob)
                       else "MERGED")
            subprocess.run(
                [sys.executable, str(ROOT / "scripts" / "seeds.py"), "feedback",
                 "--task-id", f"#{args.number}", "--verdict", verdict],
                cwd=ROOT, capture_output=True, text=True, timeout=20,
            )
        except (subprocess.SubprocessError, OSError, TypeError, SystemExit):
            pass


def _normalise_stage(raw: str) -> str:
    if raw in STAGE_NAMES:
        return raw
    try:
        idx = int(raw)
    except ValueError:
        raise SystemExit(f"unknown stage: {raw}")
    if not 0 <= idx < len(STAGES):
        raise SystemExit(f"stage index out of range: {raw}")
    return STAGES[idx][0]


def cmd_create(args: argparse.Namespace) -> None:
    body = Path(args.body_file).read_text(encoding="utf-8") if args.body_file else ""
    labels = args.label or ["kind:task", "stage:3-mining"]
    payload = {"title": args.title, "body": body, "labels": labels}
    if args.dry_run:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return
    need_write(False)
    item = api("POST", f"/repos/{repo()}/issues", payload)
    print(item["html_url"])


def cmd_claim(args: argparse.Namespace) -> None:
    if args.dry_run:
        print(f"would claim #{args.number}")
        return
    need_write(False)
    api("POST", f"/repos/{repo()}/issues/{args.number}/labels",
        {"labels": ["status:in-progress"]})
    print(f"#{args.number} claimed")


def cmd_release(args: argparse.Namespace) -> None:
    if args.dry_run:
        print(f"would release #{args.number}")
        return
    need_write(False)
    api("DELETE", f"/repos/{repo()}/issues/{args.number}/labels/{urllib.parse.quote('status:in-progress')}")
    print(f"#{args.number} released")


def cmd_dispatch(args: argparse.Namespace) -> None:
    item = api("GET", f"/repos/{repo()}/issues/{args.number}")
    item["kind"] = "pr" if "pull_request" in item else "issue"
    print(dispatch_prompt(item))


def cmd_check(args: argparse.Namespace) -> None:
    task = ROOT / "research" / "tasks" / args.task_id
    errors: list[str] = []
    notes: list[str] = []
    if not task.is_dir():
        raise SystemExit(f"no task directory: {task}")
    contract = task / "contract.json"
    if not contract.exists():
        errors.append("missing contract.json")
    else:
        try:
            data = json.loads(contract.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            errors.append(f"contract.json does not parse: {exc}")
            data = {}
        module = (data.get("formal") or {}).get("module", "")
        if module:
            path = ROOT / (module.replace(".", "/") + ".lean")
            if not path.exists():
                errors.append(f"formal module not found: {path}")
            else:
                notes.append(f"module: {path.relative_to(ROOT)}")
        if len(str(data.get("nl_spec", ""))) < 30:
            errors.append("nl_spec shorter than 30 characters")
    if not (task / "sketches" / "Skeleton.lean").exists():
        errors.append("missing sketches/Skeleton.lean")
    vacuity = task / "audit" / "vacuity.lean"
    if not vacuity.exists():
        errors.append("missing audit/vacuity.lean")
    mutants = sorted((task / "audit" / "mutants").glob("*.lean")) if (task / "audit" / "mutants").is_dir() else []
    if len(mutants) < 3:
        errors.append(f"need at least 3 mutants, found {len(mutants)}")
    log = ROOT / "research" / "logs" / "proof_log.jsonl"
    passes = 0
    if log.exists():
        for line in log.read_text(encoding="utf-8").splitlines():
            try:
                entry = json.loads(line)
            except json.JSONDecodeError:
                continue
            if entry.get("task_id") == args.task_id and entry.get("pass"):
                passes += 1
    if passes == 0:
        errors.append("no passing G4 audit entry in research/logs/proof_log.jsonl")
    else:
        notes.append(f"G4 audit passes: {passes}")
    notes.append(f"mutants: {len(mutants)}")
    print(f"task: {args.task_id}")
    for note in notes:
        print(f"  note: {note}")
    for err in errors:
        print(f"  error: {err}")
    print("PASS" if not errors else "FAIL")
    raise SystemExit(0 if not errors else 1)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("labels")
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=cmd_labels)

    p = sub.add_parser("issues")
    p.add_argument("--all", action="store_true")
    p.set_defaults(func=cmd_issues)

    p = sub.add_parser("prs")
    p.add_argument("--all", action="store_true")
    p.set_defaults(func=cmd_prs)

    p = sub.add_parser("next")
    p.add_argument("--json", action="store_true")
    p.set_defaults(func=cmd_next)

    p = sub.add_parser("tick")
    p.set_defaults(func=cmd_tick)

    p = sub.add_parser("board")
    p.set_defaults(func=cmd_board)

    p = sub.add_parser("set")
    p.add_argument("number", type=int)
    p.add_argument("stage")
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=cmd_set)

    p = sub.add_parser("create")
    p.add_argument("--title", required=True)
    p.add_argument("--body-file")
    p.add_argument("--label", action="append")
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=cmd_create)

    p = sub.add_parser("claim")
    p.add_argument("number", type=int)
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=cmd_claim)

    p = sub.add_parser("release")
    p.add_argument("number", type=int)
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=cmd_release)

    p = sub.add_parser("dispatch")
    p.add_argument("number", type=int)
    p.set_defaults(func=cmd_dispatch)

    p = sub.add_parser("check")
    p.add_argument("task_id")
    p.set_defaults(func=cmd_check)

    args = parser.parse_args(argv)
    args.func(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())
