#!/usr/bin/env python3
"""SilicaMine structured seed generation, cheap pre-filter and auto-refill.

Four layers, all thin overlays on existing assets (novelty_ledger.md,
paper_radar.md, GitHub Issues, scripts/workflow.py):

  1. Structured seeds from three fixed signals:
       - Negative Frontier: KILL/DUPLICATE rows of docs/novelty_ledger.md
       - Winning Motif: successful theorem structures x hardware taxonomy
       - Assumption Mining: assumptions in docs/paper_radar.md, negated
  2. Cheap pre-filter + WIP auto-refill: ledger match -> authenticated GitHub
     code search -> bounded minimal G0 simp probe; top survivors become
     Stage 1 issues; time/token overruns are TIMEOUT/PARKED, never silent.
  3. Mode switch: exploration / frozen-model-expansion RFC / paper convergence
     draft, judged per cluster.
  4. Human gates kept to exactly three: model/axiom expansion approval,
     cluster paper-ization, weekly digest review (all status:needs-human).

Usage:
  python3 scripts/seeds.py build [--limit 8] [--write]
  python3 scripts/seeds.py prefilter [--budget-min 5] [--write]
  python3 scripts/seeds.py emit [--max 2] [--dry-run]
  python3 scripts/seeds.py refill [--emit] [--dry-run] [--budget-min 30]
  python3 scripts/seeds.py feedback --task-id X --verdict KILL|MERGED
  python3 scripts/seeds.py mode [--emit] [--dry-run]
  python3 scripts/seeds.py digest

Default is READ-ONLY for every mutating command unless --write/--emit is given.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

CONFIG_PATH = ROOT / "research" / "seed_config.json"
SCHEMA_PATH = ROOT / "research" / "seeds.schema.json"
SEEDS_PATH = ROOT / "research" / "seeds.jsonl"
LEDGER_PATH = ROOT / "docs" / "novelty_ledger.md"
RADAR_PATH = ROOT / "docs" / "paper_radar.md"
FEEDBACK_PATH = ROOT / "research" / "logs" / "seed_feedback.jsonl"
RUNLOG_PATH = ROOT / "research" / "logs" / "auto_refill.jsonl"
CONTEXT_PATH = ROOT / "research" / "memory" / "seed_prompt_context.md"
DRAFT_DIR = ROOT / "research" / "paper_drafts"
DIGEST_PATH = ROOT / "research" / "logs" / "seed_digest.md"


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds")


def load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def read_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            out.append(json.loads(line))
    return out


def write_jsonl(path: Path, rows: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(json.dumps(r, ensure_ascii=False) for r in rows) + "\n",
                    encoding="utf-8")


def append_jsonl(path: Path, row: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(row, ensure_ascii=False) + "\n")


def slug(text: str, limit: int = 24) -> str:
    s = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return (s[:limit] or "seed").rstrip("-")


# ---------------------------------------------------------------------------
# Motif / cluster saturation stopper
# ---------------------------------------------------------------------------
#
# Consecutive-KILL detection is deterministic and based on the append order of
# `research/logs/seed_feedback.jsonl`:
#   * a row is a saturation KILL iff verdict == "KILL" and its avoid_patterns
#     intersects `thresholds.saturation_kill_patterns`
#     (default: one-step-re-skin / prior-art-saturated);
#   * a saturation KILL increments the streak for every cluster / motif the
#     row is attributed to;
#   * any other outcome for that cluster / motif (MERGED, or a KILL without a
#     saturation pattern) resets its streak to 0;
#   * rows are attributed via explicit cluster_id(s) / motif_id(s), then via
#     task_id / issue number against `clusters[].task_ids` / `issue_ids`
#     (and task contract / seed emit events when available).
#
# A cluster is frozen when either the cluster or its motif is configured with
# `status: "saturated"` / `explore: false` / `saturated: true`, or when its
# (or its motif's) consecutive-KILL streak reaches the threshold.

DEFAULT_SATURATION_THRESHOLD = 3
DEFAULT_SATURATION_PATTERNS = ("one-step-re-skin", "prior-art-saturated")
SATURATED_STATUSES = {"saturated", "frozen"}


def _configured_saturated(obj: dict) -> tuple[bool, list[str]]:
    reasons: list[str] = []
    status = str(obj.get("status", "")).strip().lower()
    if status in SATURATED_STATUSES:
        reasons.append(f"status={status}")
    if obj.get("explore") is False:
        reasons.append("explore=false")
    if obj.get("saturated") is True:
        reasons.append("saturated=true")
    return bool(reasons), reasons


def _iter_ids(value: Any) -> list[str]:
    if value is None:
        return []
    if isinstance(value, (list, tuple, set)):
        return [str(v).strip() for v in value if str(v).strip()]
    text = str(value).strip()
    return [text] if text else []


def _resolve_feedback_targets(cfg: dict, row: dict) -> tuple[set[str], set[str]]:
    """Resolve a feedback row to configured cluster / motif ids (no network)."""
    clusters = cfg.get("clusters", [])
    cluster_ids: set[str] = set()
    motif_ids: set[str] = set()
    for key in ("cluster_ids", "cluster_id"):
        cluster_ids.update(_iter_ids(row.get(key)))
    for key in ("motif_ids", "motif_id"):
        motif_ids.update(_iter_ids(row.get(key)))

    # Explicit cluster membership also identifies its motif for motif streaks.
    for cluster in clusters:
        if cluster.get("id") in cluster_ids and cluster.get("motif_id"):
            motif_ids.add(str(cluster["motif_id"]))

    task_id = row.get("task_id")
    if task_id:
        raw = str(task_id).strip().lower()
        digits = raw[1:] if raw.startswith("#") else raw
        tokens = {raw, digits, f"#{digits}"}
        matched_cluster = False
        for cluster in clusters:
            members = {str(t).strip().lower() for t in cluster.get("task_ids", [])}
            member_digits = {m.lstrip("#") for m in members}
            issue_ids = {str(x).strip() for x in cluster.get("issue_ids", [])}
            if tokens & members or (
                digits.isdigit() and (digits in issue_ids or digits in member_digits)
            ):
                cluster_ids.add(str(cluster["id"]))
                matched_cluster = True
                if cluster.get("motif_id"):
                    motif_ids.add(str(cluster["motif_id"]))

        # Fallback: task contract maps a task slug to its GitHub issue number.
        if not matched_cluster and not raw.startswith("#"):
            contract = ROOT / "research" / "tasks" / raw / "contract.json"
            if contract.exists():
                try:
                    issue_no = load_json(contract).get("issue")
                except (OSError, json.JSONDecodeError):
                    issue_no = None
                if issue_no is not None:
                    for cluster in clusters:
                        issue_ids = {str(x) for x in cluster.get("issue_ids", [])}
                        if str(issue_no) in issue_ids:
                            cluster_ids.add(str(cluster["id"]))
                            if cluster.get("motif_id"):
                                motif_ids.add(str(cluster["motif_id"]))

        # Fallback: seed emit event points at the issue URL.
        if not cluster_ids and digits.isdigit():
            for seed in read_jsonl(SEEDS_PATH):
                emitted = any(
                    f"/issues/{digits}" in str(ev.get("result", ""))
                    for ev in seed.get("events", [])
                )
                if not emitted:
                    continue
                mid = seed.get("motif_id")
                if mid:
                    motif_ids.add(str(mid))
                for cluster in clusters:
                    same_motif = bool(mid and cluster.get("motif_id") == mid)
                    in_taxonomy = seed.get("boundary_id") in cluster.get("taxonomy_ids", [])
                    if same_motif or in_taxonomy:
                        cluster_ids.add(str(cluster["id"]))
    return cluster_ids, motif_ids


def saturation_report(cfg: dict | None = None,
                      feedback_rows: list[dict] | None = None) -> dict:
    """Compute configured + consecutive-KILL saturation for clusters/motifs."""
    if cfg is None:
        cfg = load_json(CONFIG_PATH)
    if feedback_rows is None:
        feedback_rows = read_jsonl(FEEDBACK_PATH)
    thresholds = cfg.get("thresholds", {})
    threshold = int(thresholds.get("consecutive_kill_threshold",
                                  DEFAULT_SATURATION_THRESHOLD))
    raw_patterns = thresholds.get("saturation_kill_patterns",
                                  list(DEFAULT_SATURATION_PATTERNS))
    patterns = [str(p) for p in raw_patterns]
    pattern_set = set(patterns)

    clusters = cfg.get("clusters", [])
    motifs = cfg.get("winning_motifs", [])
    cluster_streaks = {str(c["id"]): 0 for c in clusters}
    motif_streaks = {str(m["id"]): 0 for m in motifs}
    cluster_recent: dict[str, list[dict]] = {str(c["id"]): [] for c in clusters}
    motif_recent: dict[str, list[dict]] = {str(m["id"]): [] for m in motifs}

    for row in feedback_rows:
        verdict = str(row.get("verdict", "")).strip().upper()
        avoid = {str(p) for p in row.get("avoid_patterns", [])}
        qualified = verdict == "KILL" and bool(avoid & pattern_set)
        cids, mids = _resolve_feedback_targets(cfg, row)
        detail = {"task_id": str(row.get("task_id", "")),
                  "at": str(row.get("at", ""))}
        for cid in sorted(cids):
            if cid not in cluster_streaks:
                continue
            if qualified:
                cluster_streaks[cid] += 1
                cluster_recent[cid].append(detail)
            else:
                cluster_streaks[cid] = 0
                cluster_recent[cid] = []
        for mid in sorted(mids):
            if mid not in motif_streaks:
                continue
            if qualified:
                motif_streaks[mid] += 1
                motif_recent[mid].append(detail)
            else:
                motif_streaks[mid] = 0
                motif_recent[mid] = []

    motif_report: dict[str, dict] = {}
    for motif in motifs:
        mid = str(motif["id"])
        configured, conf_reasons = _configured_saturated(motif)
        streak = motif_streaks.get(mid, 0)
        reasons = [f"config:{r}" for r in conf_reasons]
        if streak >= threshold:
            reasons.append(f"consecutive_kills={streak}>={threshold}")
        motif_report[mid] = {
            "id": mid,
            "label": motif.get("label", mid),
            "configured_saturated": configured,
            "saturated": configured or streak >= threshold,
            "consecutive_kills": streak,
            "threshold": threshold,
            "patterns": patterns,
            "recent_kills": motif_recent.get(mid, []),
            "reasons": reasons,
        }

    cluster_report: dict[str, dict] = {}
    for cluster in clusters:
        cid = str(cluster["id"])
        configured, conf_reasons = _configured_saturated(cluster)
        mid = cluster.get("motif_id")
        motif_entry = motif_report.get(str(mid)) if mid else None
        motif_saturated = bool(motif_entry and motif_entry["saturated"])
        streak = cluster_streaks.get(cid, 0)
        reasons = [f"config:{r}" for r in conf_reasons]
        if streak >= threshold:
            reasons.append(f"consecutive_kills={streak}>={threshold}")
        if motif_saturated:
            reasons.append(f"motif_saturated:{mid}")
        cluster_report[cid] = {
            "id": cid,
            "label": cluster.get("label", cid),
            "motif_id": mid,
            "configured_saturated": configured,
            "saturated": configured or streak >= threshold or motif_saturated,
            "consecutive_kills": streak,
            "threshold": threshold,
            "patterns": patterns,
            "recent_kills": cluster_recent.get(cid, []),
            "reasons": reasons,
        }

    alerts: list[dict] = []
    for cid, entry in cluster_report.items():
        if entry["saturated"]:
            alerts.append({"scope": "cluster", **entry})
    for mid, entry in motif_report.items():
        linked_cluster = any(
            str(c.get("motif_id")) == mid for c in clusters
        )
        if entry["saturated"] and not linked_cluster:
            alerts.append({"scope": "motif", **entry})

    return {
        "threshold": threshold,
        "patterns": patterns,
        "clusters": cluster_report,
        "motifs": motif_report,
        "saturated": bool(alerts),
        "alerts": alerts,
    }


def _saturation_alert_title(scope: str, entry: dict) -> str:
    return (f"[alert] Motif 飽和アラート / 新 RFC 要求: "
            f"{entry.get('label', entry['id'])} ({entry['id']})")


def _saturation_alert_text(scope: str, entry: dict, report: dict) -> str:
    recent = ", ".join(
        str(r.get("task_id", "?")) for r in entry.get("recent_kills", [])
    ) or "none"
    return "\n".join([
        f"# Motif 飽和アラート / 新 RFC 要求: {entry.get('label', entry['id'])}",
        "",
        f"- scope: `{scope}`",
        f"- id: `{entry['id']}`",
        f"- motif_id: `{entry.get('motif_id') or '—'}`",
        f"- threshold: {entry.get('threshold', report.get('threshold'))} 回連続",
        f"- patterns: {', '.join(entry.get('patterns', report.get('patterns', [])))}",
        f"- consecutive_kills: {entry.get('consecutive_kills', 0)}",
        f"- recent_kills: {recent}",
        f"- reasons: {', '.join(entry.get('reasons', [])) or '—'}",
        "",
        "同一モチーフ／クラスタで `one-step-re-skin` / `prior-art-saturated` の "
        "Stage 1 KILL が連続したため、`scripts/seeds.py` の自動補充 "
        "（`build` / `refill` / `emit`）を停止しました。",
        "",
        "## 人間への要求（新 RFC 要求）",
        "",
        "1. 新規 RFC（Stage 0 direction）で別モチーフ・別モデルの候補を起票する、"
        "または",
        "2. このクラスタ／モチーフの自動探索を凍結したまま維持するかを判断し、"
        "`research/seed_config.json` の `status` / `explore` を更新してください。",
        "",
        "`status:needs-human` のため自動ディスパッチは停止しています。",
        "",
    ])


def _apply_saturation_alert(scope: str, entry: dict, report: dict,
                            emit: bool, target: dict) -> dict:
    title = _saturation_alert_title(scope, entry)
    draft = DRAFT_DIR / f"{entry['id']}-motif-saturation.md"
    draft_text = _saturation_alert_text(scope, entry, report)
    target["alert_title"] = title
    if emit:
        target.update(_emit_gate(draft, draft_text, title))
    else:
        target["draft"] = draft_text
    return target


# ---------------------------------------------------------------------------
# Signal 1: Negative Frontier (KILL reasons from the ledger)
# ---------------------------------------------------------------------------

def parse_ledger() -> list[dict]:
    cfg = load_json(CONFIG_PATH)
    patterns = cfg["negative_frontier"]["tag_patterns"]
    rows = []
    for line in LEDGER_PATH.read_text(encoding="utf-8").splitlines():
        if not line.startswith("|") or "](" not in line:
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cells) < 4:
            continue
        theme, verdict, prior, gap = cells[0], cells[1], cells[2], cells[3]
        blob = f"{verdict} {gap}".lower()
        tags = []
        for entry in patterns:
            if any(p.lower() in blob for p in entry["patterns"]):
                tags.append(entry["tag"])
        rows.append({"theme": theme, "verdict": verdict, "prior": prior,
                     "gap": gap, "reject_tags": tags})
    return rows


# ---------------------------------------------------------------------------
# Signal 3: Assumption Mining (paper radar)
# ---------------------------------------------------------------------------

def parse_radar() -> dict:
    cfg = load_json(CONFIG_PATH)
    hits: list[str] = []
    assumptions: set[str] = set()
    for line in RADAR_PATH.read_text(encoding="utf-8").splitlines():
        if not line.strip().startswith("-"):
            continue
        low = line.lower()
        for pat in cfg["assumption_patterns"]:
            if pat.lower() in low:
                assumptions.add(pat)
                hits.append(line.strip()[:240])
                break
    return {
        "assumptions": sorted(assumptions) or list(cfg["assumption_fallback"]),
        "lines": hits or [f"fallback: {a}" for a in cfg["assumption_fallback"]],
        "source": "paper_radar" if hits else "config-fallback",
    }


# ---------------------------------------------------------------------------
# Seed schema validation (no jsonschema dependency: structural checks only)
# ---------------------------------------------------------------------------

REQUIRED = ["id", "generated_at", "boundary", "boundary_id", "motif", "motif_id",
            "nontriviality", "state_separation", "prior_art", "assumption",
            "reject_tags", "source_signal", "first_lemma", "lean_probe",
            "status", "score", "events"]
STATUSES = {"pending", "surviving", "emitted", "filtered", "killed", "parked", "timeout"}
SIGNALS = {"negative-frontier", "winning-motif", "assumption-mining"}
TAGS = {"prior-art-saturated", "simp-collapse", "one-step-re-skin", "vacuous-premise"}


def validate_seed(seed: dict) -> list[str]:
    errors = []
    for key in REQUIRED:
        if key not in seed:
            errors.append(f"missing:{key}")
    if len(seed.get("state_separation", [])) < 2:
        errors.append("state_separation<2")
    if not seed.get("prior_art"):
        errors.append("prior_art empty")
    if seed.get("status") not in STATUSES:
        errors.append(f"bad status:{seed.get('status')}")
    if seed.get("source_signal") not in SIGNALS:
        errors.append(f"bad signal:{seed.get('source_signal')}")
    bad_tags = set(seed.get("reject_tags", [])) - TAGS
    if bad_tags:
        errors.append(f"bad tags:{sorted(bad_tags)}")
    if seed.get("lean_probe") and re.search(r"\b(sorry|admit|axiom)\b", seed["lean_probe"]):
        errors.append("lean_probe contains sorry/admit/axiom")
    return errors


# ---------------------------------------------------------------------------
# Signal 2: Winning Motif x hardware-boundary taxonomy
# ---------------------------------------------------------------------------

def build_seeds(limit: int, write: bool) -> dict:
    cfg = load_json(CONFIG_PATH)
    ledger = parse_ledger()
    radar = parse_radar()
    excluded = [d.lower() for d in cfg["negative_frontier"]["excluded_domains"]]
    existing = read_jsonl(SEEDS_PATH)
    saturation = saturation_report(cfg)
    saturated_motifs = {
        mid for mid, entry in saturation["motifs"].items() if entry["saturated"]
    }
    saturated_clusters = {
        cid for cid, entry in saturation["clusters"].items() if entry["saturated"]
    }
    motif = None
    for candidate in cfg.get("winning_motifs", []):
        mid = str(candidate["id"])
        if mid in saturated_motifs:
            continue
        linked = [
            c for c in cfg.get("clusters", [])
            if str(c.get("motif_id", "")) == mid
        ]
        if linked and all(str(c["id"]) in saturated_clusters for c in linked):
            continue
        motif = candidate
        break
    if motif is None:
        reasons = [
            f"motif saturated: {mid} ({', '.join(entry['reasons']) or 'configured'})"
            for mid, entry in saturation["motifs"].items() if entry["saturated"]
        ]
        if not reasons:
            reasons = ["no active winning motif"]
        if write:
            # Frozen config must not append seeds; rewrite nothing.
            pass
        return {
            "created": 0, "total": len(existing), "written": False,
            "saturated": True, "saturation": saturation,
            "ledger_rows": len(ledger), "radar_assumptions": radar["assumptions"],
            "radar_source": radar["source"], "exclusions": reasons[:10],
            "file": str(SEEDS_PATH.relative_to(ROOT)),
        }
    known_ids = {s["id"] for s in existing}
    existing_keys = {
        (s.get("boundary_id"), s.get("assumption"))
        for s in existing
        if s.get("status") not in ("killed", "filtered", "archived")
    }
    created = 0
    reasons: list[str] = []

    seeds = list(existing)
    # 6 motif x taxonomy seeds, then 2 pure assumption-mining seeds.
    for tax in cfg["taxonomy"]:
        if created >= 6:
            break
        tax_clusters = [
            c for c in cfg.get("clusters", [])
            if tax["id"] in c.get("taxonomy_ids", [])
        ]
        if tax_clusters and all(str(c["id"]) in saturated_clusters
                                for c in tax_clusters):
            reasons.append(f"exclude taxonomy {tax['id']}: cluster saturated")
            continue
        terms = " ".join(tax["terms"]).lower()
        if any(x in terms for x in excluded):
            reasons.append(f"exclude domain {tax['id']}: prior-art-saturated")
            continue
        for assumption in radar["assumptions"][:1]:
            seed_id = f"{dt.date.today().isoformat()}-{tax['id']}-{slug(assumption, 16)}"
            seed_key = (tax["id"], f"negate: {assumption}")
            if seed_id in known_ids or seed_key in existing_keys:
                continue
            seed = {
                "id": seed_id,
                "generated_at": now(),
                "boundary": tax["label"],
                "boundary_id": tax["id"],
                "motif": motif["label"],
                "motif_id": motif["id"],
                "nontriviality": (
                    f"{tax['nontriviality']}；最低2状態変数の分離＋多サイクル持続＋"
                    "入力量化（∀inp または明示 ∃ witness）が無いなら simp-collapse / re-skin として KILL"
                ),
                "state_separation": list(motif["state_separation"]),
                "prior_art": [
                    f"winning-motif:{t} (source task)" for t in motif["source_tasks"][:2]
                ] + [f"paper_radar assumption: {assumption}"],
                "assumption": f"negate: {assumption}",
                "reject_tags": [
                    r for r in {tag for row in ledger for tag in row["reject_tags"]}
                    if r == "prior-art-saturated" and any(x in terms for x in excluded)
                ],
                "source_signal": "winning-motif",
                "first_lemma": f"{tax['id']}_x_sticky_persistence (Stage 0 owns exact statement)",
                "lean_probe": None,
                "status": "pending",
                "score": 1.0,
                "events": [{"at": now(), "step": "build",
                            "result": "created",
                            "detail": f"motif={motif['id']} taxonomy={tax['id']} assumption={assumption}"}],
            }
            errs = validate_seed(seed)
            if errs:
                reasons.append(f"invalid {seed_id}: {errs}")
                continue
            seeds.append(seed)
            known_ids.add(seed_id)
            existing_keys.add(seed_key)
            created += 1

    for assumption, line in zip(radar["assumptions"], radar["lines"]):
        if created >= 8:
            break
        seed_id = f"{dt.date.today().isoformat()}-assume-{slug(assumption, 20)}"
        seed_key = ("assumption", f"negate: {assumption}")
        if seed_id in known_ids or seed_key in existing_keys:
            continue
        seed = {
            "id": seed_id,
            "generated_at": now(),
            "boundary": f"仮定を外した境界: {assumption}",
            "boundary_id": "assumption",
            "motif": motif["label"],
            "motif_id": motif["id"],
            "nontriviality": (
                f"paper_radar の仮定「{assumption}」を外すだけでは re-skin。"
                "状態分離・多サイクル持続・入力量化の3点を独立定理として残す場合のみ生存"
            ),
            "state_separation": list(motif["state_separation"]),
            "prior_art": [f"paper_radar: {line[:160]}"],
            "assumption": f"negate: {assumption}",
            "reject_tags": [],
            "source_signal": "assumption-mining",
            "first_lemma": f"assume_{slug(assumption, 16)}_x_persistence (Stage 0 owns exact statement)",
            "lean_probe": None,
            "status": "pending",
            "score": 1.0,
            "events": [{"at": now(), "step": "build", "result": "created",
                        "detail": f"assumption={assumption} source={radar['source']}"}],
        }
        errs = validate_seed(seed)
        if errs:
            reasons.append(f"invalid {seed_id}: {errs}")
            continue
        seeds.append(seed)
        known_ids.add(seed_id)
        existing_keys.add(seed_key)
        created += 1

    if write:
        write_jsonl(SEEDS_PATH, seeds)
    return {"created": created, "total": len(seeds), "written": write,
            "saturated": False, "saturation": saturation,
            "ledger_rows": len(ledger), "radar_assumptions": radar["assumptions"],
            "radar_source": radar["source"], "exclusions": reasons[:10],
            "file": str(SEEDS_PATH.relative_to(ROOT))}


# ---------------------------------------------------------------------------
# Cheap pre-filter: ledger -> authenticated GitHub code search -> simp probe
# ---------------------------------------------------------------------------

def github_search(query: str, timeout_s: int = 60) -> tuple[str, dict]:
    """Authenticated code search. Returns (status, payload)."""
    cmd = ["gh", "api", "-X", "GET", "search/code", "-f", f"q={query}"]
    try:
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True,
                              timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return "PARKED", {"reason": "GH_SEARCH_TIMEOUT", "query": query}
    if proc.returncode != 0:
        low = (proc.stderr or "").lower()
        reason = "GH_RATE_LIMIT" if "403" in low or "rate limit" in low else "GH_ERROR"
        return "PARKED", {"reason": reason, "detail": proc.stderr.strip()[:200],
                          "query": query}
    try:
        data = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return "PARKED", {"reason": "GH_BAD_JSON", "query": query}
    return "OK", {"total_count": data.get("total_count", 0),
                  "items": [i.get("path", "") for i in data.get("items", [])[:3]],
                  "query": query}


def simp_probe(probe: str | None, seed_id: str, budget_min: int) -> tuple[str, str]:
    """Minimal G0 probe: does `simp` close the candidate's first lemma?"""
    if not probe:
        return "SKIPPED", "no lean_probe (Stage 0 fills it from first_lemma)"
    target = Path("/tmp/opencode") / f"seed_probe_{slug(seed_id, 32)}.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("import Mathlib\nset_option autoImplicit false\n\n" + probe + "\n",
                      encoding="utf-8")
    try:
        proc = subprocess.run(["lake", "env", "lean", str(target)], cwd=ROOT,
                              capture_output=True, text=True, timeout=budget_min * 60)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", f">{budget_min} min"
    if proc.returncode == 0:
        return "COLLAPSE", "simp closed the proposition in <=budget"
    return "SURVIVE", (proc.stderr or "")[:160]


def prefilter(args: argparse.Namespace) -> dict:
    cfg = load_json(CONFIG_PATH)
    ledger = parse_ledger()
    seeds = read_jsonl(SEEDS_PATH)
    excluded = [d.lower() for d in cfg["negative_frontier"]["excluded_domains"]]
    collapse_tags = set(cfg["negative_frontier"]["collapse_tags"])
    processed = []
    for seed in seeds:
        if seed["status"] not in ("pending", "parked"):
            processed.append(seed)
            continue
        events = list(seed.get("events", []))
        score = float(seed.get("score", 1.0))
        tags = set(seed.get("reject_tags", []))
        # (a) ledger / negative-frontier text match
        text = f"{seed['boundary']} {seed['motif']} {seed['first_lemma']}".lower()
        matched = [r["theme"] for r in ledger
                   if any(x in text for x in excluded)
                   and set(r["reject_tags"]) & {"prior-art-saturated", "simp-collapse"}]
        if matched:
            tags.add("prior-art-saturated")
            score -= 0.6
            events.append({"at": now(), "step": "ledger", "result": "REJECT",
                           "detail": matched[0][:140]})
        else:
            events.append({"at": now(), "step": "ledger", "result": "CLEAR", "detail": ""})
        # (b) authenticated GitHub code search
        query = f"{seed['boundary_id']} x language:Lean"
        gh_status, gh = github_search(query)
        events.append({"at": now(), "step": "github", "result": gh_status,
                       "detail": json.dumps(gh, ensure_ascii=False)[:300]})
        if gh_status == "PARKED":
            status = "parked"
        else:
            if gh.get("total_count", 0) > 0:
                score -= 0.25
                events[-1]["detail"] += " ; Stage 1 MUST content-check hits"
        # (c) bounded minimal G0 simp probe
        probe_status, detail = simp_probe(seed.get("lean_probe"), seed["id"],
                                          args.budget_min)
        events.append({"at": now(), "step": "simp_probe", "result": probe_status,
                       "detail": detail})
        if probe_status == "COLLAPSE":
            tags.add("simp-collapse")
            score -= 1.0
        if probe_status == "TIMEOUT" and gh_status != "PARKED":
            status = "timeout"
        if tags & collapse_tags or score <= 0:
            status = "killed"
            append_jsonl(FEEDBACK_PATH, {
                "at": now(), "seed_id": seed["id"], "verdict": "KILL",
                "avoid_patterns": sorted(tags),
                "model_expansion_trigger": bool(any(
                    t in " ".join(e.get("detail", "") for e in events).lower()
                    for t in ("unprovable", "証明不能", "frozen"))),
                "next_seed_prompt_hint": (
                    "avoid " + ",".join(sorted(tags)) + " for " + seed["boundary_id"]),
            })
        else:
            status = "surviving"
        seed.update({"status": status, "score": round(score, 3),
                     "reject_tags": sorted(tags), "events": events})
        processed.append(seed)

    if args.write:
        write_jsonl(SEEDS_PATH, processed)
        generate_seed_context()
    counts: dict[str, int] = {}
    for s in processed:
        counts[s["status"]] = counts.get(s["status"], 0) + 1
    return {"total": len(processed), "counts": counts, "written": args.write,
            "feedback_file": str(FEEDBACK_PATH.relative_to(ROOT))}


def generate_seed_context() -> None:
    """Regenerate the context block injected into the next seed prompt."""
    feedback = read_jsonl(FEEDBACK_PATH)
    avoid: set[str] = set()
    triggers: list[str] = []
    for row in feedback:
        avoid.update(row.get("avoid_patterns", []))
        if row.get("model_expansion_trigger"):
            triggers.append(row.get("next_seed_prompt_hint", row.get("seed_id", "")))
    CONTEXT_PATH.parent.mkdir(parents=True, exist_ok=True)
    lines = [
        "# Seed prompt context (auto-generated by scripts/seeds.py)",
        "",
        "## Avoid patterns (from KILL feedback)",
        "",
    ]
    lines += [f"- `{p}`" for p in sorted(avoid)] or ["- none"]
    lines += ["", "## Frozen-model expansion triggers", ""]
    lines += [f"- {t}" for t in triggers[-10:]] or ["- none"]
    lines += [
        "",
        "## Mandatory structural checklist",
        "",
        "- at least 2 separated state variables",
        "- multi-cycle persistence theorem (∀ k or ∀ B ∃ k)",
        "- input quantification (∀ inp persistence, or explicit ∃ witness — never ∀ inp X-default)",
        "",
    ]
    CONTEXT_PATH.write_text("\n".join(lines).rstrip() + "\n", encoding="utf-8")


# ---------------------------------------------------------------------------
# WIP refill orchestrator
# ---------------------------------------------------------------------------

def board_active_count() -> dict:
    import workflow
    issues = workflow.fetch_issues()
    stages = ["stage:1-survey", "stage:2-novelty", "stage:3-mining", "stage:4-review"]
    counts = {}
    for st in stages:
        counts[st] = sum(1 for i in issues if st in workflow.labels_of(i))
    return {"counts": counts, "total": sum(counts.values())}


def emit_issues(max_emit: int, dry_run: bool) -> dict:
    import workflow
    cfg = load_json(CONFIG_PATH)
    saturation = saturation_report(cfg)
    saturated_motifs = {
        mid for mid, entry in saturation["motifs"].items() if entry["saturated"]
    }
    saturated_clusters = {
        cid for cid, entry in saturation["clusters"].items() if entry["saturated"]
    }

    def seed_frozen(seed: dict) -> bool:
        if str(seed.get("motif_id", "")) in saturated_motifs:
            return True
        boundary_id = seed.get("boundary_id")
        for cluster in cfg.get("clusters", []):
            if (str(cluster.get("id")) in saturated_clusters
                    and boundary_id in cluster.get("taxonomy_ids", [])):
                return True
        return False

    seeds = [s for s in read_jsonl(SEEDS_PATH) if s["status"] == "surviving"]
    seeds.sort(key=lambda s: -float(s.get("score", 0)))
    existing_titles: list[str] = []
    if not dry_run:
        try:
            existing_titles = [str(i.get("title", "")) for i in workflow.fetch_issues("all")]
        except (Exception, SystemExit):
            existing_titles = []
    emitted = []
    skipped: list[dict] = []
    for seed in seeds:
        if len(emitted) >= max_emit:
            break
        if seed_frozen(seed):
            skipped.append({"seed_id": seed["id"],
                            "reason": "motif/cluster saturated"})
            continue
        if any(seed.get("boundary") and seed["boundary"] in t for t in existing_titles):
            skipped.append({"seed_id": seed["id"], "reason": "boundary already has an issue"})
            continue
        title = f"[theme] {seed['boundary']} × X — {seed['motif_id']}"
        body = "\n".join([
            f"Auto-generated structured seed (`{seed['id']}`, signal: `{seed['source_signal']}`).",
            "",
            "## 背景 / 対象境界", seed["boundary"], "",
            "## なぜ simp / 1-step で潰れないか", seed["nontriviality"], "",
            "## 構造的非自明性チェックリスト",
            *[f"- {x}" for x in seed["state_separation"]], "",
            "## 参照した先行研究・仮定",
            *[f"- {x}" for x in seed["prior_art"]], "",
            f"## 外した仮定\n{seed['assumption']}", "",
            f"## first lemma\n{seed['first_lemma']}", "",
            "## kill criterion",
            "1-step unfolding / pointwise re-application に帰着し、持続・状態分離・"
            "latency 結論が独立定理として残らなければ Stage 0/1 で KILL。",
            "",
            f"Generated by `scripts/seeds.py` at {seed['generated_at']}. "
            "Stage 0 owns the exact Lean statement; no novelty claim is made here.",
        ])
        payload = {"title": title, "body": body,
                   "labels": ["kind:theme", "stage:1-survey", "area:spec", "priority:normal"]}
        if dry_run:
            emitted.append({"seed_id": seed["id"], "dry_run": True, "title": title})
            continue
        workflow.need_write(False)
        item = workflow.api("POST", f"/repos/{workflow.repo()}/issues", payload)
        seed["status"] = "emitted"
        seed["events"].append({"at": now(), "step": "emit",
                               "result": item.get("html_url", ""), "detail": ""})
        emitted.append({"seed_id": seed["id"], "url": item.get("html_url", "")})
    if not dry_run:
        all_seeds = read_jsonl(SEEDS_PATH)
        by_id = {s["id"]: s for s in all_seeds}
        for e in emitted:
            if e["seed_id"] in by_id:
                by_id[e["seed_id"]]["status"] = "emitted"
        write_jsonl(SEEDS_PATH, [by_id.get(s["id"], s) for s in all_seeds])
    return {"emitted": emitted, "skipped_existing": skipped, "dry_run": dry_run}


def refill(args: argparse.Namespace) -> dict:
    started = time.monotonic()
    cfg = load_json(CONFIG_PATH)
    saturation = saturation_report(cfg)
    if saturation["alerts"]:
        result = {"at": now(), "budget_min": args.budget_min,
                  "dry_run": not args.emit,
                  "action": "MOTIF_SATURATED", "saturation": saturation}
        try:
            result["mode"] = mode(argparse.Namespace(emit=bool(args.emit)))
        except (Exception, SystemExit) as exc:
            result["mode_error"] = str(exc)
        if args.emit:
            append_jsonl(RUNLOG_PATH, result)
        return result
    board = board_active_count()
    result = {"at": now(), "board": board, "budget_min": args.budget_min,
              "dry_run": not args.emit}

    def attach_mode() -> None:
        # Layer 3 must run on every refill cycle; otherwise the paper/RFC
        # human gates are never opened even when their thresholds are met.
        if not args.emit:
            return
        try:
            result["mode"] = mode(argparse.Namespace(emit=True))
        except (Exception, SystemExit) as exc:
            result["mode_error"] = str(exc)

    if board["total"] >= load_json(CONFIG_PATH)["thresholds"]["active_stage1_to3_min"]:
        result["action"] = "NO_REFILL"
        if args.emit:
            attach_mode()
            append_jsonl(RUNLOG_PATH, result)
        return result
    do_write = bool(args.emit)
    result["build"] = build_seeds(load_json(CONFIG_PATH)["thresholds"]["build_count"],
                                 do_write)
    pre = argparse.Namespace(budget_min=min(5, args.budget_min), write=do_write)
    result["prefilter"] = prefilter(pre)
    result["emit"] = emit_issues(load_json(CONFIG_PATH)["thresholds"]["emit_max"],
                                 not args.emit)
    result["wall_s"] = round(time.monotonic() - started, 1)
    if result["wall_s"] > args.budget_min * 60:
        result["timeout"] = True
        result["action"] = "TIMEOUT_PARKED"
    else:
        result["action"] = "REFILL_DONE"
    if args.emit:
        attach_mode()
        append_jsonl(RUNLOG_PATH, result)
        generate_seed_context()
    return result


# ---------------------------------------------------------------------------
# KILL feedback automation
# ---------------------------------------------------------------------------

def feedback(args: argparse.Namespace) -> dict:
    cfg = load_json(CONFIG_PATH)
    ledger = parse_ledger()
    needle = args.task_id.lower()
    row = next((r for r in ledger if needle in r["theme"].lower()
                or needle == slug(r["theme"], 40)), None)
    if row is None:
        row = {"theme": args.task_id, "verdict": args.verdict,
               "prior": "", "gap": ""}
    blob = f"{row['verdict']} {row['gap']}".lower()
    avoid = sorted({t for t in (
        "prior-art-saturated" if any(p in blob for p in ("saturated", "duplicate")) else "",
        "simp-collapse" if "simp" in blob else "",
        "one-step-re-skin" if "re-skin" in blob or "1-step" in blob else "",
        "vacuous-premise" if "充足不能" in blob or "vacuous" in blob else "",
    ) if t}) if args.verdict != "MERGED" else []
    trigger = args.verdict != "MERGED" and any(
        p in blob for p in ("unprovable", "証明不能", "frozen", "凍結モデル"))
    target_clusters, target_motifs = _resolve_feedback_targets(
        cfg, {"task_id": args.task_id}
    )
    entry = {
        "at": now(), "task_id": args.task_id, "verdict": args.verdict,
        "avoid_patterns": avoid, "model_expansion_trigger": trigger,
        "next_seed_prompt_hint": (
            f"avoid {','.join(avoid)} for {args.task_id}" if avoid
            else f"model expansion trigger from {args.task_id}" if trigger
            else f"no structured lesson from {args.task_id}"),
    }
    if target_clusters:
        entry["cluster_ids"] = sorted(target_clusters)
    if target_motifs:
        entry["motif_ids"] = sorted(target_motifs)
    append_jsonl(FEEDBACK_PATH, entry)
    generate_seed_context()
    return entry


# ---------------------------------------------------------------------------
# Mode switch: exploration / model RFC / paper convergence
# ---------------------------------------------------------------------------

def _find_gate_issue(title: str) -> dict | None:
    """Return an existing gate issue (prefer open) with this exact title."""
    import workflow
    page = 1
    matches: list[dict] = []
    while True:
        batch = workflow.api(
            "GET",
            f"/repos/{workflow.repo()}/issues?state=all&per_page=100&page={page}",
        )
        if not batch:
            break
        for item in batch:
            if "pull_request" in item:
                continue
            if item.get("title") == title:
                matches.append(item)
        if len(batch) < 100:
            break
        page += 1
    for item in matches:
        if item.get("state") == "open":
            return item
    return matches[0] if matches else None


def _emit_gate(draft: Path, draft_text: str, title: str) -> dict:
    """Write a draft and open its human-gate issue once (idempotent)."""
    import workflow
    draft.parent.mkdir(parents=True, exist_ok=True)
    draft.write_text(draft_text, encoding="utf-8")
    workflow.need_write(False)
    existing = _find_gate_issue(title)
    if existing:
        return {"draft": str(draft.relative_to(ROOT)),
                "issue": existing.get("html_url", ""),
                "existing_gate": True}
    item = workflow.api("POST", f"/repos/{workflow.repo()}/issues", {
        "title": title,
        "body": draft.read_text(encoding="utf-8"),
        "labels": ["kind:task", "stage:1-survey", "status:needs-human"],
    })
    return {"draft": str(draft.relative_to(ROOT)),
            "issue": item.get("html_url", "")}


def mode(args: argparse.Namespace) -> dict:
    cfg = load_json(CONFIG_PATH)
    th = cfg["thresholds"]
    ledger = parse_ledger()
    feedback_rows = read_jsonl(FEEDBACK_PATH)
    saturation = saturation_report(cfg, feedback_rows)
    decisions = []
    for cluster in cfg["clusters"]:
        cid = cluster["id"]
        merged = 0
        for task_id in cluster["task_ids"]:
            contract = ROOT / "research" / "tasks" / task_id / "contract.json"
            issue_no = None
            if contract.exists():
                issue_no = load_json(contract).get("issue")
            if any((issue_no and f"#{issue_no}" in r["theme"])
                   or task_id.lower() in r["theme"].lower()
                   for r in ledger if "merged" in r["verdict"].lower()):
                merged += 1
        unprovable = sum(1 for r in feedback_rows
                         if r.get("model_expansion_trigger")
                         and cid in str(r.get("next_seed_prompt_hint", "")))
        sat_entry = saturation["clusters"].get(cid, {})
        if sat_entry.get("saturated"):
            label = "MOTIF_SATURATED"
        elif unprovable >= th["unprovable_trigger"]:
            label = "MODEL_EXPANSION_RFC"
        elif merged >= th["cluster_min_reviewed_for_paper"]:
            label = "PAPER_CONVERGENCE"
        elif merged < th["cluster_min_theorems_explore"]:
            label = "EXPLORATION"
        else:
            label = "EXPLORATION"
        decision = {"cluster": cid, "merged_theorems": merged,
                    "unprovable_triggers": unprovable, "mode": label,
                    "saturated": bool(sat_entry.get("saturated")),
                    "consecutive_kills": sat_entry.get("consecutive_kills", 0),
                    "saturation_reasons": sat_entry.get("reasons", [])}
        if label == "MOTIF_SATURATED":
            _apply_saturation_alert("cluster", sat_entry, saturation,
                                    bool(args.emit), decision)
        elif label == "MODEL_EXPANSION_RFC":
            draft = DRAFT_DIR / f"{cid}-model-rfc.md"
            draft_text = (
                f"# Frozen-model expansion RFC: {cluster['label']}\n\n"
                f"Triggers: {unprovable} unprovable-under-frozen-model kills.\n\n"
                "Human gate: approve the extension of the frozen model before any "
                "new module may define a replacement step relation.\n")
            if args.emit:
                decision.update(_emit_gate(
                    draft, draft_text,
                    f"[rfc] Frozen-model expansion: {cluster['label']}"))
            else:
                decision["draft"] = draft_text
        elif label == "PAPER_CONVERGENCE":
            draft = DRAFT_DIR / f"{cid}-paper-draft.md"
            draft_text = (
                f"# Paper convergence draft: {cluster['label']}\n\n"
                f"Independent-reviewed theorems: {merged}.\n\n"
                "## Claim mapping (draft)\n"
                + "\n".join(f"- {t}: see research/tasks/{t}/contract.json headline"
                            for t in cluster["task_ids"])
                + "\n\n## Claims ledger diff\nRun `python3 scripts/claims.py check` "
                  "and attach the delta here before human review.\n\n"
                  "Human gate: decide whether to mine one more theorem or start writing.\n")
            if args.emit:
                decision.update(_emit_gate(
                    draft, draft_text,
                    f"[paper] Convergence decision: {cluster['label']}"))
            else:
                decision["draft"] = draft_text
        decisions.append(decision)
    motif_alerts = []
    for mid, entry in saturation["motifs"].items():
        linked_cluster = any(
            str(c.get("motif_id")) == mid for c in cfg.get("clusters", [])
        )
        if entry.get("saturated") and not linked_cluster:
            target: dict = {"motif": mid}
            _apply_saturation_alert("motif", entry, saturation,
                                    bool(args.emit), target)
            motif_alerts.append(target)
    out = {"dry_run": not args.emit, "decisions": decisions}
    if motif_alerts:
        out["motif_alerts"] = motif_alerts
    return out


def digest() -> dict:
    ledger = parse_ledger()
    feedback_rows = read_jsonl(FEEDBACK_PATH)
    recent = ledger[-10:]
    lines = ["# Weekly seed digest", "", f"Generated: {now()}", "",
             "## Recent ledger verdicts", ""]
    lines += [f"- {r['theme'][:90]} — {r['verdict'][:80]} — tags={r['reject_tags']}"
              for r in recent]
    lines += ["", "## KILL trends / next weights", ""]
    tags: dict[str, int] = {}
    for row in feedback_rows:
        for t in row.get("avoid_patterns", []):
            tags[t] = tags.get(t, 0) + 1
    lines += [f"- `{t}`: {n} (lower seed weight)" for t, n in sorted(tags.items())] or ["- none"]
    lines += ["", "Human gate: review these weights once per week; do not change "
              "the frozen model here.", ""]
    DIGEST_PATH.parent.mkdir(parents=True, exist_ok=True)
    DIGEST_PATH.write_text("\n".join(lines), encoding="utf-8")
    return {"file": str(DIGEST_PATH.relative_to(ROOT)), "entries": len(recent),
            "tag_counts": tags}


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("build")
    p.add_argument("--limit", type=int, default=8)
    p.add_argument("--write", action="store_true")
    p.set_defaults(func=lambda a: build_seeds(a.limit, a.write))

    p = sub.add_parser("prefilter")
    p.add_argument("--budget-min", type=int, default=5)
    p.add_argument("--write", action="store_true")
    p.set_defaults(func=prefilter)

    p = sub.add_parser("emit")
    p.add_argument("--max", type=int, default=2)
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=lambda a: emit_issues(a.max, True if a.dry_run else False))

    p = sub.add_parser("refill")
    p.add_argument("--emit", action="store_true", help="actually create issues")
    p.add_argument("--dry-run", action="store_true")
    p.add_argument("--budget-min", type=int, default=30)
    p.set_defaults(func=lambda a: refill(argparse.Namespace(
        emit=a.emit and not a.dry_run, budget_min=a.budget_min)))

    p = sub.add_parser("feedback")
    p.add_argument("--task-id", required=True)
    p.add_argument("--verdict", choices=["KILL", "MERGED"], default="KILL")
    p.set_defaults(func=feedback)

    p = sub.add_parser("mode")
    p.add_argument("--emit", action="store_true")
    p.add_argument("--dry-run", action="store_true")
    p.set_defaults(func=lambda a: mode(argparse.Namespace(emit=a.emit and not a.dry_run)))

    p = sub.add_parser("digest")
    p.set_defaults(func=lambda a: digest())

    args = parser.parse_args(argv)
    print(json.dumps(args.func(args), ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
