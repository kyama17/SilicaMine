#!/usr/bin/env python3
"""SilicaMine Mining Map & Already-Mined Checker.

Visualizes mining progress across `main`, active git worktrees, and live `hc`
workers, and checks whether a target, module, or theorem has already been mined.
"""

from __future__ import annotations

import argparse
import datetime as dt
import html
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any


ROOT_DIR = Path(__file__).resolve().parent.parent
REGISTRY_PATH = ROOT_DIR / "mine_registry.json"
DEFAULT_MD_PATH = ROOT_DIR / "docs" / "mine_map.md"
DEFAULT_HTML_PATH = ROOT_DIR / "docs" / "index.html"
LEGACY_HTML_PATH = ROOT_DIR / "docs" / "mine_dashboard.html"
GITHUB_REPO_URL = "https://github.com/kyama17/SilicaMine"

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
AXIOM_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
SORRY_RE = re.compile(r"\b(sorry|admit)\b")


def load_registry() -> dict[str, Any]:
    if not REGISTRY_PATH.exists():
        return {"project": "SilicaMine", "veins": [], "targets": [], "claims": {}}
    return json.loads(REGISTRY_PATH.read_text(encoding="utf-8"))


def save_registry(reg: dict[str, Any]) -> None:
    REGISTRY_PATH.write_text(
        json.dumps(reg, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )


def strip_lean_comments(text: str) -> str:
    """Replace Lean line/block comments with spaces while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def parse_lean_file(path: Path) -> dict[str, Any]:
    raw = path.read_text(encoding="utf-8", errors="replace")
    cleaned = strip_lean_comments(raw)
    lines = raw.splitlines()
    clean_lines = cleaned.splitlines()

    theorems: list[dict[str, Any]] = []
    defs: list[dict[str, Any]] = []
    axioms: list[dict[str, Any]] = []
    sorries: list[int] = []

    for idx, clean_line in enumerate(clean_lines, start=1):
        m_decl = DECL_RE.match(clean_line)
        if m_decl:
            kind, name = m_decl.group(1), m_decl.group(2)
            sig = lines[idx - 1].strip()
            entry = {"kind": kind, "name": name, "line": idx, "signature": sig}
            if kind in ("theorem", "lemma"):
                theorems.append(entry)
            else:
                defs.append(entry)
        m_ax = AXIOM_RE.match(clean_line)
        if m_ax:
            axioms.append({"name": m_ax.group(1), "line": idx})
        if SORRY_RE.search(clean_line):
            sorries.append(idx)

    return {
        "lines": len(lines),
        "theorems": theorems,
        "defs": defs,
        "axioms": axioms,
        "sorries": sorries,
        "theorem_count": len(theorems),
        "def_count": len(defs),
        "axiom_count": len(axioms),
        "sorry_count": len(sorries),
    }


def list_worktrees() -> list[dict[str, Any]]:
    try:
        proc = subprocess.run(
            ["git", "-C", str(ROOT_DIR), "worktree", "list", "--porcelain"],
            capture_output=True,
            text=True,
            check=True,
        )
    except Exception:
        return [
            {
                "path": str(ROOT_DIR),
                "branch": "main",
                "is_main": True,
                "head": "",
            }
        ]

    worktrees: list[dict[str, Any]] = []
    cur: dict[str, Any] = {}
    for line in proc.stdout.splitlines():
        if not line.strip():
            if cur:
                cur["is_main"] = Path(cur["path"]).resolve() == ROOT_DIR.resolve()
                worktrees.append(cur)
                cur = {}
            continue
        if line.startswith("worktree "):
            cur["path"] = line[len("worktree ") :].strip()
        elif line.startswith("HEAD "):
            cur["head"] = line[len("HEAD ") :].strip()
        elif line.startswith("branch "):
            ref = line[len("branch ") :].strip()
            cur["branch"] = ref.removeprefix("refs/heads/")
        elif line == "detached":
            cur["branch"] = "(detached)"
    if cur:
        cur["is_main"] = Path(cur["path"]).resolve() == ROOT_DIR.resolve()
        worktrees.append(cur)
    return worktrees


def get_worktree_changed_files(wt_path: Path) -> set[str]:
    try:
        status_proc = subprocess.run(
            ["git", "-C", str(wt_path), "status", "--porcelain"],
            capture_output=True,
            text=True,
            check=True,
        )
        diff_proc = subprocess.run(
            ["git", "-C", str(wt_path), "diff", "--name-only", "main...HEAD"],
            capture_output=True,
            text=True,
            check=False,
        )
    except Exception:
        return set()

    changed: set[str] = set()
    for line in status_proc.stdout.splitlines():
        if len(line) >= 4:
            path_part = line[3:].strip()
            if " -> " in path_part:
                path_part = path_part.split(" -> ", 1)[1].strip()
            changed.add(path_part)
    for line in diff_proc.stdout.splitlines():
        if line.strip():
            changed.add(line.strip())
    return changed


def list_hc_workers() -> list[dict[str, Any]]:
    try:
        proc = subprocess.run(
            ["hc", "ls", "--json"],
            capture_output=True,
            text=True,
            timeout=5,
            check=True,
        )
        data = json.loads(proc.stdout)
        return data.get("terminals", [])
    except Exception:
        return []


def collect_snapshot() -> dict[str, Any]:
    reg = load_registry()
    worktrees = list_worktrees()
    hc_terminals = list_hc_workers()

    # Match hc terminals to worktrees
    wt_by_path = {str(Path(w["path"]).resolve()): w for w in worktrees}
    active_miners: list[dict[str, Any]] = []
    miners_by_wt: dict[str, list[dict[str, Any]]] = {}

    for term in hc_terminals:
        cwd = term.get("cwd") or ""
        resolved_cwd = str(Path(cwd).resolve()) if cwd else ""
        matched_wt = wt_by_path.get(resolved_cwd)
        if not matched_wt:
            for wt_path, wt_info in wt_by_path.items():
                if resolved_cwd.startswith(wt_path + os.sep):
                    matched_wt = wt_info
                    break
        if matched_wt and not matched_wt.get("is_main"):
            miner = {
                "address": term.get("address"),
                "name": term.get("name") or term.get("address"),
                "agent": term.get("agent"),
                "status": term.get("status") or term.get("state"),
                "turn": term.get("turn", 0),
                "cwd": cwd,
                "branch": matched_wt.get("branch", "?"),
                "worktree": matched_wt["path"],
            }
            active_miners.append(miner)
            miners_by_wt.setdefault(matched_wt["path"], []).append(miner)

    wt_details: list[dict[str, Any]] = []
    for wt in worktrees:
        wt_path = Path(wt["path"])
        changed = set() if wt["is_main"] else get_worktree_changed_files(wt_path)
        lean_files: dict[str, dict[str, Any]] = {}
        sm_dir = wt_path / "SilicaMine"
        if sm_dir.exists():
            for p in sorted(sm_dir.rglob("*.lean")):
                rel = str(p.relative_to(wt_path))
                if wt["is_main"] or rel in changed:
                    lean_files[rel] = parse_lean_file(p)
        wt_details.append(
            {
                **wt,
                "changed_files": sorted(changed),
                "lean_files": lean_files,
                "miners": miners_by_wt.get(wt["path"], []),
            }
        )

    main_wt = next((w for w in wt_details if w["is_main"]), wt_details[0])
    feature_wts = [w for w in wt_details if not w["is_main"]]

    # Evaluate registered targets
    targets_out: list[dict[str, Any]] = []
    seen_lean_paths: set[str] = set()
    claims = reg.get("claims", {})

    for tgt in reg.get("targets", []):
        lean_rel = tgt.get("lean_path")
        doc_rel = tgt.get("doc_path")
        rtl_rel = tgt.get("rtl_path")
        if lean_rel:
            seen_lean_paths.add(lean_rel)

        main_info = main_wt["lean_files"].get(lean_rel) if lean_rel else None
        main_doc_exists = bool(doc_rel and (ROOT_DIR / doc_rel).exists())
        main_rtl_exists = bool(rtl_rel and (ROOT_DIR / rtl_rel).exists())

        wt_hits: list[dict[str, Any]] = []
        for fwt in feature_wts:
            fwt_path = Path(fwt["path"])
            hit_lean = fwt["lean_files"].get(lean_rel) if lean_rel else None
            hit_doc = bool(doc_rel and doc_rel in fwt["changed_files"] and (fwt_path / doc_rel).exists())
            hit_rtl = bool(rtl_rel and rtl_rel in fwt["changed_files"] and (fwt_path / rtl_rel).exists())
            if hit_lean or hit_doc or hit_rtl:
                wt_hits.append(
                    {
                        "branch": fwt.get("branch", "?"),
                        "worktree": fwt["path"],
                        "miners": fwt["miners"],
                        "lean": hit_lean,
                        "doc_exists": hit_doc,
                        "rtl_exists": hit_rtl,
                    }
                )

        claim = claims.get(tgt["id"])
        status = "UNEXPLORED"
        location = "-"
        stats = {
            "lines": 0,
            "theorem_count": 0,
            "def_count": 0,
            "sorry_count": 0,
            "axiom_count": 0,
            "theorems": [],
            "defs": [],
            "rtl_exists": main_rtl_exists,
        }

        if main_info:
            stats.update(
                {
                    "lines": main_info["lines"],
                    "theorem_count": main_info["theorem_count"],
                    "def_count": main_info["def_count"],
                    "sorry_count": main_info["sorry_count"],
                    "axiom_count": main_info["axiom_count"],
                    "theorems": main_info["theorems"],
                    "defs": main_info["defs"],
                }
            )
            if (
                main_info["sorry_count"] == 0
                and main_info["axiom_count"] == 0
                and (main_info["theorem_count"] > 0 or main_info["def_count"] > 0)
            ):
                status = "VERIFIED"
            else:
                status = "MINING"
            location = f"main ({lean_rel})"
        elif main_doc_exists:
            doc_lines = len(
                (ROOT_DIR / doc_rel).read_text(encoding="utf-8", errors="replace").splitlines()
            )
            stats["lines"] = doc_lines
            status = "VERIFIED"
            location = f"main ({doc_rel})"
        elif wt_hits:
            best = wt_hits[0]
            miners = best["miners"]
            any_working = any(m.get("status") == "working" for m in miners)
            if best["lean"]:
                li = best["lean"]
                stats.update(
                    {
                        "lines": li["lines"],
                        "theorem_count": li["theorem_count"],
                        "def_count": li["def_count"],
                        "sorry_count": li["sorry_count"],
                        "axiom_count": li["axiom_count"],
                        "theorems": li["theorems"],
                        "defs": li["defs"],
                    }
                )
                if (
                    not any_working
                    and li["sorry_count"] == 0
                    and li["axiom_count"] == 0
                    and (li["theorem_count"] > 0 or li["def_count"] > 0)
                ):
                    status = "UNMERGED_DONE"
                else:
                    status = "MINING"
            elif best["doc_exists"]:
                doc_lines = len(
                    (Path(best["worktree"]) / doc_rel)
                    .read_text(encoding="utf-8", errors="replace")
                    .splitlines()
                )
                stats["lines"] = doc_lines
                status = "MINING" if any_working else "UNMERGED_DONE"
            else:
                status = "MINING"
            stats["rtl_exists"] = stats["rtl_exists"] or best["rtl_exists"]
            location = f"{best['branch']} ({Path(best['worktree']).name})"
        elif claim:
            status = "CLAIMED"
            location = f"claim:{claim.get('branch', '?')} ({claim.get('worker', '?')})"

        targets_out.append(
            {
                **tgt,
                "status": status,
                "location": location,
                "stats": stats,
                "worktree_hits": wt_hits,
                "claim": claim,
            }
        )

    # Also detect any unregistered Lean files in main or active worktrees
    for wt in wt_details:
        for rel, li in wt["lean_files"].items():
            if rel not in seen_lean_paths:
                seen_lean_paths.add(rel)
                is_main = wt["is_main"]
                any_working = any(m.get("status") == "working" for m in wt["miners"])
                if is_main:
                    st = (
                        "VERIFIED"
                        if li["sorry_count"] == 0 and li["axiom_count"] == 0
                        else "MINING"
                    )
                    loc = f"main ({rel})"
                else:
                    st = (
                        "UNMERGED_DONE"
                        if not any_working
                        and li["sorry_count"] == 0
                        and li["axiom_count"] == 0
                        and (li["theorem_count"] > 0 or li["def_count"] > 0)
                        else "MINING"
                    )
                    loc = f"{wt.get('branch', '?')} ({Path(wt['path']).name})"
                targets_out.append(
                    {
                        "id": f"unregistered_{rel.replace('/', '_').replace('.', '_')}",
                        "vein": rel.split("/")[1] if "/" in rel else "Other",
                        "name": Path(rel).stem,
                        "module": rel.removesuffix(".lean").replace("/", "."),
                        "lean_path": rel,
                        "rtl_path": None,
                        "keywords": [Path(rel).stem.lower()],
                        "expected_theorems": [],
                        "status": st,
                        "location": loc,
                        "stats": {
                            "lines": li["lines"],
                            "theorem_count": li["theorem_count"],
                            "def_count": li["def_count"],
                            "sorry_count": li["sorry_count"],
                            "axiom_count": li["axiom_count"],
                            "theorems": li["theorems"],
                            "defs": li["defs"],
                            "rtl_exists": False,
                        },
                        "worktree_hits": [] if is_main else [{"branch": wt.get("branch"), "worktree": wt["path"], "miners": wt["miners"]}],
                        "claim": None,
                    }
                )

    return {
        "generated_at": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
        "veins": reg.get("veins", []),
        "papers": reg.get("papers", []),
        "targets": targets_out,
        "worktrees": wt_details,
        "active_miners": active_miners,
    }


def progress_bar(done: int, total: int, width: int = 16) -> str:
    if total <= 0:
        return "[" + ("░" * width) + "]   0%"
    ratio = min(1.0, max(0.0, done / total))
    filled = round(ratio * width)
    pct = round(ratio * 100)
    return f"[{'█' * filled}{'░' * (width - filled)}] {pct:3d}%"


def compute_vein_summary(snapshot: dict[str, Any]) -> list[dict[str, Any]]:
    by_vein: dict[str, list[dict[str, Any]]] = {}
    for t in snapshot["targets"]:
        by_vein.setdefault(t["vein"], []).append(t)

    summaries: list[dict[str, Any]] = []
    known_ids = {v["id"] for v in snapshot["veins"]}
    vein_list = list(snapshot["veins"])
    for vid in by_vein:
        if vid not in known_ids:
            vein_list.append({"id": vid, "title": vid, "theme": "Other", "description": ""})

    for v in vein_list:
        items = by_vein.get(v["id"], [])
        verified = sum(1 for t in items if t["status"] == "VERIFIED")
        unmerged_done = sum(1 for t in items if t["status"] == "UNMERGED_DONE")
        mining = sum(1 for t in items if t["status"] in ("MINING", "CLAIMED"))
        unexplored = sum(1 for t in items if t["status"] == "UNEXPLORED")
        theorems = sum(t["stats"]["theorem_count"] for t in items)
        sorries = sum(t["stats"]["sorry_count"] for t in items)
        summaries.append(
            {
                **v,
                "total": len(items),
                "verified": verified,
                "unmerged_done": unmerged_done,
                "mining": mining,
                "unexplored": unexplored,
                "theorems": theorems,
                "sorries": sorries,
            }
        )
    return summaries


def compute_paper_summary(snap: dict[str, Any]) -> list[dict[str, Any]]:
    """Group registered targets by the paper that owns them.

    Paper metadata lives in the registry's top-level `papers` list; each
    target names its owning paper in `paper`.  Counts are derived from the
    target stats, so the dashboard cannot drift from the lemma index.
    """
    by_paper: dict[str, list[dict[str, Any]]] = {}
    for t in snap["targets"]:
        pid = t.get("paper")
        if pid:
            by_paper.setdefault(pid, []).append(t)

    summaries: list[dict[str, Any]] = []
    known: set[str] = set()
    for p in snap.get("papers", []):
        items = by_paper.get(p["id"], [])
        known.add(p["id"])
        summaries.append(
            {
                **p,
                "targets": len(items),
                "verified": sum(1 for t in items if t["status"] == "VERIFIED"),
                "theorems": sum(t["stats"]["theorem_count"] for t in items),
                "modules": sum(1 for t in items if t.get("lean_path")),
                "meta": bool(p.get("meta")),
                "companion": p.get("companion"),
            }
        )

    orphans = [t for t in snap["targets"] if t.get("paper") not in known]
    if orphans:
        summaries.append(
            {
                "id": "(unassigned)",
                "title": "Targets without a paper assignment",
                "venue": "-",
                "path": "",
                "targets": len(orphans),
                "verified": sum(1 for t in orphans if t["status"] == "VERIFIED"),
                "theorems": sum(t["stats"]["theorem_count"] for t in orphans),
                "modules": sum(1 for t in orphans if t.get("lean_path")),
                "meta": False,
            }
        )
    return summaries


def cmd_status(args: argparse.Namespace) -> int:
    snap = collect_snapshot()
    if args.json:
        print(json.dumps(snap, indent=2, ensure_ascii=False))
        return 0

    targets = snap["targets"]
    total = len(targets)
    verified = sum(1 for t in targets if t["status"] == "VERIFIED")
    unmerged_done = sum(1 for t in targets if t["status"] == "UNMERGED_DONE")
    mining = sum(1 for t in targets if t["status"] in ("MINING", "CLAIMED"))
    unexplored = sum(1 for t in targets if t["status"] == "UNEXPLORED")
    total_theorems = sum(t["stats"]["theorem_count"] for t in targets)
    verified_theorems = sum(
        t["stats"]["theorem_count"] for t in targets if t["status"] == "VERIFIED"
    )
    total_sorries = sum(t["stats"]["sorry_count"] for t in targets)

    print("==========================================================================")
    print(f" SilicaMine 採掘状況マップ  ({snap['generated_at']})")
    print("==========================================================================")
    print(
        f" Overall (main verified): {progress_bar(verified, total)}  "
        f"({verified}/{total} targets, {verified_theorems} verified theorems)"
    )
    print(
        f" Active + Unmerged      : {progress_bar(verified + unmerged_done + mining, total)}  "
        f"(verified={verified}, unmerged_done={unmerged_done}, mining={mining}, unexplored={unexplored}, total_theorems={total_theorems}, sorry={total_sorries})"
    )
    print()

    print("--- 鉱脈別進捗 (By Vein) ---")
    for vs in compute_vein_summary(snap):
        bar = progress_bar(vs["verified"], vs["total"], width=12)
        print(
            f"  {vs['id']:<12} {bar}  "
            f"verified={vs['verified']}/{vs['total']}  "
            f"mining/wt={vs['mining'] + vs['unmerged_done']}  "
            f"theorems={vs['theorems']}  sorry={vs['sorries']}"
        )
    print()

    print("--- 論文カバレッジ (Papers) ---")
    for ps in compute_paper_summary(snap):
        if ps.get("companion"):
            print(f"  {ps['id']:<20} companion of {ps['companion']} ({ps['venue']})")
        elif ps["meta"]:
            print(f"  {ps['id']:<20} meta-paper ({ps['venue']})")
        else:
            print(
                f"  {ps['id']:<20} {ps['verified']}/{ps['targets']} targets, "
                f"{ps['theorems']} thm, {ps['modules']} modules  ({ps['venue']})"
            )
    print()

    print("--- 稼働中マイナー & Worktree (Active Miners) ---")
    feature_wts = [w for w in snap["worktrees"] if not w["is_main"]]
    if not feature_wts and not snap["active_miners"]:
        print("  (active worktrees/miners: none)")
    else:
        for wt in feature_wts:
            miners = wt["miners"]
            miner_str = (
                ", ".join(f"{m['name']}[{m['agent']}:{m['status']}]" for m in miners)
                if miners
                else "no live hc worker"
            )
            lean_summary = []
            for rel, li in wt["lean_files"].items():
                lean_summary.append(
                    f"{Path(rel).name}({li['theorem_count']}thm/{li['sorry_count']}sorry/{li['lines']}L)"
                )
            files_str = ", ".join(lean_summary) if lean_summary else (
                f"{len(wt['changed_files'])} changed files"
                if wt["changed_files"]
                else "no changes yet"
            )
            print(f"  * branch={wt.get('branch')}  wt={Path(wt['path']).name}")
            print(f"    miner : {miner_str}")
            print(f"    files : {files_str}")
    print()

    print("--- 坑道一覧 (Targets) ---")
    print(
        f"  {'STATUS':<14} {'VEIN':<11} {'TARGET':<24} {'THM':>4} {'SRY':>3} {'RTL':>3}  {'LOCATION'}"
    )
    print("  " + "-" * 86)
    for t in targets:
        st = t["status"]
        rtl_flag = "yes" if t["stats"]["rtl_exists"] else "-"
        print(
            f"  {st:<14} {t['vein']:<11} {t['id']:<24} "
            f"{t['stats']['theorem_count']:>4} {t['stats']['sorry_count']:>3} {rtl_flag:>3}  {t['location']}"
        )
    return 0


def tokenize(text: str) -> set[str]:
    return {
        tok
        for tok in re.split(r"[^a-z0-9]+", text.lower())
        if len(tok) >= 2
    }


def scan_external_packages(query: str) -> list[dict[str, Any]]:
    q_low = query.lower()
    q_tokens = tokenize(query)
    hits: list[dict[str, Any]] = []
    pkg_roots = [ROOT_DIR / ".lake" / "packages"]
    for wt in list_worktrees():
        p = Path(wt["path"]) / ".lake" / "packages"
        if p.exists() and p not in pkg_roots:
            pkg_roots.append(p)

    for pkg_root in pkg_roots:
        if not pkg_root.exists():
            continue
        for lean_file in pkg_root.rglob("*.lean"):
            try:
                text = lean_file.read_text(encoding="utf-8", errors="replace")
            except Exception:
                continue
            for idx, line in enumerate(text.splitlines(), start=1):
                m = DECL_RE.match(line)
                if not m:
                    continue
                kind, name = m.group(1), m.group(2)
                if kind not in ("theorem", "lemma"):
                    continue
                name_low = name.lower()
                if q_low in name_low or (q_tokens and q_tokens.issubset(tokenize(name))):
                    hits.append(
                        {
                            "name": name,
                            "file": str(lean_file),
                            "line": idx,
                        }
                    )
                    if len(hits) >= 20:
                        return hits
    return hits


def cmd_check(args: argparse.Namespace) -> int:
    snap = collect_snapshot()
    query = args.query.strip()
    q_low = query.lower()
    q_tokens = tokenize(query)

    exact_targets: list[dict[str, Any]] = []
    similar_targets: list[dict[str, Any]] = []
    theorem_hits: list[dict[str, Any]] = []

    for t in snap["targets"]:
        hay_exact = [
            t["id"].lower(),
            t["module"].lower(),
            (t.get("lean_path") or "").lower(),
            t["name"].lower(),
            Path(t.get("lean_path") or "").stem.lower(),
        ]
        kw_list = [k.lower() for k in t.get("keywords", [])]
        is_exact = any(
            q_low == h or (len(q_low) >= 4 and (q_low in h or h in q_low and len(h) >= 4))
            for h in hay_exact
            if h
        ) or any(q_low == k or (len(q_low) >= 4 and q_low in k) for k in kw_list)

        target_tokens = tokenize(
            " ".join(
                [t["id"], t["name"], t["module"], t.get("lean_path") or ""]
                + t.get("keywords", [])
                + t.get("expected_theorems", [])
            )
        )
        overlap = len(q_tokens & target_tokens) if q_tokens else 0

        if is_exact:
            exact_targets.append(t)
        elif overlap >= max(1, len(q_tokens)) or (len(q_tokens) >= 2 and overlap >= 2):
            similar_targets.append(t)

        for thm in t["stats"]["theorems"]:
            thm_low = thm["name"].lower()
            if q_low == thm_low or (len(q_low) >= 4 and q_low in thm_low) or (
                len(q_tokens) >= 2 and q_tokens.issubset(tokenize(thm["name"]))
            ):
                theorem_hits.append(
                    {
                        "target_id": t["id"],
                        "status": t["status"],
                        "location": t["location"],
                        **thm,
                    }
                )

    external_hits = scan_external_packages(query) if args.external else []

    # Determine verdict
    verdict = "CLEAR_TO_MINE"
    exit_code = 0

    if any(t["status"] == "VERIFIED" for t in exact_targets) or any(
        h["status"] == "VERIFIED" for h in theorem_hits
    ):
        verdict = "ALREADY_MINED"
        exit_code = 10
    elif any(t["status"] in ("MINING", "UNMERGED_DONE", "CLAIMED") for t in exact_targets) or any(
        h["status"] in ("MINING", "UNMERGED_DONE") for h in theorem_hits
    ):
        verdict = "IN_PROGRESS"
        exit_code = 11
    elif exact_targets or similar_targets or theorem_hits or external_hits:
        verdict = "SIMILAR_EXISTS"
        exit_code = 12

    result = {
        "query": query,
        "verdict": verdict,
        "exit_code": exit_code,
        "exact_targets": [
            {
                "id": t["id"],
                "name": t["name"],
                "status": t["status"],
                "location": t["location"],
                "theorems": [x["name"] for x in t["stats"]["theorems"]],
            }
            for t in exact_targets
        ],
        "theorem_hits": theorem_hits,
        "similar_targets": [
            {"id": t["id"], "name": t["name"], "status": t["status"], "location": t["location"]}
            for t in similar_targets
        ],
        "external_hits": external_hits,
    }

    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
        return exit_code

    print(f"Query  : {query}")
    print(f"Verdict: {verdict} (exit {exit_code})")
    if exact_targets:
        print("Matching targets:")
        for t in exact_targets:
            print(
                f"  - [{t['status']}] {t['id']} ({t['name']}) @ {t['location']} "
                f"({t['stats']['theorem_count']} theorems, {t['stats']['sorry_count']} sorry)"
            )
            if t["stats"]["theorems"]:
                names = ", ".join(x["name"] for x in t["stats"]["theorems"][:8])
                print(f"    theorems: {names}")
    if theorem_hits:
        print("Matching theorems:")
        for h in theorem_hits[:12]:
            print(f"  - [{h['status']}] {h['name']} (line {h['line']}) @ {h['location']}")
    if similar_targets:
        print("Related / reusable targets:")
        for t in similar_targets:
            print(f"  - [{t['status']}] {t['id']} ({t['name']}) @ {t['location']}")
    if external_hits:
        print("External (.lake/packages) theorems:")
        for eh in external_hits[:10]:
            print(f"  - {eh['name']} ({eh['file']}:{eh['line']})")
    if verdict == "CLEAR_TO_MINE":
        print("No existing proof or active worktree conflict found. Clear to mine!")
    return exit_code


def cmd_claim(args: argparse.Namespace) -> int:
    reg = load_registry()
    snap = collect_snapshot()
    tgt = next((t for t in snap["targets"] if t["id"] == args.target_id), None)
    if tgt is None:
        print(f"ERROR: Unknown target_id '{args.target_id}'", file=sys.stderr)
        return 2

    if not args.force:
        if tgt["status"] == "VERIFIED":
            print(
                f"REFUSED: '{args.target_id}' is ALREADY VERIFIED at {tgt['location']}.",
                file=sys.stderr,
            )
            return 10
        if tgt["status"] in ("MINING", "UNMERGED_DONE", "CLAIMED"):
            print(
                f"REFUSED: '{args.target_id}' is already {tgt['status']} at {tgt['location']}. Use --force to override.",
                file=sys.stderr,
            )
            return 11

    reg.setdefault("claims", {})[args.target_id] = {
        "worker": args.worker,
        "branch": args.branch,
        "worktree": args.worktree or "",
        "claimed_at": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
    }
    save_registry(reg)
    print(f"Claimed '{args.target_id}' for worker='{args.worker}' branch='{args.branch}'.")
    return 0


def cmd_release(args: argparse.Namespace) -> int:
    reg = load_registry()
    claims = reg.get("claims", {})
    if args.target_id in claims:
        del claims[args.target_id]
        save_registry(reg)
        print(f"Released claim for '{args.target_id}'.")
    else:
        print(f"No active claim for '{args.target_id}'.")
    return 0


def render_markdown(snap: dict[str, Any]) -> str:
    targets = snap["targets"]
    total = len(targets)
    verified = sum(1 for t in targets if t["status"] == "VERIFIED")
    unmerged_done = sum(1 for t in targets if t["status"] == "UNMERGED_DONE")
    mining = sum(1 for t in targets if t["status"] in ("MINING", "CLAIMED"))
    unexplored = sum(1 for t in targets if t["status"] == "UNEXPLORED")
    total_theorems = sum(t["stats"]["theorem_count"] for t in targets)

    lines: list[str] = [
        "# SilicaMine 採掘状況マップ (Mining Map)",
        "",
        f"> Generated at `{snap['generated_at']}` by `scripts/mine_map.py render`",
        "",
        "## 1. 全体サマリー",
        "",
        f"- **Main 検証済み**: `{verified} / {total}` 坑道",
        f"- **Worktree 採掘完了（未マージ）**: `{unmerged_done}` 坑道",
        f"- **現在採掘中**: `{mining}` 坑道",
        f"- **未踏（未着手）**: `{unexplored}` 坑道",
        f"- **観測された定理総数**: `{total_theorems}` 件",
        "",
        "## 2. 論文カバレッジ (Paper Coverage)",
        "",
        "各ターゲットは、そのモジュールを所有する論文に割り当てられている。"
        "件数は §6 のターゲット表と同じ統計から算出される。",
        "",
        "| Paper | Venue | Targets | Theorems | Source |",
        "| --- | --- | :---: | :---: | --- |",
    ]

    for ps in compute_paper_summary(snap):
        if ps.get("companion"):
            targets_cell = f"_companion of {ps['companion']}_"
        elif ps["meta"]:
            targets_cell = "_meta-paper_"
        else:
            targets_cell = f"{ps['verified']} / {ps['targets']}"
        src = f"[`{ps['path']}/`](../{ps['path']}/)" if ps["path"] else "-"
        lines.append(
            f"| **{ps['id']}**<br/>{ps['title']} | {ps['venue']} | "
            f"{targets_cell} | {ps['theorems']} | {src} |"
        )

    lines.extend(
        [
            "",
        "## 3. 鉱脈マップ (Mermaid)",
        "",
        "```mermaid",
        "flowchart LR",
        '    Root["SilicaMine (真理鉱山)"]',
    ]
    )

    for vs in compute_vein_summary(snap):
        vid = vs["id"]
        vlabel = f"{vid} ({vs['verified']}/{vs['total']})"
        lines.append(f'    Root --> V_{vid}["{vlabel}"]')

    lines.append("")
    for t in targets:
        nid = re.sub(r"[^A-Za-z0-9_]", "_", t["id"])
        vid = t["vein"]
        thm_cnt = t["stats"]["theorem_count"]
        sry_cnt = t["stats"]["sorry_count"]
        badge = {
            "VERIFIED": "VERIFIED",
            "UNMERGED_DONE": "READY",
            "MINING": "MINING",
            "CLAIMED": "CLAIMED",
            "UNEXPLORED": "TODO",
        }.get(t["status"], t["status"])
        safe_name = t["name"].replace('"', "'")
        paper_tag = f"<br/>paper: {t['paper']}" if t.get("paper") else ""
        lines.append(
            f'    V_{vid} --> T_{nid}["{safe_name}<br/>[{badge}] {thm_cnt} thm / {sry_cnt} sorry{paper_tag}"]'
        )
        cls = {
            "VERIFIED": "verified",
            "UNMERGED_DONE": "ready",
            "MINING": "mining",
            "CLAIMED": "mining",
            "UNEXPLORED": "todo",
        }.get(t["status"], "todo")
        lines.append(f"    class T_{nid} {cls}")

    lines.extend(
        [
            "",
            "    classDef verified fill:#14532d,stroke:#22c55e,color:#f0fdf4",
            "    classDef ready fill:#1e3a8a,stroke:#3b82f6,color:#eff6ff",
            "    classDef mining fill:#78350f,stroke:#f59e0b,color:#fffbeb",
            "    classDef todo fill:#1f2937,stroke:#6b7280,color:#d1d5db",
            "```",
            "",
            "## 4. 鉱脈別進捗",
            "",
            "| 鉱脈 | テーマ | Main 検証済 | 採掘中 / 未マージ | 定理数 | `sorry` |",
            "| --- | --- | :---: | :---: | :---: | :---: |",
        ]
    )

    for vs in compute_vein_summary(snap):
        lines.append(
            f"| **{vs['id']}** | {vs['theme']} | {vs['verified']} / {vs['total']} | "
            f"{vs['mining'] + vs['unmerged_done']} | {vs['theorems']} | {vs['sorries']} |"
        )

    lines.extend(
        [
            "",
            "## 5. 稼働中マイナー & Worktree",
            "",
        ]
    )
    feature_wts = [w for w in snap["worktrees"] if not w["is_main"]]
    if not feature_wts:
        lines.append("_現在アクティブな worktree はありません。_")
    else:
        lines.append("| Branch | Worktree | Worker | Status | Lean Files |")
        lines.append("| --- | --- | --- | --- | --- |")
        for wt in feature_wts:
            miners = wt["miners"]
            wname = ", ".join(f"`{m['name']}` ({m['agent']})" for m in miners) if miners else "-"
            wstatus = ", ".join(str(m["status"]) for m in miners) if miners else "-"
            fstr = ", ".join(
                f"`{Path(r).name}` ({li['theorem_count']} thm, {li['sorry_count']} sorry)"
                for r, li in wt["lean_files"].items()
            ) or f"{len(wt['changed_files'])} changed"
            lines.append(
                f"| `{wt.get('branch')}` | `{Path(wt['path']).name}` | {wname} | {wstatus} | {fstr} |"
            )

    lines.extend(
        [
            "",
            "## 6. 坑道・定理インデックス（既掘チェック用）",
            "",
            "| Status | Vein | Target | Module / Path | Paper | Theorems | `sorry` | Location |",
            "| --- | --- | --- | --- | --- | :---: | :---: | --- |",
        ]
    )
    for t in targets:
        path_disp = t.get("lean_path") or t.get("doc_path") or t["module"]
        if t["status"] == "VERIFIED" and path_disp and (ROOT_DIR / path_disp).exists():
            path_md = f"[`{path_disp}`](../{path_disp})"
        else:
            path_md = f"`{path_disp}`"
        paper = t.get("paper")
        paper_md = f"[`{paper}`](../papers/{paper}/)" if paper else "-"
        lines.append(
            f"| `{t['status']}` | {t['vein']} | {t['name']} | {path_md} | "
            f"{paper_md} | {t['stats']['theorem_count']} | {t['stats']['sorry_count']} | `{t['location']}` |"
        )

    lines.extend(["", "### 確認済み定理一覧", ""])
    for t in targets:
        if not t["stats"]["theorems"]:
            continue
        lines.append(f"- **{t['module']}** (`{t['status']}` @ `{t['location']}`)")
        for thm in t["stats"]["theorems"]:
            lines.append(f"  - `{thm['name']}` (L{thm['line']})")

    lines.append("")
    return "\n".join(lines)


def render_html(snap: dict[str, Any]) -> str:
    payload = {
        **snap,
        "vein_summary": compute_vein_summary(snap),
        "paper_summary": compute_paper_summary(snap),
        "repo_url": GITHUB_REPO_URL,
    }
    json_blob = json.dumps(payload, ensure_ascii=False).replace("</", "<\\/")
    generated = html.escape(snap["generated_at"])

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>SilicaMine — Formal Hardware Verification Dashboard</title>
  <style>
    :root {{
      --bg: #0b1020;
      --panel: #121a2e;
      --border: #24314f;
      --text: #e5ecf6;
      --muted: #93a4c3;
      --green: #22c55e;
      --blue: #3b82f6;
      --amber: #f59e0b;
      --gray: #64748b;
      --red: #ef4444;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      padding: 24px;
      font-family: ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
      background: var(--bg);
      color: var(--text);
      line-height: 1.5;
    }}
    a {{ color: #93c5fd; text-decoration: none; }}
    a:hover {{ text-decoration: underline; }}
    .container {{ max-width: 1240px; margin: 0 auto; }}
    header {{
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 12px;
      border-bottom: 1px solid var(--border); padding-bottom: 14px; margin-bottom: 20px;
    }}
    h1 {{ margin: 0; font-size: 1.6rem; }}
    .meta {{ color: var(--muted); font-size: 0.9rem; }}
    .nav-links {{ display: flex; gap: 12px; align-items: center; font-size: 0.9rem; }}
    .pill {{
      display: inline-block; padding: 4px 10px; border-radius: 999px;
      border: 1px solid var(--border); background: #0f172a; color: var(--text);
      font-size: 0.8rem; cursor: pointer;
    }}
    .pill.active {{ border-color: var(--blue); background: rgba(59,130,246,0.2); color: #bfdbfe; }}
    .grid {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); gap: 12px; margin-bottom: 20px; }}
    .card {{
      background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 14px 16px;
    }}
    .card .label {{ color: var(--muted); font-size: 0.85rem; }}
    .card .value {{ font-size: 1.7rem; font-weight: 700; margin-top: 4px; }}
    .section {{ background: var(--panel); border: 1px solid var(--border); border-radius: 10px; padding: 16px; margin-bottom: 20px; }}
    .section h2 {{ margin: 0 0 12px 0; font-size: 1.1rem; }}
    .bar-wrap {{ background: #1e293b; border-radius: 999px; height: 10px; overflow: hidden; margin-top: 6px; }}
    .bar-fill {{ height: 100%; background: linear-gradient(90deg, var(--green), var(--blue)); }}
    .vein-row {{ display: grid; grid-template-columns: 150px 1fr 180px; gap: 12px; align-items: center; padding: 6px 0; border-bottom: 1px solid #1b2540; }}
    .vein-row:last-child {{ border-bottom: none; }}
    .mine-map {{ display: grid; grid-template-columns: repeat(auto-fit, minmax(230px, 1fr)); gap: 12px; }}
    .vein-card {{ background: #0d1426; border: 1px solid var(--border); border-radius: 10px; padding: 12px; }}
    .vein-card h3 {{ margin: 0 0 8px 0; font-size: 0.95rem; display: flex; justify-content: space-between; }}
    .chip {{
      display: block; width: 100%; text-align: left; margin-bottom: 6px; padding: 7px 9px;
      border-radius: 8px; border: 1px solid var(--border); background: var(--panel);
      color: var(--text); font-size: 0.82rem; cursor: pointer;
    }}
    .chip:last-child {{ margin-bottom: 0; }}
    .chip.st-VERIFIED {{ border-left: 4px solid var(--green); }}
    .chip.st-UNMERGED_DONE {{ border-left: 4px solid var(--blue); }}
    .chip.st-MINING, .chip.st-CLAIMED {{ border-left: 4px solid var(--amber); }}
    .chip.st-UNEXPLORED {{ border-left: 4px solid var(--gray); opacity: 0.82; }}
    .filter-bar {{ display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 10px; }}
    input[type="search"] {{
      width: 100%; padding: 10px 12px; border-radius: 8px; border: 1px solid var(--border);
      background: #0a0f1d; color: var(--text); font-size: 0.95rem; margin-bottom: 10px;
    }}
    table {{ width: 100%; border-collapse: collapse; font-size: 0.9rem; }}
    th, td {{ text-align: left; padding: 8px 10px; border-bottom: 1px solid #1b2540; vertical-align: top; }}
    th {{ color: var(--muted); font-weight: 600; }}
    .badge {{
      display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 0.75rem; font-weight: 700;
    }}
    .b-VERIFIED {{ background: rgba(34,197,94,0.18); color: #86efac; border: 1px solid rgba(34,197,94,0.4); }}
    .b-UNMERGED_DONE {{ background: rgba(59,130,246,0.18); color: #93c5fd; border: 1px solid rgba(59,130,246,0.4); }}
    .b-MINING, .b-CLAIMED {{ background: rgba(245,158,11,0.18); color: #fcd34d; border: 1px solid rgba(245,158,11,0.4); }}
    .b-UNEXPLORED {{ background: rgba(100,116,139,0.18); color: #cbd5e1; border: 1px solid rgba(100,116,139,0.4); }}
    code {{ font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.85em; color: #c7d2fe; }}
    .thm-list {{ margin-top: 4px; color: var(--muted); font-size: 0.8rem; line-height: 1.7; }}
    .verdict-box {{ padding: 10px 12px; border-radius: 8px; margin-bottom: 12px; font-size: 0.9rem; background: #0f172a; border: 1px solid var(--border); }}
  </style>
</head>
<body>
  <div class="container">
    <header>
      <div>
        <h1>SilicaMine — Formal Verification Dashboard</h1>
        <div class="meta">Generated: {generated}</div>
      </div>
      <div class="nav-links">
        <a class="pill" href="{GITHUB_REPO_URL}" target="_blank" rel="noopener">GitHub Repo</a>
        <a class="pill" href="{GITHUB_REPO_URL}/releases/tag/papers-latest" target="_blank" rel="noopener">Paper PDFs</a>
        <a class="pill" href="{GITHUB_REPO_URL}/blob/main/docs/mine_map.md" target="_blank" rel="noopener">Mermaid Map</a>
        <a class="pill" href="{GITHUB_REPO_URL}/actions" target="_blank" rel="noopener">CI / Pages</a>
      </div>
    </header>

    <div class="grid" id="summary-cards"></div>

    <div class="section">
      <h2>Papers — Which Targets Are Written Up</h2>
      <div id="papers"></div>
    </div>

    <div class="section">
      <h2>Mine Map — Click any target to filter below</h2>
      <div class="mine-map" id="mine-map"></div>
    </div>

    <div class="section">
      <h2>Progress by Vein</h2>
      <div id="veins"></div>
    </div>

    <div class="section">
      <h2>Active Miners &amp; Worktrees</h2>
      <div id="miners"></div>
    </div>

    <div class="section">
      <h2>Already-Mined Checker &amp; Target Index</h2>
      <div class="filter-bar" id="vein-filters"></div>
      <input type="search" id="search" placeholder="Search targets, modules, or theorems (e.g. ripple carry, Axi4Lite, rca_toNat, FP8, Booth...)" />
      <div class="verdict-box" id="check-verdict">Enter a keyword to instantly check whether a target or theorem is ALREADY_MINED, IN_PROGRESS, or CLEAR_TO_MINE.</div>
      <table>
        <thead>
          <tr><th>Status</th><th>Vein</th><th>Target / Module</th><th>Paper</th><th>Theorems &amp; RTL</th><th>Location</th></tr>
        </thead>
        <tbody id="targets-body"></tbody>
      </table>
    </div>
  </div>

  <script>
    const DATA = {json_blob};
    const targets = DATA.targets;
    const repoUrl = DATA.repo_url || "{GITHUB_REPO_URL}";
    let activeVein = "ALL";

    function esc(s) {{
      return String(s ?? "").replace(/[&<>"']/g, c => ({{
        "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
      }}[c]));
    }}

    const verified = targets.filter(t => t.status === "VERIFIED").length;
    const active = targets.filter(t => ["MINING", "UNMERGED_DONE", "CLAIMED"].includes(t.status)).length;
    const unexplored = targets.filter(t => t.status === "UNEXPLORED").length;
    const thmTotal = targets.reduce((a, t) => a + t.stats.theorem_count, 0);
    const paperTotal = DATA.paper_summary.filter(p => p.id !== "(unassigned)").length;

    document.getElementById("summary-cards").innerHTML = `
      <div class="card"><div class="label">Verified on Main</div><div class="value" style="color:var(--green)">${{verified}} / ${{targets.length}}</div></div>
      <div class="card"><div class="label">Active / Unmerged</div><div class="value" style="color:var(--amber)">${{active}}</div></div>
      <div class="card"><div class="label">Unexplored Targets</div><div class="value" style="color:var(--gray)">${{unexplored}}</div></div>
      <div class="card"><div class="label">Verified Theorems</div><div class="value" style="color:var(--blue)">${{thmTotal}}</div></div>
      <div class="card"><div class="label">Papers</div><div class="value" style="color:var(--green)">${{paperTotal}}</div></div>
    `;

    document.getElementById("papers").innerHTML =
      `<table><thead><tr><th>Paper</th><th>Venue</th><th>Targets</th><th>Coverage</th><th>Source</th></tr></thead><tbody>` +
      DATA.paper_summary.map(p => {{
        const targetsCell = p.companion
          ? `<span class="meta">companion short</span>`
          : p.meta
            ? `<span class="meta">meta-paper</span>`
            : `<span class="badge b-${{p.verified === p.targets && p.targets > 0 ? "VERIFIED" : "UNEXPLORED"}}">${{p.verified}} / ${{p.targets}}</span>`;
        const src = p.path
          ? `<a href="${{repoUrl}}/blob/main/${{esc(p.path)}}/main.tex" target="_blank" rel="noopener"><code>${{esc(p.path)}}/main.tex</code></a>`
          : "-";
        const coverage = p.companion
          ? `<span class="meta">reuses ${{esc(p.companion)}}</span>`
          : p.meta
            ? `<span class="meta">no modules (meta-paper)</span>`
            : `${{p.theorems}} thm · ${{p.modules}} modules`;
        return `<tr>
          <td><strong>${{esc(p.id)}}</strong><br/><span class="meta">${{esc(p.title)}}</span></td>
          <td>${{esc(p.venue)}}</td>
          <td>${{targetsCell}}</td>
          <td>${{coverage}}</td>
          <td>${{src}}</td>
        </tr>`;
      }}).join("") + `</tbody></table>`;

    document.getElementById("mine-map").innerHTML = DATA.vein_summary.map(v => {{
      const vTargets = targets.filter(t => t.vein === v.id);
      const chips = vTargets.map(t => `
        <button class="chip st-${{esc(t.status)}}" data-query="${{esc(t.id)}}">
          <div><strong>${{esc(t.name)}}</strong></div>
          <div class="meta">${{esc(t.status)}} · ${{t.stats.theorem_count}} thm / ${{t.stats.sorry_count}} sorry · ${{esc(t.paper || "no paper")}}</div>
        </button>
      `).join("");
      return `
        <div class="vein-card">
          <h3><span>${{esc(v.id)}}</span><span class="meta">${{v.verified}}/${{v.total}}</span></h3>
          ${{chips}}
        </div>
      `;
    }}).join("");

    document.getElementById("mine-map").addEventListener("click", e => {{
      const btn = e.target.closest(".chip");
      if (!btn) return;
      const q = btn.getAttribute("data-query") || "";
      activeVein = "ALL";
      updateFilterPills();
      const searchEl = document.getElementById("search");
      searchEl.value = q;
      renderTable(q);
      searchEl.scrollIntoView({{ behavior: "smooth", block: "center" }});
    }});

    document.getElementById("veins").innerHTML = DATA.vein_summary.map(v => {{
      const pct = v.total ? Math.round((v.verified / v.total) * 100) : 0;
      return `
        <div class="vein-row">
          <div><strong>${{esc(v.id)}}</strong><div class="meta">${{esc(v.theme)}}</div></div>
          <div>
            <div class="meta">${{v.verified}} / ${{v.total}} verified (${{pct}}%) · ${{v.mining + v.unmerged_done}} active</div>
            <div class="bar-wrap"><div class="bar-fill" style="width:${{pct}}%"></div></div>
          </div>
          <div class="meta" style="text-align:right">${{v.theorems}} theorems · ${{v.sorries}} sorry</div>
        </div>
      `;
    }}).join("");

    const featWts = DATA.worktrees.filter(w => !w.is_main);
    document.getElementById("miners").innerHTML = featWts.length === 0
      ? '<div class="meta">No active local worktrees (GitHub Pages builds reflect the committed <code>main</code> snapshot).</div>'
      : `<table><thead><tr><th>Branch</th><th>Worker</th><th>Status</th><th>Lean Files</th></tr></thead><tbody>` +
        featWts.map(w => {{
          const mstr = w.miners.map(m => `<code>${{esc(m.name)}}</code> (${{esc(m.agent)}})`).join(", ") || "-";
          const st = w.miners.map(m => esc(m.status)).join(", ") || "-";
          const files = Object.entries(w.lean_files).map(([k, v]) =>
            `<code>${{esc(k)}}</code> (${{v.theorem_count}} thm / ${{v.sorry_count}} sorry / ${{v.lines}}L)`
          ).join("<br/>") || `${{w.changed_files.length}} changed`;
          return `<tr><td><code>${{esc(w.branch)}}</code></td><td>${{mstr}}</td><td>${{st}}</td><td>${{files}}</td></tr>`;
        }}).join("") + `</tbody></table>`;

    const veinIds = ["ALL", ...DATA.vein_summary.map(v => v.id)];
    function updateFilterPills() {{
      document.getElementById("vein-filters").innerHTML = veinIds.map(vid =>
        `<button class="pill ${{activeVein === vid ? "active" : ""}}" data-vein="${{esc(vid)}}">${{esc(vid)}}</button>`
      ).join("");
    }}
    document.getElementById("vein-filters").addEventListener("click", e => {{
      const btn = e.target.closest("[data-vein]");
      if (!btn) return;
      activeVein = btn.getAttribute("data-vein");
      updateFilterPills();
      renderTable(document.getElementById("search").value);
    }});
    updateFilterPills();

    function renderTable(q) {{
      const ql = q.trim().toLowerCase();
      const filtered = targets.filter(t => {{
        if (activeVein !== "ALL" && t.vein !== activeVein) return false;
        if (!ql) return true;
        const hay = [
          t.id, t.name, t.module, t.lean_path || "", t.location,
          t.paper || "",
          ...(t.keywords || []),
          ...(t.stats.theorems || []).map(x => x.name)
        ].join(" ").toLowerCase();
        return hay.includes(ql);
      }});

      const verdictBox = document.getElementById("check-verdict");
      if (!ql) {{
        verdictBox.textContent = "Enter a keyword to instantly check whether a target or theorem is ALREADY_MINED, IN_PROGRESS, or CLEAR_TO_MINE.";
      }} else if (filtered.some(t => t.status === "VERIFIED")) {{
        verdictBox.innerHTML = `<strong style="color:var(--green)">ALREADY_MINED</strong>: Matching verified target/theorem already exists on <code>main</code> for "<code>${{esc(ql)}}</code>".`;
      }} else if (filtered.some(t => ["MINING", "UNMERGED_DONE", "CLAIMED"].includes(t.status))) {{
        verdictBox.innerHTML = `<strong style="color:var(--amber)">IN_PROGRESS</strong>: "<code>${{esc(ql)}}</code>" is currently being mined in another worktree/branch.`;
      }} else if (filtered.length > 0) {{
        verdictBox.innerHTML = `<strong style="color:var(--blue)">UNEXPLORED TARGET</strong>: Registered target exists but has not been started yet.`;
      }} else {{
        verdictBox.innerHTML = `<strong style="color:#86efac">CLEAR_TO_MINE</strong>: No duplicate verified theorems or active worktree conflicts found.`;
      }}

      document.getElementById("targets-body").innerHTML = filtered.map(t => {{
        const leanRel = t.lean_path || t.doc_path;
        const modLink = (t.status === "VERIFIED" && leanRel)
          ? `<a href="${{repoUrl}}/blob/main/${{esc(leanRel)}}" target="_blank" rel="noopener"><code>${{esc(t.module)}}</code></a>`
          : `<code>${{esc(t.module)}}</code>`;
        const thms = (t.stats.theorems || []).map(x => {{
          if (t.status === "VERIFIED" && leanRel) {{
            return `<a href="${{repoUrl}}/blob/main/${{esc(leanRel)}}#L${{x.line}}" target="_blank" rel="noopener"><code>${{esc(x.name)}}</code></a>`;
          }}
          return `<code>${{esc(x.name)}}</code>`;
        }}).join(", ");
        const rtlLink = (t.stats.rtl_exists && t.rtl_path && t.status === "VERIFIED")
          ? ` · <a href="${{repoUrl}}/blob/main/${{esc(t.rtl_path)}}" target="_blank" rel="noopener"><code>${{esc(t.rtl_path)}}</code></a>`
          : (t.stats.rtl_exists && t.rtl_path ? ` · <code>${{esc(t.rtl_path)}}</code>` : "");
        const paperLink = t.paper
          ? `<a href="${{repoUrl}}/blob/main/papers/${{esc(t.paper)}}/main.tex" target="_blank" rel="noopener"><code>${{esc(t.paper)}}</code></a>`
          : `<span class="meta">-</span>`;
        return `
          <tr>
            <td><span class="badge b-${{esc(t.status)}}">${{esc(t.status)}}</span></td>
            <td>${{esc(t.vein)}}</td>
            <td><strong>${{esc(t.name)}}</strong><br/>${{modLink}}</td>
            <td>${{paperLink}}</td>
            <td>${{t.stats.theorem_count}} thm / ${{t.stats.sorry_count}} sorry${{rtlLink}}${{thms ? `<div class="thm-list">${{thms}}</div>` : ""}}</td>
            <td><code>${{esc(t.location)}}</code></td>
          </tr>
        `;
      }}).join("");
    }}

    const search = document.getElementById("search");
    search.addEventListener("input", e => renderTable(e.target.value));
    renderTable("");
  </script>
</body>
</html>
"""


def cmd_render(args: argparse.Namespace) -> int:
    snap = collect_snapshot()
    md_path = Path(args.md)
    html_path = Path(args.html)
    md_path.parent.mkdir(parents=True, exist_ok=True)
    html_path.parent.mkdir(parents=True, exist_ok=True)
    md_path.write_text(render_markdown(snap), encoding="utf-8")
    rendered_html = render_html(snap)
    html_path.write_text(rendered_html, encoding="utf-8")
    if html_path.resolve() == DEFAULT_HTML_PATH.resolve():
        LEGACY_HTML_PATH.write_text(rendered_html, encoding="utf-8")
    if args.json_out:
        json_path = Path(args.json_out)
        json_path.parent.mkdir(parents=True, exist_ok=True)
        payload = {**snap, "vein_summary": compute_vein_summary(snap)}
        json_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"Rendered {md_path} and {html_path}")
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description="SilicaMine mining map & deduplication checker")
    sub = p.add_subparsers(dest="cmd", required=True)

    p_status = sub.add_parser("status", help="Show current mining progress across main and worktrees")
    p_status.add_argument("--json", action="store_true", help="Output machine-readable JSON")
    p_status.set_defaults(func=cmd_status)

    p_check = sub.add_parser("check", help="Check whether a target, module, or theorem is already mined")
    p_check.add_argument("query", help="Target ID, module, topic, or theorem name")
    p_check.add_argument("--external", action="store_true", help="Also search .lake/packages (Mathlib/Std)")
    p_check.add_argument("--json", action="store_true", help="Output JSON")
    p_check.set_defaults(func=cmd_check)

    p_claim = sub.add_parser("claim", help="Claim an unexplored target before starting a worker")
    p_claim.add_argument("target_id")
    p_claim.add_argument("--worker", required=True)
    p_claim.add_argument("--branch", required=True)
    p_claim.add_argument("--worktree", default="")
    p_claim.add_argument("--force", action="store_true")
    p_claim.set_defaults(func=cmd_claim)

    p_rel = sub.add_parser("release", help="Release an active claim")
    p_rel.add_argument("target_id")
    p_rel.set_defaults(func=cmd_release)

    p_render = sub.add_parser("render", help="Render docs/mine_map.md and docs/index.html")
    p_render.add_argument("--md", default=str(DEFAULT_MD_PATH))
    p_render.add_argument("--html", default=str(DEFAULT_HTML_PATH))
    p_render.add_argument("--json-out", default="", help="Optional path to also write snapshot JSON")
    p_render.set_defaults(func=cmd_render)

    return p


def main() -> int:
    parser = build_parser()
    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
