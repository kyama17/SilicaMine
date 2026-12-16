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


def _map_boundary_to_vein(text: str) -> str:
    low = text.lower()
    if any(k in low for k in ["approx", "deadline", "anytime", "precision"]):
        return "Approx"
    if any(k in low for k in ["arith", "fp8", "mx", "mul", "adder", "booth"]):
        return "Arithmetic"
    if any(k in low for k in ["axi", "fifo", "arbiter", "cdc", "handshake", "protocol", "clock", "reset"]):
        return "Protocol"
    if any(k in low for k in ["core", "tactic", "bv"]):
        return "Core"
    return "Spec"


def collect_task_metadata() -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]], list[dict[str, Any]]]:
    """Return (by_module, by_task_id, recent_audit_events) from research/tasks & proof_log.jsonl."""
    by_module: dict[str, dict[str, Any]] = {}
    by_task: dict[str, dict[str, Any]] = {}
    audit_by_task: dict[str, dict[str, Any]] = {}
    recent_events: list[dict[str, Any]] = []

    proof_log = ROOT_DIR / "research" / "logs" / "proof_log.jsonl"
    latest_g4: dict[str, dict[str, Any]] = {}
    latest_g5: dict[str, dict[str, Any]] = {}
    if proof_log.exists():
        try:
            for line in proof_log.read_text(encoding="utf-8", errors="replace").splitlines():
                if not line.strip():
                    continue
                rec = json.loads(line)
                tid = rec.get("task_id")
                if not tid:
                    continue
                phase = rec.get("phase")
                if phase == "G4_adversarial_audit":
                    audit = {
                        "pass": bool(rec.get("pass")),
                        "mutants_killed": rec.get("mutants_killed", 0),
                        "mutants_total": rec.get("mutants_total", 0),
                        "crosscheck_checks": (rec.get("crosscheck") or {}).get("checks", 0),
                        "timestamp": rec.get("timestamp", ""),
                    }
                    prev = audit_by_task.get(tid)
                    if not prev or str(audit.get("timestamp", "")) >= str(prev.get("timestamp", "")):
                        audit_by_task[tid] = audit
                    if rec.get("pass"):
                        prev4 = latest_g4.get(tid)
                        if not prev4 or str(rec.get("timestamp", "")) >= str(prev4.get("timestamp", "")):
                            latest_g4[tid] = rec
                elif phase == "G5_integration" and rec.get("pass"):
                    prev5 = latest_g5.get(tid)
                    if not prev5 or str(rec.get("timestamp", "")) >= str(prev5.get("timestamp", "")):
                        latest_g5[tid] = rec
        except Exception:
            pass

    # One concise activity item per task: prefer G5 integration over earlier G4.
    for tid in sorted(set(latest_g4) | set(latest_g5)):
        g5 = latest_g5.get(tid)
        g4 = latest_g4.get(tid)
        if g5:
            thm_list = g5.get("theorems") or []
            thm_count = len(thm_list) or int(g5.get("theorem_count") or 0)
            detail = "G5 integrated"
            if thm_count:
                detail += f" · {thm_count} theorems"
            if g4:
                detail += f" · G4 {g4.get('mutants_killed', 0)}/{g4.get('mutants_total', 0)} mutants killed"
            recent_events.append({
                "kind": "G5_MERGED",
                "task_id": tid,
                "detail": detail,
                "timestamp": g5.get("timestamp", ""),
            })
        elif g4:
            recent_events.append({
                "kind": "G4_PASS",
                "task_id": tid,
                "detail": f"G4 Audit {g4.get('mutants_killed', 0)}/{g4.get('mutants_total', 0)} mutants killed",
                "timestamp": g4.get("timestamp", ""),
            })
    recent_events.sort(key=lambda e: str(e.get("timestamp", "")), reverse=True)

    tasks_dir = ROOT_DIR / "research" / "tasks"
    if tasks_dir.exists():
        for tdir in sorted(tasks_dir.iterdir()):
            if not tdir.is_dir():
                continue
            tid = tdir.name
            has_g0 = (tdir / "G0_novelty.md").exists()
            has_contract = (tdir / "contract.json").exists()
            has_skeleton = (tdir / "sketches" / "Skeleton.lean").exists()
            has_audit = (tdir / "audit").exists()
            novelty = None
            mod = None
            title = tid
            if has_contract:
                try:
                    c = json.loads((tdir / "contract.json").read_text(encoding="utf-8", errors="replace"))
                    novelty = c.get("novelty_status")
                    mod = (c.get("formal") or {}).get("module")
                    title = c.get("title") or tid
                except Exception:
                    pass
            info = {
                "task_id": tid,
                "title": title,
                "novelty_status": novelty,
                "has_g0": has_g0,
                "has_contract": has_contract,
                "has_skeleton": has_skeleton,
                "has_audit": has_audit,
                "audit": audit_by_task.get(tid),
            }
            by_task[tid] = info
            if mod:
                by_module[mod] = info

    return by_module, by_task, recent_events[:8]


def collect_prospects() -> list[dict[str, Any]]:
    """Collect genuinely pending seed prospects and open GitHub issues.

    Seeds whose boundary already has an issue (open or closed) and repeated
    daily copies of the same boundary are suppressed so the map's sonar does
    not show already-mined or duplicate candidates as fresh veins.
    """
    prospects: list[dict[str, Any]] = []
    all_issues: list[dict[str, Any]] = []
    try:
        sys.path.insert(0, str(ROOT_DIR / "scripts"))
        import workflow  # type: ignore

        try:
            all_issues = workflow.fetch_issues("all")
        except (Exception, SystemExit) as exc:
            print(f"warning: GitHub issues unavailable ({exc}); rendering without them",
                  file=sys.stderr)
            all_issues = []
    except Exception:
        all_issues = []
    issue_titles = [str(i.get("title", "")) for i in all_issues]
    open_issues = [i for i in all_issues if i.get("state", "open") == "open"]

    seeds_path = ROOT_DIR / "research" / "seeds.jsonl"
    if seeds_path.exists():
        try:
            best: dict[tuple[str, str], dict[str, Any]] = {}
            for line in seeds_path.read_text(encoding="utf-8", errors="replace").splitlines():
                if not line.strip():
                    continue
                s = json.loads(line)
                if s.get("status", "pending") not in ("pending", "surviving"):
                    continue
                boundary = str(s.get("boundary") or "")
                if boundary and any(boundary in t for t in issue_titles):
                    continue
                key = (str(s.get("boundary_id") or ""), str(s.get("assumption") or ""))
                cur = best.get(key)
                rank = (float(s.get("score", 0.5) or 0.5), str(s.get("generated_at", "")))
                if cur is None or rank > (float(cur.get("score", 0.5) or 0.5),
                                          str(cur.get("generated_at", ""))):
                    best[key] = s
            for s in best.values():
                score = float(s.get("score", 0.5) or 0.5)
                rarity = "LEGENDARY" if score >= 0.9 else ("RARE" if score >= 0.7 else "COMMON")
                vein = _map_boundary_to_vein(
                    f"{s.get('boundary_id', '')} {s.get('boundary', '')} {s.get('first_lemma', '')}"
                )
                prospects.append(
                    {
                        "id": f"seed_{s.get('id', len(prospects))}",
                        "source": "seed",
                        "title": s.get("first_lemma") or s.get("id"),
                        "subtitle": s.get("boundary") or "",
                        "motif": s.get("motif") or "",
                        "assumption": s.get("assumption") or "",
                        "state_separation": s.get("state_separation") or [],
                        "prior_art": s.get("prior_art") or [],
                        "vein": vein,
                        "score": score,
                        "rarity": rarity,
                        "signal": s.get("source_signal") or "seed",
                        "blocked": False,
                        "stage": "stage:0-direction",
                    }
                )
        except Exception:
            pass

    # Optionally fetch open GitHub issues via workflow.py (graceful offline fallback)
    try:
        for iss in open_issues:
            labels = [lb.get("name", "") for lb in iss.get("labels", [])]
            stage = next((lb for lb in labels if lb.startswith("stage:")), "stage:0-direction")
            if stage == "stage:done":
                continue
            blocked = "status:blocked" in labels
            is_high = "priority:high" in labels or "priority:p0" in labels
            title = iss.get("title", f"Issue #{iss.get('number')}")
            vein = _map_boundary_to_vein(title + " " + " ".join(labels))
            prospects.append(
                {
                    "id": f"issue_{iss.get('number')}",
                    "source": "github_issue",
                    "issue_number": iss.get("number"),
                    "url": iss.get("html_url"),
                    "title": title,
                    "subtitle": f"Issue #{iss.get('number')} ({stage})",
                    "motif": ", ".join(labels),
                    "assumption": "",
                    "state_separation": [],
                    "prior_art": [],
                    "vein": vein,
                    "score": 0.95 if is_high else 0.75,
                    "rarity": "LEGENDARY" if is_high else "RARE",
                    "signal": stage,
                    "blocked": blocked,
                    "stage": stage,
                }
            )
    except Exception:
        pass

    return prospects


def collect_leylines(targets_out: list[dict[str, Any]]) -> list[dict[str, str]]:
    """Parse `import SilicaMine.*` statements across targets to build dependency leylines."""
    known_mods = {t["module"] for t in targets_out if t.get("module")}
    edges: list[dict[str, str]] = []
    seen: set[tuple[str, str]] = set()
    for t in targets_out:
        lean_rel = t.get("lean_path")
        src_mod = t.get("module")
        if not lean_rel or not src_mod:
            continue
        p = ROOT_DIR / lean_rel
        if not p.exists():
            continue
        try:
            for line in p.read_text(encoding="utf-8", errors="replace").splitlines()[:60]:
                m = re.match(r"^\s*import\s+(SilicaMine\.[A-Za-z0-9_.]+)", line)
                if m:
                    imp = m.group(1)
                    if imp in known_mods and imp != src_mod and (src_mod, imp) not in seen:
                        seen.add((src_mod, imp))
                        edges.append({"from": imp, "to": src_mod})
        except Exception:
            pass
    return edges


def collect_recent_files() -> set[str]:
    """Return set of Lean relative paths modified in the last 7 days via git log."""
    recent: set[str] = set()
    try:
        res = subprocess.run(
            ["git", "log", "-n", "40", "--since=7 days ago", "--name-only", "--pretty=format:"],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            timeout=5,
        )
        if res.returncode == 0:
            for line in res.stdout.splitlines():
                line = line.strip()
                if line.startswith("SilicaMine/") and line.endswith(".lean"):
                    recent.add(line)
    except Exception:
        pass
    return recent


def collect_collapsed_tasks(targets_out: list[dict[str, Any]]) -> list[dict[str, Any]]:
    """Collect killed, duplicate, or aborted tasks/seeds that never reached main."""
    known_mods = {t.get("module") for t in targets_out if t.get("module")}
    collapsed: list[dict[str, Any]] = []

    tasks_dir = ROOT_DIR / "research" / "tasks"
    if tasks_dir.exists():
        for tdir in sorted(tasks_dir.iterdir()):
            if not tdir.is_dir():
                continue
            tid = tdir.name
            cpath = tdir / "contract.json"
            g0path = tdir / "G0_novelty.md"
            mod = None
            title = tid
            novelty = None
            reason = ""
            is_dead = False

            if cpath.exists():
                try:
                    c = json.loads(cpath.read_text(encoding="utf-8", errors="replace"))
                    mod = (c.get("formal") or {}).get("module")
                    title = c.get("title") or tid
                    novelty = c.get("novelty_status")
                    reason = c.get("classification_note") or ""
                    if mod and mod in known_mods:
                        continue
                    if mod and (ROOT_DIR / (mod.replace(".", "/") + ".lean")).exists():
                        continue
                    if str(novelty or "").upper() in ("KILL", "DUPLICATE", "ABORT", "REJECTED"):
                        is_dead = True
                except Exception:
                    pass
            elif g0path.exists():
                try:
                    txt = g0path.read_text(encoding="utf-8", errors="replace")
                    up = txt[:1500].upper()
                    if any(w in up for w in ("DUPLICATE", "ABORT", "KILL", "REJECT")):
                        is_dead = True
                        novelty = "DUPLICATE" if "DUPLICATE" in up else "ABORTED"
                        for line in txt.splitlines():
                            s = line.strip()
                            if s and not s.startswith("#"):
                                reason = s[:180]
                                break
                except Exception:
                    pass

            if is_dead:
                vein = _map_boundary_to_vein(f"{tid} {title} {mod or ''}")
                collapsed.append(
                    {
                        "id": f"collapsed_{tid}",
                        "task_id": tid,
                        "title": title,
                        "module": mod,
                        "vein": vein,
                        "status": str(novelty or "COLLAPSED").upper(),
                        "reason": reason or "Aborted or killed during G0/G1 gate.",
                        "path": f"research/tasks/{tid}",
                    }
                )

    seeds_path = ROOT_DIR / "research" / "seeds.jsonl"
    if seeds_path.exists():
        try:
            for line in seeds_path.read_text(encoding="utf-8", errors="replace").splitlines():
                if not line.strip():
                    continue
                s = json.loads(line)
                if s.get("status") in ("rejected", "killed"):
                    title = s.get("first_lemma") or s.get("id")
                    vein = _map_boundary_to_vein(f"{s.get('boundary_id', '')} {title}")
                    collapsed.append(
                        {
                            "id": f"collapsed_seed_{s.get('id')}",
                            "task_id": s.get("id"),
                            "title": title,
                            "module": None,
                            "vein": vein,
                            "status": str(s.get("status")).upper(),
                            "reason": s.get("boundary") or "Seed rejected/killed.",
                            "path": "research/seeds.jsonl",
                        }
                    )
        except Exception:
            pass

    return collapsed


def collect_snapshot(include_worktrees: bool = True) -> dict[str, Any]:
    reg = load_registry()
    worktrees = list_worktrees()
    if not include_worktrees:
        worktrees = [w for w in worktrees if w.get("is_main")]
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
                and (main_info["theorem_count"] > 0 or main_info["def_count"] > 0
                     or tgt.get("facade"))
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

    # Enrich targets with task metadata (G0-G5, novelty, G4 audit) and recent git activity
    by_mod, by_task, recent_events = collect_task_metadata()
    recent_files = collect_recent_files()

    for t in targets_out:
        meta = by_mod.get(t.get("module") or "") or by_task.get(t["id"].replace("_", "-"))
        t["is_recent"] = bool(t.get("lean_path") and t["lean_path"] in recent_files)
        if meta:
            t["novelty_status"] = meta.get("novelty_status")
            t["audit"] = meta.get("audit")
        else:
            t["novelty_status"] = None
            t["audit"] = None

        st = t["status"]
        if st == "VERIFIED":
            t["gate_phase"] = "G5"
        elif st == "UNMERGED_DONE" or (t["audit"] and t["audit"].get("pass")):
            t["gate_phase"] = "G4"
        elif st in ("MINING", "CLAIMED"):
            if t["stats"]["lines"] > 0:
                t["gate_phase"] = "G3"
            elif meta and meta.get("has_skeleton"):
                t["gate_phase"] = "G2"
            elif meta and meta.get("has_contract"):
                t["gate_phase"] = "G1"
            else:
                t["gate_phase"] = "G0"
        else:
            t["gate_phase"] = "G0"

    prospects = collect_prospects()
    leylines = collect_leylines(targets_out)
    collapsed = collect_collapsed_tasks(targets_out)

    return {
        "generated_at": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
        "veins": reg.get("veins", []),
        "papers": reg.get("papers", []),
        "targets": targets_out,
        "worktrees": wt_details,
        "active_miners": active_miners,
        "prospects": prospects,
        "leylines": leylines,
        "recent_events": recent_events,
        "collapsed": collapsed,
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

    template = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>SilicaMine — Underworld of Formal Hardware Verification</title>
  <style>
    :root {
      --bg: #07050a;
      --bg-panel: #110d18;
      --bg-card: #161120;
      --border: #3a2c4a;
      --gold: #d4a853;
      --gold-bright: #f6d887;
      --gold-dim: #735723;
      --text: #f1e9d8;
      --muted: #9e91ad;
      --green: #34d399;
      --blue: #60a5fa;
      --amber: #fbbf24;
      --red: #fb7185;
      --purple: #c084fc;
      --gray: #64748b;
    }
    * { box-sizing: border-box; }
    html { -webkit-text-size-adjust: 100%; }
    body {
      margin: 0;
      padding: 0;
      font-family: "Inter", ui-sans-serif, system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
      background: radial-gradient(circle at 50% 0%, #1c1228 0%, #07050a 65%);
      color: var(--text);
      line-height: 1.5;
      min-height: 100vh;
    }
    a { color: var(--gold-bright); text-decoration: none; }
    a:hover { text-decoration: underline; color: #fff4d2; }

    .hades-font {
      font-family: "Cinzel", "Palatino Linotype", "Book Antiqua", Georgia, serif;
      letter-spacing: 0.04em;
    }

    .container { width: 100%; max-width: 1400px; margin: 0 auto; padding: 18px 22px 48px; }

    /* Header */
    header {
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 12px;
      border-bottom: 1px solid var(--gold-dim);
      padding-bottom: 14px; margin-bottom: 18px;
      position: relative;
    }
    header::after {
      content: ""; position: absolute; left: 0; right: 0; bottom: -3px; height: 1px;
      background: linear-gradient(90deg, transparent, var(--gold), transparent);
      opacity: 0.45;
    }
    .brand { display: flex; align-items: center; gap: 14px; min-width: 0; }
    .brand > div { min-width: 0; }
    .brand-sigil {
      width: 42px; height: 42px; border-radius: 8px;
      background: linear-gradient(135deg, #2a183b, #140c1e);
      border: 1px solid var(--gold);
      display: grid; place-items: center;
      box-shadow: 0 0 18px rgba(212, 168, 83, 0.25);
      font-size: 1.35rem;
    }
    h1 {
      margin: 0; font-size: 1.55rem; color: var(--gold-bright);
      text-shadow: 0 2px 12px rgba(212, 168, 83, 0.35);
      overflow-wrap: anywhere;
    }
    .meta { color: var(--muted); font-size: 0.85rem; overflow-wrap: anywhere; }
    .nav-links { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }

    .pill {
      display: inline-flex; align-items: center; gap: 6px;
      padding: 5px 12px; border-radius: 6px;
      border: 1px solid var(--border); background: #140f1d; color: var(--text);
      font-size: 0.8rem; cursor: pointer; transition: all 0.15s ease;
    }
    .pill:hover { border-color: var(--gold); color: var(--gold-bright); text-decoration: none; }
    .pill.active {
      border-color: var(--gold);
      background: linear-gradient(180deg, rgba(212,168,83,0.22), rgba(212,168,83,0.08));
      color: var(--gold-bright);
      box-shadow: 0 0 10px rgba(212, 168, 83, 0.2);
    }

    /* Boon Summary Cards */
    .grid {
      display: grid; grid-template-columns: repeat(auto-fit, minmax(190px, 1fr));
      gap: 12px; margin-bottom: 18px;
    }
    .card {
      background: linear-gradient(180deg, #191324 0%, #100c18 100%);
      border: 1px solid var(--border);
      border-top: 2px solid var(--gold-dim);
      border-radius: 8px; padding: 12px 16px;
      position: relative; overflow: hidden;
    }
    .card::before {
      content: "◆"; position: absolute; top: 6px; right: 10px;
      font-size: 0.65rem; color: var(--gold-dim);
    }
    .card .label { color: var(--muted); font-size: 0.78rem; text-transform: uppercase; letter-spacing: 0.06em; }
    .card .value { font-size: 1.65rem; font-weight: 700; margin-top: 2px; }
    .card .sub { font-size: 0.75rem; color: var(--muted); margin-top: 2px; }

    /* Isometric Mine Viewport */
    .mine-stage {
      position: relative;
      background: radial-gradient(ellipse at center, #140e1f 0%, #060409 100%);
      border: 2px solid var(--gold-dim);
      border-radius: 12px;
      box-shadow: 0 18px 50px rgba(0, 0, 0, 0.75), inset 0 0 60px rgba(0, 0, 0, 0.85);
      overflow: hidden;
      margin-bottom: 22px;
      height: 680px;
    }
    .mine-stage.fullscreen {
      position: fixed; inset: 12px; z-index: 999; height: auto; margin: 0;
    }
    #mine-canvas {
      display: block; width: 100%; height: 100%; cursor: grab;
      touch-action: none;
    }
    #mine-canvas:active { cursor: grabbing; }

    /* HUD Overlays inside Canvas */
    .hud-top-left {
      position: absolute; top: 12px; left: 12px; right: 12px;
      display: flex; flex-wrap: wrap; justify-content: space-between; align-items: flex-start;
      gap: 8px; pointer-events: none;
    }
    .hud-group {
      display: flex; flex-wrap: wrap; gap: 6px; pointer-events: auto;
      background: rgba(11, 8, 16, 0.84);
      backdrop-filter: blur(6px);
      border: 1px solid var(--gold-dim);
      border-radius: 8px; padding: 6px 8px;
    }
    .hud-btn {
      background: #1a1426; color: var(--text); border: 1px solid var(--border);
      border-radius: 5px; padding: 4px 10px; font-size: 0.78rem; cursor: pointer;
      display: inline-flex; align-items: center; gap: 5px; transition: all 0.15s;
    }
    .hud-btn:hover { border-color: var(--gold); color: var(--gold-bright); }
    .hud-btn.active { border-color: var(--gold); background: rgba(212,168,83,0.22); color: var(--gold-bright); }
    .hud-btn .dot { width: 8px; height: 8px; border-radius: 50%; display: inline-block; }

    .hud-ticker {
      position: absolute; bottom: 56px; left: 12px; max-width: 340px;
      background: rgba(11, 8, 16, 0.86);
      backdrop-filter: blur(6px);
      border: 1px solid var(--gold-dim);
      border-radius: 8px; padding: 8px 12px;
      font-size: 0.74rem; color: var(--text);
      pointer-events: auto;
    }
    .hud-ticker-title { color: var(--gold-bright); font-weight: 700; margin-bottom: 4px; letter-spacing: 0.04em; text-transform: uppercase; font-size: 0.7rem; }
    .ticker-row { padding: 2px 0; color: var(--muted); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; cursor: pointer; }
    .ticker-row:hover { color: var(--gold-bright); }

    .hud-legend {
      position: absolute; bottom: 12px; left: 12px;
      background: rgba(11, 8, 16, 0.88);
      backdrop-filter: blur(6px);
      border: 1px solid var(--gold-dim);
      border-radius: 8px; padding: 10px 14px;
      font-size: 0.78rem; color: var(--text);
      display: flex; flex-wrap: wrap; gap: 14px; align-items: center;
      pointer-events: auto;
    }
    .legend-item { display: inline-flex; align-items: center; gap: 6px; }
    .legend-icon { font-size: 1rem; }

    /* Floating Tooltip */
    .mine-tooltip {
      position: absolute; pointer-events: none; z-index: 20;
      background: rgba(12, 9, 18, 0.96);
      border: 1px solid var(--gold);
      border-radius: 8px; padding: 10px 13px;
      box-shadow: 0 8px 28px rgba(0,0,0,0.8);
      max-width: 310px; font-size: 0.82rem;
      display: none;
    }
    .mine-tooltip .tt-title { font-weight: 700; color: var(--gold-bright); margin-bottom: 3px; }
    .mine-tooltip .tt-sub { color: var(--muted); font-size: 0.76rem; }

    /* Inspector Drawer (Boon Codex) */
    .inspector {
      position: absolute; top: 62px; right: 12px; bottom: 12px; width: 360px; max-width: calc(100% - 24px);
      background: rgba(14, 10, 22, 0.95);
      backdrop-filter: blur(10px);
      border: 1px solid var(--gold);
      border-radius: 10px;
      box-shadow: -8px 0 32px rgba(0, 0, 0, 0.75);
      display: none; flex-direction: column; z-index: 15;
      overflow: hidden;
    }
    .inspector.open { display: flex; }
    .inspector-head {
      padding: 12px 14px;
      border-bottom: 1px solid var(--gold-dim);
      background: linear-gradient(90deg, rgba(212,168,83,0.14), transparent);
      display: flex; justify-content: space-between; align-items: flex-start; gap: 8px;
    }
    .inspector-head h3 { margin: 0; font-size: 1rem; color: var(--gold-bright); }
    .inspector-close {
      background: transparent; border: 1px solid var(--border); color: var(--muted);
      border-radius: 5px; width: 26px; height: 26px; cursor: pointer; font-size: 1rem;
    }
    .inspector-close:hover { color: var(--gold-bright); border-color: var(--gold); }
    .inspector-body { padding: 12px 14px; overflow-y: auto; flex: 1; font-size: 0.84rem; }
    .inspector-body .kv { margin-bottom: 8px; }
    .inspector-body .k { color: var(--muted); font-size: 0.75rem; text-transform: uppercase; letter-spacing: 0.05em; }
    .thm-pill {
      display: inline-block; margin: 2px 4px 2px 0; padding: 2px 7px;
      background: #1d162c; border: 1px solid var(--border); border-radius: 4px;
      font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.75rem;
    }

    /* Sections below */
    .section {
      background: linear-gradient(180deg, #130f1c 0%, #0d0a14 100%);
      border: 1px solid var(--border);
      border-radius: 10px; padding: 18px; margin-bottom: 20px;
    }
    .section h2 {
      margin: 0 0 14px 0; font-size: 1.15rem; color: var(--gold-bright);
      border-bottom: 1px solid #261d35; padding-bottom: 8px;
    }
    .bar-wrap { background: #1e172b; border-radius: 999px; height: 9px; overflow: hidden; margin-top: 6px; border: 1px solid #2f2442; }
    .bar-fill { height: 100%; background: linear-gradient(90deg, var(--gold-dim), var(--gold-bright)); }
    .vein-row { display: grid; grid-template-columns: 160px 1fr 180px; gap: 12px; align-items: center; padding: 8px 0; border-bottom: 1px solid #201830; }
    .vein-row:last-child { border-bottom: none; }

    .recent-panel { margin-bottom: 18px; }
    .recent-list {
      display: grid; grid-template-columns: repeat(auto-fit, minmax(220px, 1fr)); gap: 8px;
    }
    .recent-item {
      display: flex; flex-direction: column; gap: 2px;
      padding: 8px 10px; background: #120e1a; border: 1px solid var(--border);
      border-left: 3px solid var(--gold); border-radius: 6px; font-size: 0.78rem;
    }
    .recent-item strong { color: var(--gold-bright); overflow-wrap: anywhere; }
    .recent-item .when { color: var(--muted); font-size: 0.68rem; }

    .table-wrap {
      width: 100%; overflow-x: auto; -webkit-overflow-scrolling: touch;
    }
    .table-wrap table { width: 100%; }

    .filter-bar { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 10px; }
    input[type="search"] {
      width: 100%; padding: 10px 12px; border-radius: 8px; border: 1px solid var(--border);
      background: #0a0710; color: var(--text); font-size: 0.95rem; margin-bottom: 10px;
    }
    input[type="search"]:focus { outline: none; border-color: var(--gold); }

    table { width: 100%; border-collapse: collapse; font-size: 0.88rem; }
    th, td { text-align: left; padding: 9px 10px; border-bottom: 1px solid #201830; vertical-align: top; }
    th { color: var(--gold); font-weight: 600; font-size: 0.8rem; text-transform: uppercase; letter-spacing: 0.04em; }

    .badge {
      display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 0.72rem; font-weight: 700;
    }
    .b-VERIFIED { background: rgba(52,211,153,0.16); color: #6ee7b7; border: 1px solid rgba(52,211,153,0.4); }
    .b-UNMERGED_DONE { background: rgba(96,165,250,0.16); color: #93c5fd; border: 1px solid rgba(96,165,250,0.4); }
    .b-MINING, .b-CLAIMED { background: rgba(251,191,36,0.18); color: #fde68a; border: 1px solid rgba(251,191,36,0.45); }
    .b-UNEXPLORED { background: rgba(100,116,139,0.18); color: #cbd5e1; border: 1px solid rgba(100,116,139,0.4); }

    code { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.84em; color: #ddd6fe; }
    .thm-list { margin-top: 4px; color: var(--muted); font-size: 0.78rem; line-height: 1.7; }
    .verdict-box {
      padding: 10px 14px; border-radius: 8px; margin-bottom: 12px; font-size: 0.9rem;
      background: #140f1e; border: 1px solid var(--gold-dim);
    }

    @media (max-width: 820px) {
      .container { padding: 12px 12px 32px; }
      header { gap: 8px; padding-bottom: 10px; margin-bottom: 14px; }
      .brand { width: 100%; gap: 10px; }
      .brand-sigil { width: 36px; height: 36px; font-size: 1.1rem; flex: 0 0 auto; }
      h1 { font-size: 1.28rem; line-height: 1.15; }
      .meta { font-size: 0.76rem; line-height: 1.35; }
      .nav-links { width: 100%; gap: 6px; }
      .nav-links .pill { padding: 5px 9px; font-size: 0.74rem; }
      .grid { grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 8px; margin-bottom: 14px; }
      .card { padding: 10px 12px; }
      .card .value { font-size: 1.35rem; }
      .card .label { font-size: 0.68rem; letter-spacing: 0.04em; }
      .card .sub { font-size: 0.7rem; }
      .mine-stage { height: min(64vh, 540px); min-height: 420px; border-radius: 8px; margin-bottom: 16px; }
      .hud-top-left { top: 8px; left: 8px; right: 8px; gap: 6px; flex-direction: column; align-items: stretch; }
      .hud-group {
        max-width: 100%; flex-wrap: nowrap; overflow-x: auto; overflow-y: hidden;
        padding: 4px 5px; gap: 4px; -webkit-overflow-scrolling: touch; scrollbar-width: none;
      }
      .hud-group::-webkit-scrollbar { display: none; }
      .hud-btn { padding: 5px 8px; font-size: 0.72rem; white-space: nowrap; flex: 0 0 auto; }
      .hud-ticker {
        left: 8px; right: 8px; bottom: 58px; max-width: none;
        padding: 6px 9px; font-size: 0.7rem; max-height: 84px; overflow: hidden;
      }
      .hud-legend {
        left: 8px; right: 8px; bottom: 8px; padding: 6px 8px; gap: 8px;
        flex-wrap: nowrap; overflow-x: auto; font-size: 0.7rem;
        -webkit-overflow-scrolling: touch; scrollbar-width: none;
      }
      .hud-legend::-webkit-scrollbar { display: none; }
      .legend-item { white-space: nowrap; flex: 0 0 auto; }
      .legend-icon { font-size: 0.85rem; }
      .mine-tooltip { max-width: calc(100% - 24px); font-size: 0.78rem; }
      .mine-stage.fullscreen { inset: 0; border-radius: 0; }
      .inspector { top: 8px; right: 8px; bottom: 8px; left: 8px; width: auto; max-width: none; }
      .section { padding: 12px; border-radius: 8px; margin-bottom: 14px; }
      .section h2 { font-size: 1rem; margin-bottom: 10px; }
      .vein-row { grid-template-columns: 1fr; gap: 6px; padding: 10px 0; }
      .vein-row > div:last-child { text-align: left !important; }
      .table-wrap { margin: 0 -4px; padding: 0 4px 4px; }
      .table-wrap table { min-width: 620px; }
      table { font-size: 0.80rem; }
      th, td { padding: 7px 8px; }
      input[type="search"] { font-size: 16px; padding: 9px 11px; }
      .filter-bar { gap: 6px; }
      .filter-bar .pill { padding: 4px 9px; font-size: 0.74rem; }
    }
    @media (max-width: 420px) {
      .grid { grid-template-columns: 1fr; }
      .mine-stage { height: 60vh; min-height: 380px; }
    }
  </style>
</head>
<body>
  <div class="container">
    <header>
      <div class="brand">
        <div class="brand-sigil">⛏️</div>
        <div>
          <h1 class="hades-font">SILICAMINE</h1>
          <div class="meta">Underworld of Formal Hardware Verification · Snapshot: __GENERATED__</div>
        </div>
      </div>
      <div class="nav-links">
        <a class="pill" href="__REPO_URL__" target="_blank" rel="noopener">GitHub Repo</a>
        <a class="pill" href="__REPO_URL__/releases/tag/papers-latest" target="_blank" rel="noopener">Paper PDFs</a>
        <a class="pill" href="__REPO_URL__/blob/main/docs/mine_map.md" target="_blank" rel="noopener">Mermaid Map</a>
        <a class="pill" href="__REPO_URL__/actions" target="_blank" rel="noopener">CI / Pages</a>
      </div>
    </header>

    <div class="grid" id="summary-cards"></div>
    <div class="recent-panel" id="recent-panel"></div>

    <!-- Interactive Hades-style Isometric Mine -->
    <div class="mine-stage" id="mine-stage">
      <canvas id="mine-canvas"></canvas>

      <div class="hud-top-left">
        <div class="hud-group" id="region-jumps"></div>
        <div class="hud-group">
          <button class="hud-btn" id="btn-leylines" title="Toggle Import Dependency Leylines">⚡ Leylines</button>
          <button class="hud-btn" id="btn-zoom-in" title="Zoom In">＋</button>
          <button class="hud-btn" id="btn-zoom-out" title="Zoom Out">－</button>
          <button class="hud-btn" id="btn-fit" title="Fit Entire Mine">⌖ Fit All</button>
          <button class="hud-btn" id="btn-fullscreen" title="Toggle Fullscreen">⛶ Expand</button>
        </div>
      </div>

      <div class="hud-ticker" id="hud-ticker" style="display:none"></div>

      <div class="hud-legend">
        <span class="legend-item"><span class="legend-icon">🕳️</span> <strong>Tunnels (坑道)</strong>: Verified</span>
        <span class="legend-item"><span class="legend-icon">🤖</span> <strong>Robot (掘削中)</strong>: Excavating</span>
        <span class="legend-item"><span class="legend-icon">💎</span> <strong>Ores (鉱石)</strong>: Theorems</span>
        <span class="legend-item"><span class="legend-icon">🧰</span> <strong>Chests (宝箱)</strong>: Papers</span>
        <span class="legend-item"><span class="legend-icon">📡</span> <strong>Sonar (埋蔵鉱脈)</strong>: Prospects</span>
        <span class="legend-item"><span class="legend-icon">💀</span> <strong>Collapsed (落盤)</strong>: Killed / Aborted</span>
      </div>

      <div class="mine-tooltip" id="mine-tooltip"></div>

      <div class="inspector" id="inspector">
        <div class="inspector-head">
          <div>
            <div class="meta" id="insp-kind">CHAMBER</div>
            <h3 class="hades-font" id="insp-title">-</h3>
          </div>
          <button class="inspector-close" id="insp-close">✕</button>
        </div>
        <div class="inspector-body" id="insp-body"></div>
      </div>
    </div>

    <div class="section">
      <h2 class="hades-font">Treasury Vault — Papers &amp; Relics (宝箱)</h2>
      <div id="papers"></div>
    </div>

    <div class="section">
      <h2 class="hades-font">Vein Excavation Progress (坑道別進捗)</h2>
      <div id="veins"></div>
    </div>

    <div class="section">
      <h2 class="hades-font">Active Excavation Robots &amp; Worktrees (稼働中の掘削ロボット)</h2>
      <div id="miners"></div>
    </div>

    <div class="section">
      <h2 class="hades-font">Already-Mined Checker &amp; Chamber Codex</h2>
      <div class="filter-bar" id="vein-filters"></div>
      <input type="search" id="search" placeholder="Search targets, modules, papers, or theorems (e.g. ripple carry, Axi4Lite, rca_toNat, FP8, Booth...)" />
      <div class="verdict-box" id="check-verdict">Enter a keyword to instantly check whether a target or theorem is ALREADY_MINED, IN_PROGRESS, or CLEAR_TO_MINE.</div>
      <div class="table-wrap">
        <table>
          <thead>
            <tr><th>Status</th><th>Vein</th><th>Target / Module</th><th>Paper</th><th>Ores (Theorems) &amp; RTL</th><th>Location</th></tr>
          </thead>
          <tbody id="targets-body"></tbody>
        </table>
      </div>
    </div>
  </div>

  <script>
    const DATA = __JSON_BLOB__;
    const targets = DATA.targets;
    const repoUrl = DATA.repo_url || "__REPO_URL__";
    let activeVein = "ALL";

    function esc(s) {
      return String(s ?? "").replace(/[&<>"']/g, c => ({
        "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
      }[c]));
    }

    // -------------------------------------------------------------------------
    // Summary Cards & Tables
    // -------------------------------------------------------------------------
    const verified = targets.filter(t => t.status === "VERIFIED").length;
    const active = targets.filter(t => ["MINING", "UNMERGED_DONE", "CLAIMED"].includes(t.status)).length;
    const unexplored = targets.filter(t => t.status === "UNEXPLORED").length;
    const thmTotal = targets.reduce((a, t) => a + t.stats.theorem_count, 0);
    const paperList = DATA.paper_summary.filter(p => p.id !== "(unassigned)");

    const prospectsData = DATA.prospects || [];
    const collapsedData = DATA.collapsed || [];
    document.getElementById("summary-cards").innerHTML = `
      <div class="card">
        <div class="label">Tunnels Carved (坑道)</div>
        <div class="value" style="color:var(--green)">${verified} <span style="font-size:1rem;color:var(--muted)">/ ${targets.length}</span></div>
        <div class="sub">Verified chambers on main</div>
      </div>
      <div class="card">
        <div class="label">Robots Drilling (掘削中)</div>
        <div class="value" style="color:var(--amber)">${active}</div>
        <div class="sub">Active / unmerged frontiers</div>
      </div>
      <div class="card">
        <div class="label">Ores Extracted (鉱石)</div>
        <div class="value" style="color:var(--blue)">${thmTotal}</div>
        <div class="sub">Formally proved theorems</div>
      </div>
      <div class="card">
        <div class="label">Treasure Chests (宝箱)</div>
        <div class="value" style="color:var(--gold-bright)">${paperList.length}</div>
        <div class="sub">Research papers in vault</div>
      </div>
      <div class="card">
        <div class="label">Sonar Prospects (埋蔵鉱脈)</div>
        <div class="value" style="color:var(--purple)">${prospectsData.length + unexplored}</div>
        <div class="sub">Seeds &amp; issues · 💀 ${collapsedData.length} collapsed</div>
      </div>
    `;

    const recentEvents = DATA.recent_events || [];
    const recentPanel = document.getElementById("recent-panel");
    if (recentEvents.length) {
      recentPanel.innerHTML = `<div class="section" style="padding:12px 14px;margin-bottom:0">
        <h2 class="hades-font" style="font-size:0.95rem;margin:0 0 8px 0;border-bottom:none;padding-bottom:0">Recent Progress (最新の進捗)</h2>
        <div class="recent-list">` + recentEvents.slice(0, 6).map(ev => {
          const ts = ev.timestamp ? String(ev.timestamp).slice(0, 16).replace("T", " ") : "";
          return `<div class="recent-item"><strong>⚡ ${esc(ev.task_id)}</strong><span>${esc(ev.detail)}</span><span class="when">${esc(ts)}</span></div>`;
        }).join("") + `</div></div>`;
    }

    document.getElementById("papers").innerHTML =
      `<div class="table-wrap"><table><thead><tr><th>Treasure Chest (Paper)</th><th>Venue</th><th>Targets</th><th>Ores &amp; Modules</th><th>Source</th></tr></thead><tbody>` +
      DATA.paper_summary.map(p => {
        const isDone = p.verified === p.targets && p.targets > 0;
        const targetsCell = p.companion
          ? `<span class="meta">companion short</span>`
          : p.meta
            ? `<span class="meta">meta-paper</span>`
            : `<span class="badge b-${isDone ? "VERIFIED" : "MINING"}">${p.verified} / ${p.targets}</span>`;
        const src = p.path
          ? `<a href="${repoUrl}/blob/main/${esc(p.path)}/main.tex" target="_blank" rel="noopener"><code>${esc(p.path)}/main.tex</code></a>`
          : "-";
        const coverage = p.companion
          ? `<span class="meta">reuses ${esc(p.companion)}</span>`
          : p.meta
            ? `<span class="meta">no modules (meta-paper)</span>`
            : `💎 ${p.theorems} ores · ${p.modules} modules`;
        const icon = p.id === "(unassigned)" ? "🪨" : (isDone ? "👑" : "🧰");
        return `<tr>
          <td>${icon} <strong>${esc(p.id)}</strong><br/><span class="meta">${esc(p.title)}</span></td>
          <td>${esc(p.venue)}</td>
          <td>${targetsCell}</td>
          <td>${coverage}</td>
          <td>${src}</td>
        </tr>`;
      }).join("") + `</tbody></table></div>`;

    document.getElementById("veins").innerHTML = DATA.vein_summary.map(v => {
      const pct = v.total ? Math.round((v.verified / v.total) * 100) : 0;
      return `
        <div class="vein-row">
          <div><strong>${esc(v.id)}</strong><div class="meta">${esc(v.theme)}</div></div>
          <div>
            <div class="meta">${v.verified} / ${v.total} tunnels (${pct}%) · ${v.mining + v.unmerged_done} active</div>
            <div class="bar-wrap"><div class="bar-fill" style="width:${pct}%"></div></div>
          </div>
          <div class="meta" style="text-align:right">💎 ${v.theorems} ores · ${v.sorries} sorry</div>
        </div>
      `;
    }).join("");

    const featWts = DATA.worktrees.filter(w => !w.is_main);
    document.getElementById("miners").innerHTML = featWts.length === 0
      ? '<div class="meta">No active local worktrees (GitHub Pages builds reflect the committed <code>main</code> snapshot; any <code>MINING</code> targets still show animated robots in the map above).</div>'
      : `<div class="table-wrap"><table><thead><tr><th>Branch</th><th>Robot / Worker</th><th>Status</th><th>Lean Files</th></tr></thead><tbody>` +
        featWts.map(w => {
          const mstr = w.miners.map(m => `🤖 <code>${esc(m.name)}</code> (${esc(m.agent)})`).join(", ") || "🤖 Miner";
          const st = w.miners.map(m => esc(m.status)).join(", ") || "active";
          const files = Object.entries(w.lean_files).map(([k, v]) =>
            `<code>${esc(k)}</code> (${v.theorem_count} thm / ${v.sorry_count} sorry / ${v.lines}L)`
          ).join("<br/>") || `${w.changed_files.length}} changed`;
          return `<tr><td><code>${esc(w.branch)}</code></td><td>${mstr}</td><td>${st}</td><td>${files}</td></tr>`;
        }).join("") + `</tbody></table></div>`;

    const veinIds = ["ALL", ...DATA.vein_summary.map(v => v.id)];
    function updateFilterPills() {
      document.getElementById("vein-filters").innerHTML = veinIds.map(vid =>
        `<button class="pill ${activeVein === vid ? "active" : ""}" data-vein="${esc(vid)}">${esc(vid)}</button>`
      ).join("");
    }
    document.getElementById("vein-filters").addEventListener("click", e => {
      const btn = e.target.closest("[data-vein]");
      if (!btn) return;
      activeVein = btn.getAttribute("data-vein");
      updateFilterPills();
      renderTable(document.getElementById("search").value);
    });
    updateFilterPills();

    function renderTable(q) {
      const ql = q.trim().toLowerCase();
      const filtered = targets.filter(t => {
        if (activeVein !== "ALL" && t.vein !== activeVein) return false;
        if (!ql) return true;
        const hay = [
          t.id, t.name, t.module, t.lean_path || "", t.location,
          t.paper || "",
          ...(t.keywords || []),
          ...(t.stats.theorems || []).map(x => x.name)
        ].join(" ").toLowerCase();
        return hay.includes(ql);
      });

      const verdictBox = document.getElementById("check-verdict");
      if (!ql) {
        verdictBox.textContent = "Enter a keyword to instantly check whether a target or theorem is ALREADY_MINED, IN_PROGRESS, or CLEAR_TO_MINE.";
      } else if (filtered.some(t => t.status === "VERIFIED")) {
        verdictBox.innerHTML = `<strong style="color:var(--green)">ALREADY_MINED</strong>: Matching verified ore/tunnel already exists on <code>main</code> for "<code>${esc(ql)}</code>".`;
      } else if (filtered.some(t => ["MINING", "UNMERGED_DONE", "CLAIMED"].includes(t.status))) {
        verdictBox.innerHTML = `<strong style="color:var(--amber)">IN_PROGRESS</strong>: "<code>${esc(ql)}</code>" is currently being excavated by a mining robot.`;
      } else if (filtered.length > 0) {
        verdictBox.innerHTML = `<strong style="color:var(--blue)">UNEXPLORED TARGET</strong>: Registered rock formation exists but has not been excavated yet.`;
      } else {
        verdictBox.innerHTML = `<strong style="color:#6ee7b7">CLEAR_TO_MINE</strong>: No duplicate verified theorems or active worktree conflicts found.`;
      }

      document.getElementById("targets-body").innerHTML = filtered.map(t => {
        const leanRel = t.lean_path || t.doc_path;
        const modLink = (t.status === "VERIFIED" && leanRel)
          ? `<a href="${repoUrl}/blob/main/${esc(leanRel)}" target="_blank" rel="noopener"><code>${esc(t.module)}</code></a>`
          : `<code>${esc(t.module)}</code>`;
        const thms = (t.stats.theorems || []).map(x => {
          if (t.status === "VERIFIED" && leanRel) {
            return `<a href="${repoUrl}/blob/main/${esc(leanRel)}#L${x.line}" target="_blank" rel="noopener"><code>${esc(x.name)}</code></a>`;
          }
          return `<code>${esc(x.name)}</code>`;
        }).join(", ");
        const rtlLink = (t.stats.rtl_exists && t.rtl_path && t.status === "VERIFIED")
          ? ` · <a href="${repoUrl}/blob/main/${esc(t.rtl_path)}" target="_blank" rel="noopener"><code>${esc(t.rtl_path)}</code></a>`
          : (t.stats.rtl_exists && t.rtl_path ? ` · <code>${esc(t.rtl_path)}</code>` : "");
        const paperLink = t.paper
          ? `<a href="${repoUrl}/blob/main/papers/${esc(t.paper)}/main.tex" target="_blank" rel="noopener"><code>${esc(t.paper)}</code></a>`
          : `<span class="meta">-</span>`;
        return `
          <tr>
            <td><span class="badge b-${esc(t.status)}">${esc(t.status)}</span></td>
            <td>${esc(t.vein)}</td>
            <td><strong>${esc(t.name)}</strong><br/>${modLink}</td>
            <td>${paperLink}</td>
            <td>💎 ${t.stats.theorem_count} ores / ${t.stats.sorry_count} sorry${rtlLink}${thms ? `<div class="thm-list">${thms}</div>` : ""}</td>
            <td><code>${esc(t.location)}</code></td>
          </tr>
        `;
      }).join("");
    }

    const searchEl = document.getElementById("search");
    searchEl.addEventListener("input", e => renderTable(e.target.value));
    renderTable("");

    // =========================================================================
    // HADES-STYLE ISOMETRIC UNDERWORLD MINE ENGINE
    // =========================================================================
    const VEIN_THEMES = {
      Core:       { name: "Core (Styx Jade)",       primary: "#10b981", glow: "#6ee7b7", dark: "#064e3b", angle: -2.45 },
      Arithmetic: { name: "Arithmetic (Oceanus)",   primary: "#38bdf8", glow: "#bae6fd", dark: "#0c4a6e", angle: -0.65 },
      Protocol:   { name: "Protocol (Tartarus)",    primary: "#a855f7", glow: "#e9d5ff", dark: "#4c1d95", angle: 0.32 },
      Approx:     { name: "Approx (Asphodel)",      primary: "#f59e0b", glow: "#fde68a", dark: "#78350f", angle: 2.35 },
      Spec:       { name: "Spec (Cinnabar)",        primary: "#f43f5e", glow: "#fecdd3", dark: "#881337", angle: 1.25 },
    };
    const DEFAULT_THEME = { name: "Unknown Vein", primary: "#94a3b8", glow: "#e2e8f0", dark: "#334155", angle: 0 };

    function getVeinTheme(id) {
      return VEIN_THEMES[id] || DEFAULT_THEME;
    }

    // Isometric projection constants (2:1 diamond tiles)
    const TILE_W = 46;
    const TILE_H = 23;
    function gridToIso(gx, gy) {
      return {
        x: (gx - gy) * TILE_W,
        y: (gx + gy) * TILE_H,
      };
    }

    // Build World Graph: Hub, Vault Chests, Vein Chambers, Prospects, Leylines
    const world = {
      chambers: [],   // { id, kind:'chamber', target, gx, gy, ix, iy, theme }
      chests: [],     // { id, kind:'chest', paper, gx, gy, ix, iy, primaryVein }
      prospects: [],  // { id, kind:'prospect', prospect, gx, gy, ix, iy, theme }
      collapsed: [],  // { id, kind:'collapsed', item, gx, gy, ix, iy, theme }
      edges: [],      // { x1, y1, x2, y2, color, active, isBridge }
      leylines: [],   // { x1, y1, x2, y2, color }
      moduleMap: {},  // module -> chamber
      hub: { gx: 0, gy: 0, ...gridToIso(0, 0) },
      vaultCenter: null,
      regionCenters: {},
      bounds: { minX: -400, maxX: 400, minY: -400, maxY: 400 },
    };

    function buildWorld() {
      // 1. Place Paper Treasury Vault North of Hub (-7.5, -7.5)
      const vaultGx = -7.5, vaultGy = -7.5;
      world.vaultCenter = gridToIso(vaultGx, vaultGy);
      world.regionCenters["VAULT"] = world.vaultCenter;
      world.edges.push({
        x1: world.hub.x, y1: world.hub.y,
        x2: world.vaultCenter.x, y2: world.vaultCenter.y,
        color: "#d4a853", active: true, isBridge: true
      });

      // Arrange Paper Chests in a semi-circular gallery around vaultCenter
      const papers = paperList;
      papers.forEach((p, idx) => {
        const frac = papers.length > 1 ? (idx / (papers.length - 1)) - 0.5 : 0;
        const ang = -Math.PI * 0.75 + frac * Math.PI * 1.15;
        const dist = 3.6 + (idx % 2) * 1.1;
        const gx = vaultGx + Math.cos(ang) * dist;
        const gy = vaultGy + Math.sin(ang) * dist;
        const iso = gridToIso(gx, gy);

        // Determine primary vein for ley-line
        const veinCounts = {};
        targets.filter(t => t.paper === p.id).forEach(t => {
          veinCounts[t.vein] = (veinCounts[t.vein] || 0) + 1;
        });
        const primaryVein = Object.entries(veinCounts).sort((a, b) => b[1] - a[1])[0]?.[0] || null;

        world.chests.push({
          id: "chest_" + p.id,
          kind: "chest",
          paper: p,
          gx, gy,
          ix: iso.x, iy: iso.y,
          primaryVein,
        });
        world.edges.push({
          x1: world.vaultCenter.x, y1: world.vaultCenter.y,
          x2: iso.x, y2: iso.y,
          color: "#d4a853", active: true, isBridge: false
        });
      });

      // 2. Place each Vein's targets in a branching serpentine cavern
      DATA.vein_summary.forEach((v, vIdx) => {
        const theme = getVeinTheme(v.id);
        const vTargets = targets.filter(t => t.vein === v.id);
        // Sort: VERIFIED first, then UNMERGED_DONE, MINING/CLAIMED, UNEXPLORED
        const rank = { VERIFIED: 0, UNMERGED_DONE: 1, MINING: 2, CLAIMED: 2, UNEXPLORED: 3 };
        vTargets.sort((a, b) => (rank[a.status] ?? 4) - (rank[b.status] ?? 4));

        const dirX = Math.cos(theme.angle);
        const dirY = Math.sin(theme.angle);
        const perpX = -dirY;
        const perpY = dirX;

        // Gateway node for this vein
        const gateDist = 5.2;
        const gateGx = dirX * gateDist;
        const gateGy = dirY * gateDist;
        const gateIso = gridToIso(gateGx, gateGy);

        world.edges.push({
          x1: world.hub.x, y1: world.hub.y,
          x2: gateIso.x, y2: gateIso.y,
          color: theme.primary, active: true, isBridge: true
        });

        // Serpentine gallery layout: columns along dir, rows along perp
        const cols = vTargets.length > 24 ? 7 : (vTargets.length > 10 ? 5 : 4);
        const stepFwd = 2.35;
        const stepSide = 2.45;
        let sumX = gateIso.x, sumY = gateIso.y;
        let prevIso = gateIso;

        vTargets.forEach((t, i) => {
          const row = Math.floor(i / cols);
          const colRaw = i % cols;
          // Serpentine zig-zag
          const col = (row % 2 === 0) ? colRaw : (cols - 1 - colRaw);
          const sideOffset = (col - (cols - 1) / 2) * stepSide;
          const fwdOffset = row * stepFwd;

          const gx = gateGx + dirX * (2.0 + fwdOffset) + perpX * sideOffset;
          const gy = gateGy + dirY * (2.0 + fwdOffset) + perpY * sideOffset;
          const iso = gridToIso(gx, gy);

          const isActive = t.status !== "UNEXPLORED";
          world.edges.push({
            x1: prevIso.x, y1: prevIso.y,
            x2: iso.x, y2: iso.y,
            color: theme.primary, active: isActive, isBridge: false
          });

          // Occasional cross-tunnel to node in previous row for authentic mine shaft network
          if (row > 0 && colRaw % 2 === 0 && i - cols >= 0) {
            const upNeighbor = world.chambers[world.chambers.length - cols];
            if (upNeighbor && upNeighbor.target.vein === v.id) {
              world.edges.push({
                x1: upNeighbor.ix, y1: upNeighbor.iy,
                x2: iso.x, y2: iso.y,
                color: theme.primary, active: isActive && upNeighbor.target.status !== "UNEXPLORED", isBridge: false
              });
            }
          }

          const chNode = {
            id: t.id,
            kind: "chamber",
            target: t,
            gx, gy,
            ix: iso.x, iy: iso.y,
            theme,
          };
          world.chambers.push(chNode);
          if (t.module) world.moduleMap[t.module] = chNode;
          sumX += iso.x;
          sumY += iso.y;
          prevIso = iso;
        });

        // 2b. Place Unexplored Sonar Prospects at the outer frontier of this Vein
        const vProspects = prospectsData.filter(p => p.vein === v.id);
        const frontierRow = Math.ceil(vTargets.length / cols) + 0.6;
        vProspects.forEach((p, pi) => {
          const sideOffset = (pi - (vProspects.length - 1) / 2) * 2.7;
          const gx = gateGx + dirX * (2.6 + frontierRow * stepFwd) + perpX * sideOffset;
          const gy = gateGy + dirY * (2.6 + frontierRow * stepFwd) + perpY * sideOffset;
          const iso = gridToIso(gx, gy);
          world.edges.push({
            x1: prevIso.x, y1: prevIso.y,
            x2: iso.x, y2: iso.y,
            color: p.rarity === "LEGENDARY" ? "#f6d887" : theme.primary,
            active: false, isBridge: false
          });
          world.prospects.push({
            id: p.id,
            kind: "prospect",
            prospect: p,
            gx, gy,
            ix: iso.x, iy: iso.y,
            theme,
          });
        });

        // 2c. Place Collapsed / Killed Shafts (落盤した坑道) on the side flank of this Vein
        const vCollapsed = collapsedData.filter(c => c.vein === v.id);
        vCollapsed.forEach((cItem, ci) => {
          const sideSign = -1;
          const sideDist = (cols / 2) * stepSide + 2.4 + (ci % 2) * 2.2;
          const fwdDist = 1.8 + Math.floor(ci / 2) * 2.4;
          const gx = gateGx + dirX * fwdDist + perpX * (sideSign * sideDist);
          const gy = gateGy + dirY * fwdDist + perpY * (sideSign * sideDist);
          const iso = gridToIso(gx, gy);
          world.edges.push({
            x1: gateIso.x, y1: gateIso.y,
            x2: iso.x, y2: iso.y,
            color: "#991b1b", active: false, isBridge: false
          });
          world.collapsed.push({
            id: cItem.id,
            kind: "collapsed",
            item: cItem,
            gx, gy,
            ix: iso.x, iy: iso.y,
            theme,
          });
        });

        const cnt = vTargets.length + 1;
        world.regionCenters[v.id] = { x: sumX / cnt, y: sumY / cnt };
      });

      // Build dependency leylines
      (DATA.leylines || []).forEach(l => {
        const a = world.moduleMap[l.from];
        const b = world.moduleMap[l.to];
        if (a && b) {
          world.leylines.push({ x1: a.ix, y1: a.iy, x2: b.ix, y2: b.iy, color: b.theme.glow });
        }
      });

      world.regionCenters["HUB"] = { x: world.hub.x, y: world.hub.y };

      // Compute bounds
      let minX = Infinity, maxX = -Infinity, minY = Infinity, maxY = -Infinity;
      [...world.chambers, ...world.chests, ...world.prospects, ...world.collapsed, world.hub].forEach(n => {
        const x = n.ix ?? n.x, y = n.iy ?? n.y;
        if (x < minX) minX = x;
        if (x > maxX) maxX = x;
        if (y < minY) minY = y;
        if (y > maxY) maxY = y;
      });
      world.bounds = { minX: minX - 180, maxX: maxX + 180, minY: minY - 180, maxY: maxY + 180 };
    }
    buildWorld();

    // Build Region Quick-Jump Buttons
    const jumpContainer = document.getElementById("region-jumps");
    const jumpItems = [
      { id: "HUB", label: "Sanctum Hub", color: "#d4a853" },
      { id: "VAULT", label: "🧰 Treasury Vault", color: "#f6d887" },
      ...DATA.vein_summary.map(v => ({
        id: v.id, label: v.id, color: getVeinTheme(v.id).primary
      }))
    ];
    jumpContainer.innerHTML = jumpItems.map(j =>
      `<button class="hud-btn" data-jump="${esc(j.id)}"><span class="dot" style="background:${j.color}"></span>${esc(j.label)}</button>`
    ).join("");

    // Camera & Interaction State
    const canvas = document.getElementById("mine-canvas");
    const ctx = canvas.getContext("2d");
    const tooltip = document.getElementById("mine-tooltip");
    const inspector = document.getElementById("inspector");

    const cam = { x: 0, y: 0, zoom: 0.72, targetX: 0, targetY: 0, targetZoom: 0.72 };
    let hoveredNode = null;
    let selectedNode = null;
    let isDragging = false;
    let dragMoved = false;
    let lastMouse = { x: 0, y: 0 };

    function fitAll() {
      const rect = canvas.getBoundingClientRect();
      if (!rect.width || !rect.height) return;
      const bw = world.bounds.maxX - world.bounds.minX;
      const bh = world.bounds.maxY - world.bounds.minY;
      const zx = rect.width / bw;
      const zy = rect.height / bh;
      cam.targetZoom = Math.max(0.28, Math.min(1.15, Math.min(zx, zy) * 0.92));
      cam.targetX = (world.bounds.minX + world.bounds.maxX) / 2;
      cam.targetY = (world.bounds.minY + world.bounds.maxY) / 2;
    }

    function resizeCanvas() {
      const rect = canvas.parentElement.getBoundingClientRect();
      const dpr = window.devicePixelRatio || 1;
      canvas.width = Math.max(1, Math.floor(rect.width * dpr));
      canvas.height = Math.max(1, Math.floor(rect.height * dpr));
      ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    }
    window.addEventListener("resize", resizeCanvas);
    resizeCanvas();
    fitAll();
    cam.x = cam.targetX; cam.y = cam.targetY; cam.zoom = cam.targetZoom;

    jumpContainer.addEventListener("click", e => {
      const btn = e.target.closest("[data-jump]");
      if (!btn) return;
      const id = btn.getAttribute("data-jump");
      const pt = world.regionCenters[id];
      if (pt) {
        cam.targetX = pt.x;
        cam.targetY = pt.y;
        cam.targetZoom = id === "Spec" ? 0.68 : 0.95;
      }
    });
    document.getElementById("btn-zoom-in").onclick = () => { cam.targetZoom = Math.min(2.4, cam.targetZoom * 1.25); };
    document.getElementById("btn-zoom-out").onclick = () => { cam.targetZoom = Math.max(0.22, cam.targetZoom * 0.8); };
    document.getElementById("btn-fit").onclick = fitAll;
    document.getElementById("btn-fullscreen").onclick = () => {
      document.getElementById("mine-stage").classList.toggle("fullscreen");
      setTimeout(() => { resizeCanvas(); fitAll(); }, 50);
    };
    document.getElementById("insp-close").onclick = () => {
      inspector.classList.remove("open");
      selectedNode = null;
    };

    function screenToWorld(sx, sy) {
      const rect = canvas.getBoundingClientRect();
      return {
        x: (sx - rect.width / 2) / cam.zoom + cam.x,
        y: (sy - rect.height / 2) / cam.zoom + cam.y,
      };
    }

    let showLeylines = false;
    document.getElementById("btn-leylines").onclick = (e) => {
      showLeylines = !showLeylines;
      e.currentTarget.classList.toggle("active", showLeylines);
    };

    // Populate Recent Excavations Ticker
    const recentChambers = targets.filter(t => t.is_recent);
    const tickerEl = document.getElementById("hud-ticker");
    const tickerItems = [
      ...recentEvents.slice(0, 4).map(ev => ({
        label: `⚡ ${ev.task_id}: ${ev.detail}`,
        targetId: ev.task_id.replace(/-/g, "_")
      })),
      ...recentChambers.slice(0, 2).map(t => ({
        label: `✨ Recently Mined: ${t.name} (+${t.stats.theorem_count} ores)`,
        targetId: t.id
      }))
    ];
    if (tickerItems.length > 0) {
      tickerEl.style.display = "block";
      tickerEl.innerHTML = `<div class="hud-ticker-title">⛏️ Recent Discoveries (7d)</div>` +
        tickerItems.slice(0, 4).map(it =>
          `<div class="ticker-row" data-tid="${esc(it.targetId)}">${esc(it.label)}</div>`
        ).join("");
      tickerEl.addEventListener("click", e => {
        const row = e.target.closest("[data-tid]");
        if (!row) return;
        const tid = row.getAttribute("data-tid");
        const ch = world.chambers.find(c => c.id === tid || c.id.includes(tid));
        if (ch) {
          cam.targetX = ch.ix; cam.targetY = ch.iy; cam.targetZoom = 1.15;
          openInspector(ch);
        }
      });
    }

    function pickNode(wx, wy) {
      let best = null, bestD = 38;
      for (const c of world.chests) {
        const d = Math.hypot(wx - c.ix, wy - c.iy);
        if (d < bestD) { best = c; bestD = d; }
      }
      for (const p of world.prospects) {
        const d = Math.hypot(wx - p.ix, wy - p.iy);
        if (d < bestD) { best = p; bestD = d; }
      }
      for (const cl of world.collapsed) {
        const d = Math.hypot(wx - cl.ix, wy - cl.iy);
        if (d < bestD) { best = cl; bestD = d; }
      }
      for (const ch of world.chambers) {
        const d = Math.hypot(wx - ch.ix, wy - ch.iy);
        if (d < bestD) { best = ch; bestD = d; }
      }
      return best;
    }

    const activePointers = new Map();
    let pinchStartDist = 0;
    let pinchStartZoom = 0;

    function showTooltipAt(clientX, clientY) {
      const rect = canvas.getBoundingClientRect();
      const w = screenToWorld(clientX - rect.left, clientY - rect.top);
      hoveredNode = pickNode(w.x, w.y);
      canvas.style.cursor = hoveredNode ? "pointer" : "grab";
      if (!hoveredNode) { tooltip.style.display = "none"; return; }
      tooltip.style.display = "block";
      const maxTooltip = Math.min(310, rect.width - 24);
      const tx = Math.min(rect.width - maxTooltip - 8, Math.max(8, clientX - rect.left + 16));
      const ty = Math.min(rect.height - 120, Math.max(12, clientY - rect.top + 16));
      tooltip.style.left = tx + "px";
      tooltip.style.top = ty + "px";
      if (hoveredNode.kind === "chest") {
        const p = hoveredNode.paper;
        const st = p.targets > 0 ? `${p.verified}/${p.targets} verified · 💎 ${p.theorems} ores` : (p.companion ? "Companion Paper" : "Meta-Paper");
        tooltip.innerHTML = `<div class="tt-title">🧰 ${esc(p.id)}</div><div>${esc(p.title)}</div><div class="tt-sub">${esc(p.venue)} · ${st}</div>`;
      } else if (hoveredNode.kind === "prospect") {
        const pr = hoveredNode.prospect;
        const badge = pr.blocked ? "⚠ BLOCKED" : (pr.rarity === "LEGENDARY" ? "★ RARE VEIN" : "📡 SONAR");
        tooltip.innerHTML = `<div class="tt-title">${badge} · ${esc(pr.title)}</div><div>${esc(pr.subtitle)}</div><div class="tt-sub">Vein: ${esc(pr.vein)} · Score: ${pr.score.toFixed(2)}</div>`;
      } else if (hoveredNode.kind === "collapsed") {
        const cl = hoveredNode.item;
        tooltip.innerHTML = `<div class="tt-title" style="color:#fca5a5">💀 COLLAPSED · ${esc(cl.task_id)}</div><div>${esc(cl.title)}</div><div class="tt-sub">${esc(cl.vein)} · <strong>${esc(cl.status)}</strong></div>`;
      } else {
        const t = hoveredNode.target;
        const icon = t.status === "MINING" || t.status === "CLAIMED" ? "🤖" : (t.status === "VERIFIED" ? "💎" : "🪨");
        const nov = t.novelty_status ? ` · <strong style="color:#f6d887">${esc(t.novelty_status)}</strong>` : "";
        const gate = t.gate_phase ? ` · ${esc(t.gate_phase)}` : "";
        tooltip.innerHTML = `<div class="tt-title">${icon} ${esc(t.name)}</div><div class="tt-sub">${esc(t.vein)} · <strong>${esc(t.status)}</strong>${gate}${nov} · ${t.stats.theorem_count} ores</div><div class="tt-sub"><code>${esc(t.module)}</code></div>`;
      }
    }

    canvas.addEventListener("pointerdown", e => {
      if (e.pointerType === "mouse" && e.button !== 0) return;
      activePointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      try { canvas.setPointerCapture(e.pointerId); } catch (_) {}
      if (activePointers.size === 1) {
        isDragging = true;
        dragMoved = false;
        lastMouse = { x: e.clientX, y: e.clientY };
        tooltip.style.display = "none";
      } else if (activePointers.size === 2) {
        const pts = [...activePointers.values()];
        isDragging = false;
        dragMoved = true;
        pinchStartDist = Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y) || 1;
        pinchStartZoom = cam.targetZoom;
      }
    });

    canvas.addEventListener("pointermove", e => {
      const pos = activePointers.get(e.pointerId);
      if (pos) { pos.x = e.clientX; pos.y = e.clientY; }
      if (activePointers.size === 2) {
        const pts = [...activePointers.values()];
        const dist = Math.hypot(pts[0].x - pts[1].x, pts[0].y - pts[1].y) || 1;
        cam.targetZoom = Math.max(0.22, Math.min(2.4, pinchStartZoom * dist / pinchStartDist));
        return;
      }
      if (isDragging && activePointers.has(e.pointerId)) {
        const dx = e.clientX - lastMouse.x;
        const dy = e.clientY - lastMouse.y;
        if (Math.hypot(dx, dy) > 3) dragMoved = true;
        cam.x -= dx / cam.zoom; cam.targetX = cam.x;
        cam.y -= dy / cam.zoom; cam.targetY = cam.y;
        lastMouse = { x: e.clientX, y: e.clientY };
        return;
      }
      if (e.pointerType === "mouse") showTooltipAt(e.clientX, e.clientY);
    });

    function endPointer(e) {
      activePointers.delete(e.pointerId);
      try { canvas.releasePointerCapture(e.pointerId); } catch (_) {}
      if (activePointers.size === 0) {
        isDragging = false;
      } else if (activePointers.size === 1) {
        const p = [...activePointers.values()][0];
        lastMouse = { x: p.x, y: p.y };
        isDragging = false;
      }
    }
    canvas.addEventListener("pointerup", endPointer);
    canvas.addEventListener("pointercancel", endPointer);
    canvas.addEventListener("pointerleave", () => {
      if (!isDragging) { hoveredNode = null; tooltip.style.display = "none"; }
    });
    window.addEventListener("pointermove", e => {
      if (e.target !== canvas && !isDragging) tooltip.style.display = "none";
    });

    canvas.addEventListener("wheel", e => {
      e.preventDefault();
      const factor = e.deltaY < 0 ? 1.12 : 0.89;
      cam.targetZoom = Math.max(0.22, Math.min(2.4, cam.targetZoom * factor));
    }, { passive: false });

    canvas.addEventListener("click", e => {
      if (dragMoved) return;
      const rect = canvas.getBoundingClientRect();
      const w = screenToWorld(e.clientX - rect.left, e.clientY - rect.top);
      const hit = pickNode(w.x, w.y);
      if (hit) openInspector(hit);
    });

    function openInspector(node) {
      selectedNode = node;
      inspector.classList.add("open");
      const kindEl = document.getElementById("insp-kind");
      const titleEl = document.getElementById("insp-title");
      const bodyEl = document.getElementById("insp-body");

      if (node.kind === "chest") {
        const p = node.paper;
        kindEl.textContent = "TREASURE CHEST · PAPER RELIC";
        titleEl.textContent = p.id;
        const relTargets = targets.filter(t => t.paper === p.id);
        bodyEl.innerHTML = `
          <div class="kv"><div class="k">Title</div><div>${esc(p.title)}</div></div>
          <div class="kv"><div class="k">Venue</div><div>${esc(p.venue)}</div></div>
          <div class="kv"><div class="k">Treasure Progress</div><div>${p.verified} / ${p.targets} chambers verified · 💎 ${p.theorems} ores</div></div>
          ${p.path ? `<div class="kv"><div class="k">LaTeX Source</div><a href="${repoUrl}/blob/main/${esc(p.path)}/main.tex" target="_blank" rel="noopener"><code>${esc(p.path)}/main.tex</code></a></div>` : ""}
          <div class="kv"><div class="k">Linked Chambers (${relTargets.length})</div>
            <div style="margin-top:4px">${relTargets.map(t => `<span class="thm-pill">${esc(t.name)}</span>`).join("") || "<span class='meta'>None</span>"}</div>
          </div>
          <button class="pill active" style="margin-top:8px" onclick="filterCodex('${esc(p.id)}')">Filter in Codex Below ↓</button>
        `;
      } else if (node.kind === "prospect") {
        const pr = node.prospect;
        kindEl.textContent = `SONAR PROSPECT · ${pr.rarity}`;
        titleEl.textContent = pr.title;
        bodyEl.innerHTML = `
          <div class="kv"><span class="badge b-MINING">${esc(pr.rarity)}</span> <span class="badge b-UNEXPLORED">${esc(pr.stage)}</span></div>
          <div class="kv"><div class="k">Boundary / Target</div><div>${esc(pr.subtitle)}</div></div>
          ${pr.motif ? `<div class="kv"><div class="k">Motif</div><div>${esc(pr.motif)}</div></div>` : ""}
          ${pr.assumption ? `<div class="kv"><div class="k">Key Assumption</div><div><code>${esc(pr.assumption)}</code></div></div>` : ""}
          ${(pr.state_separation || []).length ? `<div class="kv"><div class="k">State Separation</div><ul style="margin:4px 0 0 16px;padding:0">${pr.state_separation.map(s => `<li>${esc(s)}</li>`).join("")}</ul></div>` : ""}
          ${pr.url ? `<div class="kv"><a class="pill active" href="${esc(pr.url)}" target="_blank" rel="noopener">Open GitHub Issue ↗</a></div>` : ""}
        `;
      } else if (node.kind === "collapsed") {
        const cl = node.item;
        kindEl.textContent = `COLLAPSED SHAFT · ${cl.status}`;
        titleEl.textContent = cl.task_id;
        bodyEl.innerHTML = `
          <div class="kv"><span class="badge" style="background:rgba(239,68,68,0.2);color:#fca5a5;border:1px solid rgba(239,68,68,0.5)">💀 ${esc(cl.status)}</span></div>
          <div class="kv"><div class="k">Title</div><div>${esc(cl.title)}</div></div>
          ${cl.module ? `<div class="kv"><div class="k">Target Module</div><div><code>${esc(cl.module)}</code></div></div>` : ""}
          <div class="kv"><div class="k">Collapse Reason</div><div>${esc(cl.reason)}</div></div>
          <div class="kv"><a class="pill active" href="${repoUrl}/tree/main/${esc(cl.path)}" target="_blank" rel="noopener">Inspect Task Artifacts ↗</a></div>
        `;
      } else {
        const t = node.target;
        const leanRel = t.lean_path || t.doc_path;
        kindEl.textContent = `${t.vein.toUpperCase()} VEIN · ${t.status} (${t.gate_phase || "G0"})`;
        titleEl.textContent = t.name;
        const thms = (t.stats.theorems || []).map(x => {
          const href = (t.status === "VERIFIED" && leanRel) ? `${repoUrl}/blob/main/${esc(leanRel)}#L${x.line}` : null;
          return href
            ? `<a class="thm-pill" href="${href}" target="_blank" rel="noopener">💎 ${esc(x.name)}</a>`
            : `<span class="thm-pill">💎 ${esc(x.name)}</span>`;
        }).join("");
        const auditHtml = t.audit
          ? `<div class="kv"><div class="k">G4 Adversarial Audit</div><div>${t.audit.pass ? "✅ PASS" : "❌ FAIL"} · Mutants ${t.audit.mutants_killed}/${t.audit.mutants_total} · Crosschecks ${t.audit.crosscheck_checks}</div></div>`
          : "";
        bodyEl.innerHTML = `
          <div class="kv"><span class="badge b-${esc(t.status)}">${esc(t.status)}</span> ${t.novelty_status ? `<span class="badge b-VERIFIED">${esc(t.novelty_status)}</span>` : ""} ${t.is_recent ? `<span class="badge b-MINING">✨ RECENT</span>` : ""}</div>
          <div class="kv"><div class="k">Module</div>${(t.status === "VERIFIED" && leanRel) ? `<a href="${repoUrl}/blob/main/${esc(leanRel)}" target="_blank" rel="noopener"><code>${esc(t.module)}</code></a>` : `<code>${esc(t.module)}</code>`}</div>
          <div class="kv"><div class="k">Paper Chest</div><div>${t.paper ? `🧰 <code>${esc(t.paper)}</code>` : "-"}</div></div>
          ${auditHtml}
          <div class="kv"><div class="k">Extracted Ores (Theorems: ${t.stats.theorem_count})</div><div>${thms || "<span class='meta'>No theorems extracted yet</span>"}</div></div>
          <button class="pill active" style="margin-top:10px" onclick="filterCodex('${esc(t.id)}')">Locate in Codex Table ↓</button>
        `;
      }
    }

    window.filterCodex = function(q) {
      activeVein = "ALL";
      updateFilterPills();
      searchEl.value = q;
      renderTable(q);
      searchEl.scrollIntoView({ behavior: "smooth", block: "center" });
    };

    // -------------------------------------------------------------------------
    // Ambient Particles (Embers & Drill Sparks)
    // -------------------------------------------------------------------------
    const embers = Array.from({ length: 55 }, () => ({
      x: (Math.random() - 0.5) * 1800,
      y: (Math.random() - 0.5) * 1400,
      vx: (Math.random() - 0.5) * 0.25,
      vy: -0.25 - Math.random() * 0.45,
      r: 1 + Math.random() * 2,
      a: 0.2 + Math.random() * 0.5,
      c: Math.random() > 0.35 ? "#f6d887" : "#fb7185"
    }));
    const sparks = [];

    // -------------------------------------------------------------------------
    // Isometric Drawing Primitives
    // -------------------------------------------------------------------------
    function drawIsoDiamond(x, y, rx, ry, fill, stroke, lw = 1.2) {
      ctx.beginPath();
      ctx.moveTo(x, y - ry);
      ctx.lineTo(x + rx, y);
      ctx.lineTo(x, y + ry);
      ctx.lineTo(x - rx, y);
      ctx.closePath();
      if (fill) { ctx.fillStyle = fill; ctx.fill(); }
      if (stroke) { ctx.strokeStyle = stroke; ctx.lineWidth = lw; ctx.stroke(); }
    }

    function drawCrystalOre(x, y, count, color, glow, time) {
      if (count <= 0) return;
      const spires = count >= 12 ? 4 : (count >= 5 ? 3 : (count >= 2 ? 2 : 1));
      const pulse = 0.75 + 0.25 * Math.sin(time * 2.6 + x * 0.05);
      // Soft aura
      const grad = ctx.createRadialGradient(x, y - 8, 2, x, y - 8, 24);
      grad.addColorStop(0, color + "66");
      grad.addColorStop(1, "transparent");
      ctx.fillStyle = grad;
      ctx.beginPath(); ctx.arc(x, y - 8, 24, 0, Math.PI * 2); ctx.fill();

      const offsets = spires === 1 ? [[0, 0, 14]]
        : spires === 2 ? [[-5, 2, 11], [5, -1, 15]]
        : spires === 3 ? [[-7, 2, 11], [0, -2, 17], [7, 2, 12]]
        : [[-9, 3, 10], [-3, -2, 18], [4, 0, 15], [9, 3, 11]];

      offsets.forEach(([ox, oy, h]) => {
        const cx = x + ox, cy = y + oy;
        // Left facet
        ctx.beginPath();
        ctx.moveTo(cx, cy - h);
        ctx.lineTo(cx - 4.5, cy - 3);
        ctx.lineTo(cx, cy + 2);
        ctx.closePath();
        ctx.fillStyle = color;
        ctx.fill();
        // Right highlight facet
        ctx.beginPath();
        ctx.moveTo(cx, cy - h);
        ctx.lineTo(cx + 4.5, cy - 3);
        ctx.lineTo(cx, cy + 2);
        ctx.closePath();
        ctx.fillStyle = glow;
        ctx.globalAlpha = 0.85 * pulse;
        ctx.fill();
        ctx.globalAlpha = 1;
      });
    }

    function drawMiningRobot(x, y, time) {
      const bob = Math.sin(time * 8) * 1.4;
      const drillExt = Math.sin(time * 18) * 2.5;

      // Shadow
      ctx.fillStyle = "rgba(0,0,0,0.5)";
      ctx.beginPath(); ctx.ellipse(x, y + 6, 14, 7, 0, 0, Math.PI * 2); ctx.fill();

      // Caterpillar Treads
      ctx.fillStyle = "#1e293b";
      ctx.strokeStyle = "#475569";
      ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.roundRect(x - 13, y - 1, 26, 7, 3); ctx.fill(); ctx.stroke();

      // Chassis
      ctx.fillStyle = "#f59e0b";
      ctx.strokeStyle = "#78350f";
      ctx.beginPath(); ctx.roundRect(x - 10, y - 14 + bob, 20, 14, 3); ctx.fill(); ctx.stroke();

      // Glowing Visor
      ctx.fillStyle = "#38bdf8";
      ctx.fillRect(x - 6, y - 11 + bob, 12, 4);

      // Spinning Beacon on Top
      const beaconGlow = 0.5 + 0.5 * Math.sin(time * 10);
      ctx.fillStyle = `rgba(251, 113, 133, ${0.5 + beaconGlow * 0.5})`;
      ctx.beginPath(); ctx.arc(x, y - 17 + bob, 3.2, 0, Math.PI * 2); ctx.fill();

      // Articulated Drill Arm + Laser Beam
      const tipX = x + 18 + drillExt;
      const tipY = y - 6 + bob;
      ctx.strokeStyle = "#cbd5e1"; ctx.lineWidth = 3;
      ctx.beginPath(); ctx.moveTo(x + 8, y - 7 + bob); ctx.lineTo(tipX, tipY); ctx.stroke();

      // Drill bit
      ctx.fillStyle = "#e2e8f0";
      ctx.beginPath();
      ctx.moveTo(tipX, tipY - 3);
      ctx.lineTo(tipX + 7, tipY);
      ctx.lineTo(tipX, tipY + 3);
      ctx.closePath(); ctx.fill();

      // Laser pulse
      ctx.strokeStyle = "rgba(251, 191, 36, 0.8)";
      ctx.lineWidth = 1.5;
      ctx.beginPath(); ctx.moveTo(tipX + 6, tipY); ctx.lineTo(tipX + 16, tipY + 2); ctx.stroke();

      // Emit sparks occasionally
      if (Math.random() < 0.38) {
        sparks.push({
          x: tipX + 10, y: tipY + 1,
          vx: (Math.random() - 0.2) * 2.2,
          vy: -1.5 - Math.random() * 2,
          life: 1.0
        });
      }
    }

    function drawTreasureChest(c, time, isHovered, isSelected) {
      const { ix: x, iy: y, paper: p } = c;
      const isDone = p.verified === p.targets && p.targets > 0;
      const isMeta = p.targets === 0;

      // Platform dais
      drawIsoDiamond(x, y + 6, 26, 13, "#241932", isHovered || isSelected ? "#f6d887" : "#735723", isHovered ? 2.2 : 1.3);

      // Radiant beam if unlocked
      if (isDone) {
        const beamGrad = ctx.createLinearGradient(x, y, x, y - 55);
        beamGrad.addColorStop(0, "rgba(246, 216, 135, 0.48)");
        beamGrad.addColorStop(1, "rgba(246, 216, 135, 0)");
        ctx.fillStyle = beamGrad;
        ctx.beginPath();
        ctx.moveTo(x - 12, y - 4);
        ctx.lineTo(x + 12, y - 4);
        ctx.lineTo(x + 22, y - 55);
        ctx.lineTo(x - 22, y - 55);
        ctx.closePath();
        ctx.fill();
      }

      // Chest 3D Base
      const w = 15, h = 11;
      const baseColor = isMeta ? "#4c1d95" : "#5c2d16";
      const trimColor = isDone ? "#f6d887" : "#d4a853";
      ctx.fillStyle = baseColor;
      ctx.strokeStyle = trimColor;
      ctx.lineWidth = 1.6;
      ctx.beginPath();
      ctx.roundRect(x - w, y - h, w * 2, h + 5, 3);
      ctx.fill(); ctx.stroke();

      // Chest Lid (slightly open if done)
      const lidOffset = isDone ? -4 : 0;
      ctx.fillStyle = isMeta ? "#6d28d9" : "#7c3f1d";
      ctx.beginPath();
      ctx.roundRect(x - w - 1, y - h - 7 + lidOffset, (w + 1) * 2, 8, 3);
      ctx.fill(); ctx.stroke();

      // Golden Clasp
      ctx.fillStyle = trimColor;
      ctx.fillRect(x - 3, y - h - 1, 6, 6);

      // Label
      ctx.font = "600 10px Inter, sans-serif";
      ctx.textAlign = "center";
      ctx.fillStyle = "#f6d887";
      ctx.fillText(p.id, x, y + 25);
    }

    function drawProspectSonar(pNode, time, isHovered, isSelected) {
      const { ix: x, iy: y, prospect: pr, theme } = pNode;
      const isLeg = pr.rarity === "LEGENDARY";
      const ringColor = pr.blocked ? "#ef4444" : (isLeg ? "#f6d887" : theme.primary);

      // Pulsing sonar rings
      for (let k = 0; k < 2; k++) {
        const phase = (time * 0.7 + k * 0.5) % 1;
        const rx = 14 + phase * 26;
        const ry = 7 + phase * 13;
        ctx.save();
        ctx.globalAlpha = (1 - phase) * (isLeg ? 0.75 : 0.45);
        drawIsoDiamond(x, y, rx, ry, null, ringColor, isLeg ? 2 : 1.2);
        ctx.restore();
      }

      // Base rock silhouette
      drawIsoDiamond(x, y, 22, 11, "#14101d", (isHovered || isSelected) ? "#fff" : ringColor, isHovered ? 2.2 : 1.3);

      // Floating aura crystal / hazard
      const bob = Math.sin(time * 3 + x) * 2.5;
      if (pr.blocked) {
        ctx.font = "700 13px Inter, sans-serif";
        ctx.textAlign = "center";
        ctx.fillStyle = "#ef4444";
        ctx.fillText("⚠", x, y - 6 + bob);
      } else {
        const grad = ctx.createRadialGradient(x, y - 10 + bob, 1, x, y - 10 + bob, isLeg ? 22 : 14);
        grad.addColorStop(0, ringColor + "aa");
        grad.addColorStop(1, "transparent");
        ctx.fillStyle = grad;
        ctx.beginPath(); ctx.arc(x, y - 10 + bob, isLeg ? 22 : 14, 0, Math.PI * 2); ctx.fill();

        ctx.font = "700 9px Inter, sans-serif";
        ctx.textAlign = "center";
        ctx.fillStyle = isLeg ? "#fde68a" : theme.glow;
        ctx.fillText(isLeg ? "★ RARE VEIN" : "📡 SONAR", x, y + 20);
      }
    }

    function drawCollapsedShaft(cNode, time, isHovered, isSelected) {
      const { ix: x, iy: y, item: cl } = cNode;
      // Cracked dark crimson tile
      drawIsoDiamond(x, y, 25, 12.5, "#1f0e13", (isHovered || isSelected) ? "#fca5a5" : "#991b1b", isHovered ? 2.4 : 1.5);

      // Rubble boulders
      ctx.fillStyle = "#451a22";
      ctx.beginPath(); ctx.arc(x - 6, y - 2, 5, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = "#5c212b";
      ctx.beginPath(); ctx.arc(x + 5, y - 3, 6, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = "#2b1016";
      ctx.beginPath(); ctx.arc(x, y + 1, 4.5, 0, Math.PI * 2); ctx.fill();

      // Crossed hazard beams (X barricade)
      ctx.strokeStyle = "#ef4444";
      ctx.lineWidth = 2.2;
      ctx.beginPath();
      ctx.moveTo(x - 9, y - 10); ctx.lineTo(x + 9, y - 1);
      ctx.moveTo(x + 9, y - 10); ctx.lineTo(x - 9, y - 1);
      ctx.stroke();

      ctx.font = "700 9px Inter, sans-serif";
      ctx.textAlign = "center";
      ctx.fillStyle = "#fca5a5";
      ctx.fillText(`💀 ${cl.status}`, x, y + 21);
    }

    function renderLoop(now) {
      const time = now * 0.001;
      // Smooth camera lerp
      cam.x += (cam.targetX - cam.x) * 0.14;
      cam.y += (cam.targetY - cam.y) * 0.14;
      cam.zoom += (cam.targetZoom - cam.zoom) * 0.14;

      const rect = canvas.getBoundingClientRect();
      ctx.clearRect(0, 0, rect.width, rect.height);

      ctx.save();
      ctx.translate(rect.width / 2, rect.height / 2);
      ctx.scale(cam.zoom, cam.zoom);
      ctx.translate(-cam.x, -cam.y);

      // 1. Draw Tunnel Corridors & Bridges (坑道)
      for (const e of world.edges) {
        ctx.save();
        ctx.beginPath();
        ctx.moveTo(e.x1, e.y1);
        ctx.lineTo(e.x2, e.y2);
        if (e.isBridge) {
          ctx.strokeStyle = "rgba(212, 168, 83, 0.25)";
          ctx.lineWidth = 12;
          ctx.stroke();
          ctx.strokeStyle = e.color + "aa";
          ctx.lineWidth = 2.5;
          ctx.stroke();
        } else if (e.active) {
          // Carved mine tunnel walls + glowing rail
          ctx.strokeStyle = "#171122";
          ctx.lineWidth = 14;
          ctx.stroke();
          ctx.strokeStyle = e.color + "77";
          ctx.lineWidth = 2;
          ctx.stroke();
        } else {
          ctx.setLineDash([5, 6]);
          ctx.strokeStyle = "rgba(100, 116, 139, 0.3)";
          ctx.lineWidth = 1.5;
          ctx.stroke();
        }
        ctx.restore();
      }

      // 1b. Optional Theorem Dependency Leylines
      if (showLeylines) {
        ctx.save();
        for (const l of world.leylines) {
          ctx.beginPath();
          ctx.moveTo(l.x1, l.y1);
          ctx.lineTo(l.x2, l.y2);
          ctx.strokeStyle = l.color + "55";
          ctx.lineWidth = 1.4;
          ctx.setLineDash([4, 4]);
          ctx.lineDashOffset = -time * 18;
          ctx.stroke();
        }
        ctx.restore();
      }

      // 2. Draw Central Silica Sanctum Hub
      drawIsoDiamond(world.hub.x, world.hub.y, 68, 34, "#1d152b", "#d4a853", 2.5);
      drawIsoDiamond(world.hub.x, world.hub.y, 46, 23, "#2a1d3d", "#f6d887", 1.5);
      ctx.font = "700 13px Cinzel, Georgia, serif";
      ctx.textAlign = "center";
      ctx.fillStyle = "#f6d887";
      ctx.fillText("SILICA SANCTUM", world.hub.x, world.hub.y + 4);

      // Treasury Vault Dais
      if (world.vaultCenter) {
        drawIsoDiamond(world.vaultCenter.x, world.vaultCenter.y, 52, 26, "#221830", "#d4a853", 2);
        ctx.font = "700 11px Cinzel, Georgia, serif";
        ctx.fillStyle = "#f6d887";
        ctx.fillText("TREASURY VAULT", world.vaultCenter.x, world.vaultCenter.y + 4);
      }

      // 3. Sort Chambers, Chests & Prospects by Y for Painter's Algorithm (2.5D depth)
      const renderables = [
        ...world.chambers.map(c => ({ ...c, sortY: c.iy })),
        ...world.chests.map(c => ({ ...c, sortY: c.iy })),
        ...world.prospects.map(c => ({ ...c, sortY: c.iy })),
        ...world.collapsed.map(c => ({ ...c, sortY: c.iy })),
      ].sort((a, b) => a.sortY - b.sortY);

      for (const node of renderables) {
        const isHov = hoveredNode && hoveredNode.id === node.id;
        const isSel = selectedNode && selectedNode.id === node.id;

        if (node.kind === "chest") {
          drawTreasureChest(node, time, isHov, isSel);
          continue;
        }
        if (node.kind === "prospect") {
          drawProspectSonar(node, time, isHov, isSel);
          continue;
        }
        if (node.kind === "collapsed") {
          drawCollapsedShaft(node, time, isHov, isSel);
          continue;
        }

        const { ix: x, iy: y, target: t, theme } = node;
        const isVerified = t.status === "VERIFIED";
        const isUnmerged = t.status === "UNMERGED_DONE";
        const isMining = t.status === "MINING" || t.status === "CLAIMED";
        const isUnexplored = t.status === "UNEXPLORED";

        // Recent Discovery Golden Shimmer Halo
        if (t.is_recent && isVerified) {
          const pulse = 0.35 + 0.25 * Math.sin(time * 3 + x * 0.1);
          ctx.save();
          ctx.globalAlpha = pulse;
          drawIsoDiamond(x, y, 34, 17, null, "#f6d887", 2.2);
          ctx.restore();
        }

        const tileFill = isVerified ? "#1b1626"
          : isUnmerged ? "#132138"
          : isMining ? "#291c12"
          : "#0f0d14";
        const tileStroke = (isHov || isSel) ? "#f6d887"
          : isVerified ? theme.primary
          : isUnmerged ? "#60a5fa"
          : isMining ? "#fbbf24"
          : "#334155";

        drawIsoDiamond(x, y, 28, 14, tileFill, tileStroke, (isHov || isSel) ? 2.4 : 1.4);

        if (isUnexplored) {
          // Sealed rock monolith
          ctx.fillStyle = "#1e293b";
          ctx.beginPath();
          ctx.moveTo(x - 10, y + 2); ctx.lineTo(x - 5, y - 14); ctx.lineTo(x + 6, y - 11); ctx.lineTo(x + 11, y + 2);
          ctx.closePath(); ctx.fill();
        } else {
          // Crystal Ores (鉱石) for proved theorems
          if (t.stats.theorem_count > 0) {
            drawCrystalOre(x, y - 2, t.stats.theorem_count, theme.primary, theme.glow, time);
          }
          // Mining Robot (掘削ロボット) + Rock HP / Gate Phase badge
          if (isMining) {
            drawMiningRobot(x - 4, y - 4, time);
            const sorry = t.stats.sorry_count || 0;
            const hpLabel = sorry > 0 ? `${t.gate_phase} · ${sorry} sorry` : `${t.gate_phase || "G3"}`;
            ctx.font = "700 9px Inter, sans-serif";
            ctx.textAlign = "center";
            ctx.fillStyle = "#fde68a";
            ctx.fillText(hpLabel, x, y + 22);
          }
        }
      }

      // 4. Draw Drill Sparks & Ambient Embers
      for (let i = sparks.length - 1; i >= 0; i--) {
        const s = sparks[i];
        s.x += s.vx; s.y += s.vy; s.vy += 0.14; s.life -= 0.04;
        if (s.life <= 0) { sparks.splice(i, 1); continue; }
        ctx.fillStyle = `rgba(253, 224, 71, ${s.life})`;
        ctx.fillRect(s.x, s.y, 2.2, 2.2);
      }
      for (const e of embers) {
        e.x += e.vx; e.y += e.vy;
        if (e.y < world.bounds.minY) { e.y = world.bounds.maxY; e.x = (Math.random() - 0.5) * 1800; }
        ctx.globalAlpha = e.a * (0.6 + 0.4 * Math.sin(time * 2 + e.x));
        ctx.fillStyle = e.c;
        ctx.beginPath(); ctx.arc(e.x, e.y, e.r, 0, Math.PI * 2); ctx.fill();
      }
      ctx.globalAlpha = 1;

      ctx.restore();
      requestAnimationFrame(renderLoop);
    }
    requestAnimationFrame(renderLoop);
  </script>
</body>
</html>
"""

    return (
        template
        .replace("__JSON_BLOB__", json_blob)
        .replace("__GENERATED__", generated)
        .replace("__REPO_URL__", GITHUB_REPO_URL)
    )


def cmd_render(args: argparse.Namespace) -> int:
    snap = collect_snapshot(include_worktrees=not getattr(args, "no_worktrees", False))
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
    p_render.add_argument("--no-worktrees", action="store_true",
                          help="Render the committed main-tree snapshot only (ignore local worktrees)")
    p_render.set_defaults(func=cmd_render)

    return p


def main() -> int:
    parser = build_parser()
    args = parser.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
