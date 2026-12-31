#!/usr/bin/env python3
"""Build the SilicaMine verification-adequacy aggregation benchmark (T-013 probe2).

The source of truth for audit/claim counts is `scripts/audit_stats.py --json`
(plus its --check mode).  This script does NOT re-run Lean/audits; it aggregates
the existing recorded audit assets read-only and keeps logged vs on-disk mutant
counts separate.  Standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path


def find_repo(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    here = Path(__file__).resolve().parent
    for cand in [here, *here.parents]:
        if (cand / "scripts/audit_stats.py").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing scripts/audit_stats.py; "
        "pass --repo or set SILICAMINE_REPO")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def relpath(path: Path, repo: Path) -> str:
    try:
        return str(path.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(path)


def read_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            out.append(json.loads(line))
    return out


def read_jsonl_with_lines(path: Path):
    """Return (line_number, raw_line, parsed_obj) for non-empty JSONL lines."""
    if not path.exists():
        return []
    out = []
    for no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.strip():
            out.append((no, line, json.loads(line)))
    return out


def classify_mutant_outcome(m: dict) -> str:
    if m.get("timeout") is True or m.get("timed_out") is True:
        return "timeout"
    if m.get("skipped") is True or m.get("skip") is True:
        return "skipped"
    if m.get("killed") is True:
        return "killed"
    if m.get("killed") is False:
        return "survived"
    return "unknown"


def run_capture(cmd: list[str], cwd: Path):
    cp = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    return cp.returncode, cp.stdout, cp.stderr


def rate(killed, total):
    return round(killed / total, 6) if total else None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
    args = ap.parse_args()
    repo = find_repo(args.repo)
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    failures: list[str] = []

    # --- existing regression checks (read-only) ---
    audit_check_cmd = [sys.executable, "scripts/audit_stats.py", "--check"]
    ac_rc, ac_out, ac_err = run_capture(audit_check_cmd, repo)
    (out_dir / "audit_stats_check.log").write_text(
        ac_out + (("\n[stderr]\n" + ac_err) if ac_err else ""), encoding="utf-8")

    claims_check_cmd = [sys.executable, "scripts/claims.py", "check"]
    cc_rc, cc_out, cc_err = run_capture(claims_check_cmd, repo)
    (out_dir / "claims_check.log").write_text(
        cc_out + (("\n[stderr]\n" + cc_err) if cc_err else ""), encoding="utf-8")

    # --- source of truth: audit_stats.py --json ---
    audit_json_cmd = [sys.executable, "scripts/audit_stats.py", "--json"]
    aj_rc, aj_out, aj_err = run_capture(audit_json_cmd, repo)
    (out_dir / "audit_stats.json").write_text(aj_out, encoding="utf-8")
    try:
        audit_doc = json.loads(aj_out) if aj_rc == 0 else None
    except json.JSONDecodeError:
        audit_doc = None
    audit_json_sha = sha256_bytes(aj_out.encode("utf-8"))
    if audit_doc is None:
        failures.append("audit_stats_json_unparseable")

    raw_summary = (audit_doc or {}).get("summary", {})
    raw_rows = (audit_doc or {}).get("tasks", [])

    # --- claims ledger / proof log snapshots (with per-line provenance) ---
    claims_path = repo / "research/memory/claims.jsonl"
    proof_log_path = repo / "research/logs/proof_log.jsonl"
    claims_file_sha = sha256_file(claims_path) if claims_path.is_file() else None
    claims_file_size = claims_path.stat().st_size if claims_path.is_file() else None
    proof_file_sha = sha256_file(proof_log_path) if proof_log_path.is_file() else None
    proof_file_size = proof_log_path.stat().st_size if proof_log_path.is_file() else None
    claims_lines = read_jsonl_with_lines(claims_path)
    proof_lines = read_jsonl_with_lines(proof_log_path)
    claims_records = [obj for _, _, obj in claims_lines]
    claims_by_id = {r["id"]: r for r in claims_records if "id" in r}
    claim_line_prov: dict[str, dict] = {}
    for no, raw_line, obj in claims_lines:
        tid = obj.get("id")
        if tid is not None:
            claim_line_prov[tid] = {
                "path": relpath(claims_path, repo),
                "file_size": claims_file_size,
                "file_sha256": claims_file_sha,
                "line_number": no,
                "line_sha256": sha256_bytes(raw_line.encode("utf-8")),
            }
    proof_entries = [obj for _, _, obj in proof_lines]
    latest_g4: dict[str, dict] = {}
    latest_g4_prov: dict[str, dict] = {}
    for no, raw_line, entry in proof_lines:
        if entry.get("phase") == "G4_adversarial_audit":
            tid = entry["task_id"]
            latest_g4[tid] = entry
            latest_g4_prov[tid] = {
                "path": relpath(proof_log_path, repo),
                "file_size": proof_file_size,
                "file_sha256": proof_file_sha,
                "line_number": no,
                "line_sha256": sha256_bytes(raw_line.encode("utf-8")),
            }

    # --- independent disk scan of mutant .lean files ---
    tasks_root = repo / "research/tasks"
    disk_scan: dict[str, dict] = {}
    for task_dir in sorted(p for p in tasks_root.iterdir() if p.is_dir()):
        md = task_dir / "audit" / "mutants"
        files = sorted(md.glob("*.lean")) if md.is_dir() else []
        indep = [f for f in files if f.name.startswith("indep_")]
        non_indep = [f for f in files if not f.name.startswith("indep_")]
        disk_scan[task_dir.name] = {
            "total": len(files), "independent": len(indep),
            "implementer": len(non_indep),
        }

    # --- per-task aggregation ---
    per_task: list[dict] = []
    missing_provenance_files: list[str] = []
    disk_scan_mismatches: list[dict] = []
    for raw in sorted(raw_rows, key=lambda r: r["task"]):
        task = raw["task"]
        claim = claims_by_id.get(task, {})
        contract_path = tasks_root / task / "contract.json"
        contract = {}
        contract_rel = relpath(contract_path, repo)
        if contract_path.is_file():
            contract = json.loads(contract_path.read_text(encoding="utf-8"))
            contract_info = {
                "path": contract_rel,
                "size": contract_path.stat().st_size,
                "sha256": sha256_file(contract_path),
            }
        else:
            missing_provenance_files.append(contract_rel)
            contract_info = None

        # Module file provenance (if the claim names a Lean module).
        module_name = claim.get("module")
        if module_name:
            module_path = repo / (module_name.replace(".", "/") + ".lean")
            module_info = {
                "name": module_name,
                "path": relpath(module_path, repo),
                "exists": module_path.is_file(),
                "size": module_path.stat().st_size if module_path.is_file() else None,
                "sha256": sha256_file(module_path) if module_path.is_file() else None,
            }
        else:
            module_info = {"name": None, "path": None, "exists": False,
                           "size": None, "sha256": None}

        # Claim / audit-log per-line provenance.
        claim_info = claim_line_prov.get(task, {
            "path": relpath(claims_path, repo),
            "file_size": claims_file_size,
            "file_sha256": claims_file_sha,
            "line_number": None,
            "line_sha256": None,
        })
        audit_info = latest_g4_prov.get(task, {
            "path": relpath(proof_log_path, repo),
            "file_size": proof_file_size,
            "file_sha256": proof_file_sha,
            "line_number": None,
            "line_sha256": None,
        })
        audit_info = dict(audit_info)
        audit_info["present"] = task in latest_g4

        # On-disk mutant files with provenance.
        md_path = tasks_root / task / "audit" / "mutants"
        disk_entries = []
        if md_path.is_dir():
            for f in sorted(md_path.glob("*.lean")):
                disk_entries.append({
                    "file": f.name,
                    "path": relpath(f, repo),
                    "size": f.stat().st_size,
                    "sha256": sha256_file(f),
                    "independent": f.name.startswith("indep_"),
                })
        disk_total = len(disk_entries)
        disk_indep = sum(1 for e in disk_entries if e["independent"])
        disk_impl = disk_total - disk_indep

        scan = disk_scan.get(task, {"total": 0, "independent": 0, "implementer": 0})
        if (scan["total"], scan["independent"], scan["implementer"]) != \
                (disk_total, disk_indep, disk_impl):
            disk_scan_mismatches.append({"task_id": task, "scan": scan})
        if (raw.get("mutant_files", 0), raw.get("indep_files", 0)) != \
                (disk_impl, disk_indep):
            disk_scan_mismatches.append({
                "task_id": task, "source": "audit_stats_columns",
                "audit_stats": [raw.get("mutant_files", 0), raw.get("indep_files", 0)],
                "independent_scan": [disk_impl, disk_indep],
            })

        # Latest G4 audit entry enrichment.
        audit_entry = latest_g4.get(task, {})
        log_mutants = audit_entry.get("mutants", []) if audit_entry else []
        log_by_file = {}
        for m in log_mutants:
            fname = Path(str(m.get("file", ""))).name
            log_by_file[fname] = m
        disk_file_names = [e["file"] for e in disk_entries]
        log_file_names = sorted(f for f in log_by_file if f)
        unlogged_on_disk = sorted(set(disk_file_names) - set(log_file_names))
        logged_not_on_disk = sorted(set(log_file_names) - set(disk_file_names))
        author_counts = Counter(
            (m.get("author") if m.get("author") is not None else "<missing>")
            for m in log_mutants)
        log_mutant_entries = []
        for m in log_mutants:
            log_mutant_entries.append({
                "file": Path(str(m.get("file", ""))).name,
                "author": m.get("author"),
                "killed": m.get("killed"),
                "exit_code": m.get("exit_code"),
                "wall_s": m.get("wall_s"),
                "outcome": classify_mutant_outcome(m),
            })
        mutant_outcome_counts = Counter(
            e["outcome"] for e in log_mutant_entries)
        mutant_outcomes = {
            k: mutant_outcome_counts.get(k, 0)
            for k in ("killed", "survived", "timeout", "skipped", "unknown")
        }
        if audit_entry:
            audit_state = ("audited_pass" if audit_entry.get("pass") is True
                           else "audited_fail")
        else:
            audit_state = "missing_audit"

        # Add log status to each on-disk mutant entry (for benchmark evaluation).
        for e in disk_entries:
            lm = log_by_file.get(e["file"])
            if lm is None:
                e["logged_in_g4"] = False
                e["logged_killed"] = None
                e["logged_author"] = None
            else:
                e["logged_in_g4"] = True
                e["logged_killed"] = lm.get("killed")
                e["logged_author"] = lm.get("author")

        # Crosscheck script provenance.
        cc_kind = raw.get("crosscheck") or ""
        cc_path = None
        cc_info = None
        if cc_kind == "task-local":
            cc_path = tasks_root / task / "audit" / "crosscheck.py"
        elif cc_kind == "shared":
            cc_path = repo / "scripts/crosscheck" / f"{task}.py"
        if cc_path is not None:
            if cc_path.is_file():
                cc_info = {
                    "kind": cc_kind,
                    "present": True,
                    "path": relpath(cc_path, repo),
                    "size": cc_path.stat().st_size,
                    "sha256": sha256_file(cc_path),
                    "checks": raw.get("crosscheck_checks"),
                    "pass": raw.get("crosscheck_pass"),
                    "assertions": raw.get("crosscheck_checks") or 0,
                }
            else:
                missing_provenance_files.append(relpath(cc_path, repo))
                cc_info = {"kind": cc_kind, "present": False,
                           "path": relpath(cc_path, repo)}
        else:
            cc_info = {"kind": None, "present": False, "path": None,
                       "sha256": None, "checks": None, "pass": None,
                       "assertions": 0}

        logged_total = raw.get("mutants_total", 0)
        logged_killed = raw.get("mutants_killed", 0)
        logged_indep = raw.get("indep_total", 0)
        logged_indep_killed = raw.get("indep_killed", 0)
        delta_total = logged_total - (disk_impl + disk_indep)
        delta_indep = logged_indep - disk_indep

        row = {
            "task_id": task,
            "title": contract.get("title") or claim.get("title", ""),
            "status": raw.get("status", ""),
            "novelty": raw.get("novelty", "") or contract.get("novelty_status", ""),
            "module": claim.get("module"),
            "theorem": claim.get("theorem"),
            "paper": claim.get("paper"),
            "issue": claim.get("issue"),
            "registry_target": claim.get("registry_target"),
            "contract": contract_info,
            "logged": {
                "audited": bool(raw.get("audited")),
                "mutants_total": logged_total,
                "mutants_killed": logged_killed,
                "mutants_survivors": logged_total - logged_killed,
                "independent_mutants_total": logged_indep,
                "independent_mutants_killed": logged_indep_killed,
                "independent_mutants_survivors": logged_indep - logged_indep_killed,
                "mutation_kill_rate": rate(logged_killed, logged_total),
                "independent_kill_rate": rate(logged_indep_killed, logged_indep),
                "log_mutant_entries": len(log_mutants),
                "log_author_counts": {k: author_counts[k] for k in sorted(author_counts)},
                "log_file_count": len(log_file_names),
                "mutant_outcomes": mutant_outcomes,
                "mutant_entries": log_mutant_entries,
            },
            "on_disk": {
                "implementer_files": disk_impl,
                "independent_files": disk_indep,
                "total_files": disk_total,
                "mutants": disk_entries,
                "unlogged_on_disk_files": unlogged_on_disk,
                "logged_not_on_disk_files": logged_not_on_disk,
            },
            "crosscheck": cc_info,
            "vacuity": {
                "seconds": raw.get("vacuity_s"),
                "ok": audit_entry.get("vacuity_ok") if audit_entry else None,
            },
            "mutation_adequacy": {
                "audited": bool(raw.get("audited")),
                "audit_state": audit_state,
                "all_logged_mutants_killed": (
                    logged_total > 0 and logged_killed == logged_total),
                "all_logged_independent_killed": (
                    logged_indep > 0 and logged_indep_killed == logged_indep
                ) if logged_indep > 0 else None,
                "has_independent_mutants": disk_indep > 0 or logged_indep > 0,
                "has_crosscheck": bool(cc_kind),
                "crosscheck_pass": raw.get("crosscheck_pass"),
                "vacuity_ok": audit_entry.get("vacuity_ok") if audit_entry else None,
                "non_kill_outcomes": sum(
                    mutant_outcomes[k] for k in ("survived", "timeout", "skipped", "unknown")),
                "counted_as_success": bool(
                    audit_state == "audited_pass"
                    and logged_total > 0
                    and logged_killed == logged_total
                    and sum(mutant_outcomes[k] for k in
                            ("survived", "timeout", "skipped", "unknown")) == 0
                    and (not cc_kind or raw.get("crosscheck_pass") is True)),
            },
            "provenance": {
                "contract": contract_info,
                "module": module_info,
                "claim": claim_info,
                "audit_log": audit_info,
            },
            "claims": {
                "status": claim.get("status"),
                "novelty": claim.get("novelty"),
                "issue": claim.get("issue"),
                "paper": claim.get("paper"),
                "registry_target": claim.get("registry_target"),
            },
            "discrepancy": {
                "total_logged_minus_disk": delta_total,
                "independent_logged_minus_disk": delta_indep,
                "has_difference": bool(delta_total or delta_indep),
            },
        }
        per_task.append(row)

    # --- summary sections derived from raw audit_stats + rows ---
    derived = {
        "tasks": len(per_task),
        "audited": sum(1 for r in per_task if r["logged"]["audited"]),
        "merged": sum(1 for r in per_task if r["status"] == "merged"),
        "killed": sum(1 for r in per_task if r["status"] == "killed"),
        "mutants": sum(r["logged"]["mutants_total"] for r in per_task),
        "mutants_killed": sum(r["logged"]["mutants_killed"] for r in per_task),
        "indep_mutants": sum(r["logged"]["independent_mutants_total"] for r in per_task),
        "indep_killed": sum(r["logged"]["independent_mutants_killed"] for r in per_task),
        "with_crosscheck": sum(1 for r in per_task if r["crosscheck"]["present"]),
        "crosscheck_assertions": sum(r["crosscheck"]["assertions"] for r in per_task),
        "vacuity_seconds": round(sum((r["vacuity"]["seconds"] or 0) for r in per_task), 1),
    }
    summary_match = {k: (raw_summary.get(k) == derived.get(k)) for k in derived}

    on_disk_totals = {
        "total_files": sum(r["on_disk"]["total_files"] for r in per_task),
        "implementer_files": sum(r["on_disk"]["implementer_files"] for r in per_task),
        "independent_files": sum(r["on_disk"]["independent_files"] for r in per_task),
    }
    logged_vs_disk = {
        "logged_total_mutants": raw_summary.get("mutants"),
        "logged_independent_mutants": raw_summary.get("indep_mutants"),
        "on_disk_total_files": on_disk_totals["total_files"],
        "on_disk_implementer_files": on_disk_totals["implementer_files"],
        "on_disk_independent_files": on_disk_totals["independent_files"],
        "delta_total_logged_minus_disk": (
            (raw_summary.get("mutants", 0) or 0) - on_disk_totals["total_files"]),
        "delta_independent_logged_minus_disk": (
            (raw_summary.get("indep_mutants", 0) or 0) - on_disk_totals["independent_files"]),
    }
    discrepancies = []
    for r in per_task:
        if r["discrepancy"]["has_difference"]:
            discrepancies.append({
                "task_id": r["task_id"],
                "logged": {
                    "mutants_total": r["logged"]["mutants_total"],
                    "independent_mutants_total": r["logged"]["independent_mutants_total"],
                    "log_mutant_entries": r["logged"]["log_mutant_entries"],
                    "log_author_counts": r["logged"]["log_author_counts"],
                },
                "on_disk": {
                    "implementer_files": r["on_disk"]["implementer_files"],
                    "independent_files": r["on_disk"]["independent_files"],
                    "total_files": r["on_disk"]["total_files"],
                    "unlogged_on_disk_files": r["on_disk"]["unlogged_on_disk_files"],
                    "logged_not_on_disk_files": r["on_disk"]["logged_not_on_disk_files"],
                },
                "delta": r["discrepancy"],
            })

    claims_status = Counter(r.get("status") for r in claims_records)
    claims_novelty = Counter(r.get("novelty") for r in claims_records)
    cc_kinds = Counter((r["crosscheck"]["kind"] or "none") for r in per_task)
    cc_pass = Counter(
        "none" if not r["crosscheck"]["present"]
        else ("pass" if r["crosscheck"]["pass"] is True
              else ("fail" if r["crosscheck"]["pass"] is False else "unknown"))
        for r in per_task)

    # --- outcome classification: missing audit / timeout / skip / unparsed ---
    audit_states = Counter(r["mutation_adequacy"]["audit_state"] for r in per_task)
    mutant_outcomes = Counter()
    for r in per_task:
        for k, v in r["logged"]["mutant_outcomes"].items():
            mutant_outcomes[k] += v
    logged_entries_total = sum(r["logged"]["log_mutant_entries"] for r in per_task)
    missing_audit_tasks = sorted(
        r["task_id"] for r in per_task
        if r["mutation_adequacy"]["audit_state"] == "missing_audit")
    audited_fail_tasks = sorted(
        r["task_id"] for r in per_task
        if r["mutation_adequacy"]["audit_state"] == "audited_fail")
    success_tasks = sorted(
        r["task_id"] for r in per_task
        if r["mutation_adequacy"]["counted_as_success"])
    non_success_tasks = []
    for r in per_task:
        if r["mutation_adequacy"]["counted_as_success"]:
            continue
        reasons = []
        if r["mutation_adequacy"]["audit_state"] == "missing_audit":
            reasons.append("missing_audit")
        if r["mutation_adequacy"]["audit_state"] == "audited_fail":
            reasons.append("audited_fail")
        if r["mutation_adequacy"]["audit_state"] == "audited_pass":
            if r["logged"]["mutants_total"] == 0:
                reasons.append("no_mutants")
            if r["logged"]["mutants_killed"] != r["logged"]["mutants_total"]:
                reasons.append("surviving_mutant")
            mo = r["logged"]["mutant_outcomes"]
            for k in ("timeout", "skipped", "unknown"):
                if mo.get(k, 0):
                    reasons.append(k)
            if r["crosscheck"]["present"] and r["crosscheck"]["pass"] is not True:
                reasons.append("crosscheck_not_pass")
        non_success_tasks.append({"task_id": r["task_id"], "reasons": reasons})
    outcome_section = {
        "success_counting_rule": (
            "counted_as_success requires audit_state=audited_pass, logged mutants_total>0, "
            "mutants_killed==mutants_total, zero survived/timeout/skipped/unknown log "
            "entries, and (if crosscheck exists) crosscheck_pass is True. "
            "missing_audit, audited_fail, timeout, skipped, survivors and unparsed are "
            "classified separately and never counted as success."),
        "audit_states": {k: audit_states.get(k, 0)
                         for k in ("audited_pass", "audited_fail", "missing_audit")},
        "missing_audit_tasks": missing_audit_tasks,
        "audited_fail_tasks": audited_fail_tasks,
        "mutant_outcomes": {k: mutant_outcomes.get(k, 0)
                            for k in ("killed", "survived", "timeout", "skipped", "unknown")},
        "logged_mutant_entries_total": logged_entries_total,
        "logged_mutants_total_from_audit_stats": raw_summary.get("mutants"),
        "logged_mutants_killed_from_audit_stats": raw_summary.get("mutants_killed"),
        "entry_count_matches_audit_stats_total": (
            logged_entries_total == raw_summary.get("mutants")),
        "killed_outcome_matches_audit_stats_killed": (
            mutant_outcomes.get("killed", 0) == raw_summary.get("mutants_killed")),
        "crosscheck_outcomes": {k: cc_pass.get(k, 0)
                                for k in ("pass", "fail", "unknown", "none")},
        "unparsed": {
            "audit_stats_json_unparseable": audit_doc is None,
            "audit_stats_json_exit_code": aj_rc,
            "failed_task_rows": len(non_success_tasks),
        },
        "success_tasks_count": len(success_tasks),
        "success_tasks": success_tasks,
        "non_success_tasks_count": len(non_success_tasks),
        "non_success_tasks": non_success_tasks,
    }

    # --- core input provenance (checked as a control) ---
    core_paths = [
        "scripts/audit_stats.py",
        "scripts/claims.py",
        "research/logs/proof_log.jsonl",
        "research/memory/claims.jsonl",
        "mine_registry.json",
        "scripts/crosscheck/_common.py",
    ]
    core_provenance = []
    missing_core_inputs = []
    for rel in core_paths:
        p = repo / rel
        if p.is_file():
            core_provenance.append({
                "path": rel, "size": p.stat().st_size, "sha256": sha256_file(p)})
        else:
            missing_core_inputs.append(rel)

    # --- controls / failures ---
    controls = {
        "core_inputs_present": {
            "pass": len(missing_core_inputs) == 0,
            "missing": missing_core_inputs,
        },
        "audit_stats_check_pass": {
            "pass": ac_rc == 0,
            "command": "python3 scripts/audit_stats.py --check",
            "exit_code": ac_rc,
        },
        "claims_check_pass": {
            "pass": cc_rc == 0,
            "command": "python3 scripts/claims.py check",
            "exit_code": cc_rc,
        },
        "audit_stats_json_parse": {
            "pass": audit_doc is not None and aj_rc == 0,
            "command": "python3 scripts/audit_stats.py --json",
            "exit_code": aj_rc,
            "stdout_sha256": audit_json_sha,
        },
        "summary_reconciliation": {
            "pass": all(summary_match.values()),
            "detail": summary_match,
        },
        "task_set_reconciliation": {
            "pass": (
                set(r["task_id"] for r in per_task) == set(claims_by_id) ==
                set(p.parent.name for p in tasks_root.glob("*/contract.json"))
            ),
            "audit_rows": len(per_task),
            "claims": len(claims_by_id),
            "contracts": len(list(tasks_root.glob("*/contract.json"))),
        },
        "disk_scan_matches_audit_stats_disk_columns": {
            "pass": len(disk_scan_mismatches) == 0,
            "mismatches": disk_scan_mismatches,
            "scanned_total_files": sum(v["total"] for v in disk_scan.values()),
            "scanned_independent_files": sum(v["independent"] for v in disk_scan.values()),
        },
        "provenance_files_present": {
            "pass": len(missing_provenance_files) == 0,
            "missing": missing_provenance_files,
        },
        "merged_claims_all_audited": {
            "pass": all(r["logged"]["audited"] for r in per_task
                        if r["status"] == "merged"),
            "merged_without_audit": [
                r["task_id"] for r in per_task
                if r["status"] == "merged" and not r["logged"]["audited"]
            ],
        },
        "logged_mutant_entries_reconcile": {
            "pass": bool(
                outcome_section["entry_count_matches_audit_stats_total"] and
                outcome_section["killed_outcome_matches_audit_stats_killed"]),
            "logged_entries_total": logged_entries_total,
            "audit_stats_mutants_total": raw_summary.get("mutants"),
            "killed_entries": mutant_outcomes.get("killed", 0),
            "audit_stats_mutants_killed": raw_summary.get("mutants_killed"),
        },
        "outcomes_never_count_non_success_as_success": {
            "pass": bool(
                set(success_tasks).isdisjoint(set(missing_audit_tasks)) and
                set(success_tasks).isdisjoint(set(audited_fail_tasks)) and
                all(r["mutation_adequacy"]["audit_state"] == "audited_pass"
                    for r in per_task if r["mutation_adequacy"]["counted_as_success"]) and
                all(r["logged"]["mutant_outcomes"]["timeout"] == 0 and
                    r["logged"]["mutant_outcomes"]["skipped"] == 0 and
                    r["logged"]["mutant_outcomes"]["survived"] == 0 and
                    r["logged"]["mutant_outcomes"]["unknown"] == 0
                    for r in per_task if r["mutation_adequacy"]["counted_as_success"])
            ),
            "success_tasks_count": len(success_tasks),
            "missing_audit_tasks": missing_audit_tasks,
            "audited_fail_tasks": audited_fail_tasks,
        },
    }
    for name, c in controls.items():
        if not c["pass"]:
            failures.append(f"control_failed:{name}")
    if failures:
        # preserve order / unique
        failures = list(dict.fromkeys(failures))

    script_path = Path(__file__).resolve()
    payload = {
        "meta": {
            "probe_id": "silicamine-bench",
            "source_of_truth": "scripts/audit_stats.py --json",
            "seed": 0,
            "seed_hex": "0x0",
            "seed_usage": "none; deterministic census/aggregation, fixed placeholder seed 0",
            "script_path": script_path.name,
            "script_sha256": sha256_file(script_path),
            "audit_stats_json_sha256": audit_json_sha,
            "tool_versions": {
                "python": platform.python_version(),
                "implementation": platform.python_implementation(),
                "platform": platform.platform(),
            },
            "core_inputs": core_provenance,
        },
        "config": {
            "scope": "aggregate existing G4 audit/claims/contracts/mutant files and crosscheck metadata; no Lean or audit re-execution",
            "source_of_truth": "scripts/audit_stats.py --json",
            "sampling": "census of all tasks present in audit_stats rows/claims/contracts",
            "logged_vs_on_disk_policy": (
                "logged counts are copied from audit_stats --json (G4 proof_log); "
                "on-disk counts are *.lean files under research/tasks/*/audit/mutants; "
                "they are reported separately and differences are listed in discrepancies"),
            "determinism": "no timestamps/randomness; JSON sorted by task_id and keys",
        },
        "source_audit_stats": {
            "command": "python3 scripts/audit_stats.py --json",
            "exit_code": aj_rc,
            "raw_json_path": "audit_stats.json",
            "raw_json_sha256": audit_json_sha,
            "summary": raw_summary,
            "tasks_count": len(raw_rows),
        },
        "summary": {
            "audit_stats_summary": raw_summary,
            "derived_from_task_rows": derived,
            "summary_reconciliation": summary_match,
            "logged_vs_on_disk": logged_vs_disk,
            "on_disk": on_disk_totals,
            "claims": {
                "total": len(claims_records),
                "by_status": {k: claims_status[k] for k in sorted(claims_status)},
                "by_novelty": {str(k): claims_novelty[k]
                               for k in sorted(claims_novelty, key=lambda x: str(x))},
            },
            "crosscheck_kinds": {k: cc_kinds[k] for k in sorted(cc_kinds)},
            "crosscheck_pass": {k: cc_pass[k] for k in sorted(cc_pass)},
            "outcomes": outcome_section,
        },
        "metric_definitions": {
            "logged_mutants_total": "mutants_total from scripts/audit_stats.py --json (latest G4 proof_log entry per task)",
            "logged_mutants_killed": "mutants_killed from scripts/audit_stats.py --json",
            "logged_independent_mutants_total": "indep_total from scripts/audit_stats.py --json",
            "logged_independent_mutants_killed": "indep_killed from scripts/audit_stats.py --json",
            "on_disk_total_files": "count of *.lean under research/tasks/<task>/audit/mutants",
            "on_disk_independent_files": "on-disk *.lean whose filename starts with indep_",
            "on_disk_implementer_files": "on-disk *.lean not starting with indep_",
            "mutation_kill_rate": "logged mutants_killed / logged mutants_total (null if total=0)",
            "independent_kill_rate": "logged independent_mutants_killed / logged independent_mutants_total (null if total=0)",
            "all_logged_mutants_killed": "true iff logged mutants_total > 0 and mutants_killed == mutants_total",
            "all_logged_independent_killed": "true iff logged independent total > 0 and killed == total; null when no independent mutants",
            "has_crosscheck": "true iff audit_stats crosscheck column is task-local or shared",
            "crosscheck_assertions": "crosscheck_checks from audit_stats --json",
            "crosscheck_pass": "crosscheck_pass from audit_stats --json",
            "vacuity_seconds": "vacuity_s from audit_stats --json; vacuity ok from latest G4 proof_log entry",
            "logged_vs_on_disk_discrepancy": "task differs if logged_total != on_disk_total_files or logged_independent != on_disk_independent_files; both values are retained without log rewriting",
            "audit_state": "audited_pass if latest G4 proof_log entry exists and pass is True; audited_fail if exists and not True; missing_audit if no G4 entry exists",
            "mutant_outcome": "per logged mutant entry: timeout if timeout/timed_out flag, skipped if skipped/skip flag, killed if killed is True, survived if killed is False, else unknown; missing/timeout/skip/unknown never counted as success",
            "counted_as_success": "true iff audit_state=audited_pass, logged mutants_total>0, mutants_killed==mutants_total, zero survived/timeout/skipped/unknown entries, and crosscheck (if present) pass is True",
            "unparsed": "audit_stats --json non-zero exit or JSON parse failure is recorded in controls/failures and never treated as success",
        },
        "benchmark_outputs": {
            "schema": "silicamine-bench-v1",
            "manifest": "benchmark.json",
            "jsonl": "benchmark.jsonl",
            "cases_count": len(per_task),
        },
        "discrepancies": discrepancies,
        "per_task": per_task,
        "controls": controls,
        "regression_checks": {
            "audit_stats_check": {
                "command": "python3 scripts/audit_stats.py --check",
                "exit_code": ac_rc,
                "log": "audit_stats_check.log",
                "stdout_tail": ac_out.splitlines()[-1] if ac_out.splitlines() else "",
            },
            "claims_check": {
                "command": "python3 scripts/claims.py check",
                "exit_code": cc_rc,
                "log": "claims_check.log",
                "stdout_tail": cc_out.splitlines()[-1] if cc_out.splitlines() else "",
            },
        },
        "failures": failures,
    }
    (out_dir / "results.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    # --- benchmark manifest / jsonl for later LLM/agent evaluation ---
    cases = []
    for r in per_task:
        cases.append({
            "schema": "silicamine-bench-case-v1",
            "case_id": r["task_id"],
            "task_id": r["task_id"],
            "title": r["title"],
            "status": r["status"],
            "novelty": r["novelty"],
            "module": r["module"],
            "theorem": r["theorem"],
            "paper": r["paper"],
            "issue": r["issue"],
            "registry_target": r["registry_target"],
            "contract_path": (r["contract"] or {}).get("path"),
            "contract_sha256": (r["contract"] or {}).get("sha256"),
            "logged": r["logged"],
            "on_disk": {
                "implementer_files": r["on_disk"]["implementer_files"],
                "independent_files": r["on_disk"]["independent_files"],
                "total_files": r["on_disk"]["total_files"],
            },
            "mutants": r["on_disk"]["mutants"],
            "crosscheck": r["crosscheck"],
            "vacuity": r["vacuity"],
            "mutation_adequacy": r["mutation_adequacy"],
            "discrepancy": r["discrepancy"],
            "provenance": r["provenance"],
        })
    bench = {
        "schema": "silicamine-bench-v1",
        "probe_id": "silicamine-bench",
        "source_of_truth": "scripts/audit_stats.py --json",
        "source_audit_stats_sha256": audit_json_sha,
        "seed": 0,
        "seed_note": "deterministic census; seed is a fixed placeholder",
        "cases_count": len(cases),
        "cases": cases,
    }
    (out_dir / "benchmark.json").write_text(
        json.dumps(bench, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    (out_dir / "benchmark.jsonl").write_text(
        "\n".join(json.dumps(c, ensure_ascii=False) for c in cases) + "\n",
        encoding="utf-8")

    print(json.dumps({
        "out_dir": str(out_dir),
        "tasks": len(per_task),
        "audit_stats_summary": raw_summary,
        "logged_vs_on_disk": logged_vs_disk,
        "discrepancies": len(discrepancies),
        "controls": {k: v["pass"] for k, v in controls.items()},
        "failures": failures,
    }, indent=2, ensure_ascii=False))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
