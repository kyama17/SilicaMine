#!/usr/bin/env python3
"""Summarise the adversarial-audit record for the meta paper (paper 4).

Reads, for every task:

* `research/logs/proof_log.jsonl` — the latest G4 entry (vacuity, mutants,
  independent mutants, cross-check);
* `research/memory/claims.jsonl` — the claim status (merged / killed / ...);
* the task directory — mutant files, cross-check scripts, decide tables.

and prints a table plus a JSON summary.  The point is that the numbers in the
meta paper are *derived* from the logs, not typed by hand.

Usage:
    python3 scripts/audit_stats.py            # markdown table
    python3 scripts/audit_stats.py --json     # machine-readable
    python3 scripts/audit_stats.py --check    # exit 1 if a merged claim has no audit
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LOG = ROOT / "research/logs/proof_log.jsonl"
CLAIMS = ROOT / "research/memory/claims.jsonl"
TASKS = ROOT / "research/tasks"


def read_jsonl(path: Path) -> list[dict]:
    if not path.exists():
        return []
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line:
            out.append(json.loads(line))
    return out


def latest_audits() -> dict[str, dict]:
    out: dict[str, dict] = {}
    for entry in read_jsonl(LOG):
        if entry.get("phase") == "G4_adversarial_audit":
            out[entry["task_id"]] = entry
    return out


def mutant_files(task: str) -> tuple[int, int]:
    """(implementer mutants, independent mutants) in the task's audit dir."""
    d = TASKS / task / "audit" / "mutants"
    if not d.exists():
        return 0, 0
    files = list(d.glob("*.lean"))
    indep = [f for f in files if f.name.startswith("indep_")]
    return len(files) - len(indep), len(indep)


def crosscheck(task: str) -> str:
    local = TASKS / task / "audit" / "crosscheck.py"
    shared = ROOT / "scripts" / "crosscheck" / f"{task}.py"
    if local.exists():
        return "task-local"
    if shared.exists():
        return "shared"
    return ""


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)

    audits = latest_audits()
    claims = {c["id"]: c for c in read_jsonl(CLAIMS)}

    rows = []
    for task in sorted(set(audits) | set(claims)):
        a = audits.get(task, {})
        c = claims.get(task, {})
        impl, indep = mutant_files(task)
        cc = crosscheck(task)
        rows.append({
            "task": task,
            "status": c.get("status", ""),
            "novelty": c.get("novelty", ""),
            "audited": bool(a),
            "vacuity_s": a.get("vacuity_wall_s"),
            "mutants_total": a.get("mutants_total", 0),
            "mutants_killed": a.get("mutants_killed", 0),
            "indep_total": a.get("independent_mutants_total", 0),
            "indep_killed": a.get("independent_mutants_killed", 0),
            "crosscheck": cc,
            "crosscheck_checks": (a.get("crosscheck") or {}).get("checks"),
            "crosscheck_pass": (a.get("crosscheck") or {}).get("pass"),
            "mutant_files": impl,
            "indep_files": indep,
        })

    summary = {
        "tasks": len(rows),
        "audited": sum(1 for r in rows if r["audited"]),
        "merged": sum(1 for r in rows if r["status"] == "merged"),
        "killed": sum(1 for r in rows if r["status"] == "killed"),
        "mutants": sum(r["mutants_total"] for r in rows),
        "mutants_killed": sum(r["mutants_killed"] for r in rows),
        "indep_mutants": sum(r["indep_total"] for r in rows),
        "indep_killed": sum(r["indep_killed"] for r in rows),
        "with_crosscheck": sum(1 for r in rows if r["crosscheck"]),
        "crosscheck_assertions": sum(r["crosscheck_checks"] or 0 for r in rows),
        "vacuity_seconds": round(sum(r["vacuity_s"] or 0 for r in rows), 1),
    }

    if args.json:
        print(json.dumps({"summary": summary, "tasks": rows}, indent=2, ensure_ascii=False))
    else:
        print("| task | status | mutants | indep | vacuity s | cross-check | assertions |")
        print("| --- | --- | ---: | ---: | ---: | --- | ---: |")
        for r in rows:
            print(f"| `{r['task']}` | {r['status'] or '-'} | "
                  f"{r['mutants_killed']}/{r['mutants_total']} | "
                  f"{r['indep_killed']}/{r['indep_total']} | "
                  f"{r['vacuity_s'] if r['vacuity_s'] is not None else '-'} | "
                  f"{r['crosscheck'] or '-'} | "
                  f"{r['crosscheck_checks'] if r['crosscheck_checks'] is not None else '-'} |")
        print()
        print(f"{summary['audited']} audited tasks of {summary['tasks']}; "
              f"{summary['mutants_killed']}/{summary['mutants']} mutants killed "
              f"({summary['indep_killed']}/{summary['indep_mutants']} independent); "
              f"{summary['with_crosscheck']} cross-checks, "
              f"{summary['crosscheck_assertions']} assertions; "
              f"{summary['merged']} merged, {summary['killed']} killed; "
              f"{summary['vacuity_seconds']} s of vacuity time.")

    if args.check:
        missing = [r["task"] for r in rows
                   if r["status"] == "merged" and not r["audited"]]
        for t in missing:
            print(f"merged claim without a G4 audit: {t}", file=sys.stderr)
        if missing:
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
