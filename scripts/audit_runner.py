#!/usr/bin/env python3
"""Adversarial Audit Runner (Phase 4 / Gate G4) for SilicaMine tasks.

Runs:
  1. Contract lint (forbidden vacuous patterns, required fields, frozen file existence)
  2. Vacuity witness check (audit/vacuity.lean MUST pass `lake env lean`)
  3. Mutation adequacy check (audit/mutants/*.lean MUST FAIL `lake env lean`)
  4. Independent Verifier cross-check (audit/crosscheck.py or
     scripts/crosscheck/<task_id>.py), a contract-derived second implementation
     in exact arithmetic that must pass
  5. Telemetry logging to research/logs/proof_log.jsonl

Mutant authorship: files named `indep_*.lean` are written at Stage 4 by a
reviewer who has only the contract, not the Miner's proof.  They are counted
separately so that a task can require at least one (`--require-independent-mutants`).
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent.parent
LOG_PATH = ROOT_DIR / "research" / "logs" / "proof_log.jsonl"

REQUIRED_CONTRACT_KEYS = ["task_id", "title", "nl_spec", "formal", "acceptance", "budget"]
FORBIDDEN_STMT_PATTERNS = [r"\bTrue\b", r"\bFalse\b", r"\bsorry\b", r"\badmit\b", r"\bby\s+trivial\b"]


def lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def run_lean(path: Path) -> tuple[int, float, str]:
    t0 = time.monotonic()
    proc = subprocess.run(
        ["lake", "env", "lean", str(path)],
        cwd=str(ROOT_DIR),
        env=lean_env(),
        capture_output=True,
        text=True,
    )
    dt_s = round(time.monotonic() - t0, 2)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode, dt_s, out


def lint_contract(contract_path: Path) -> list[str]:
    if not contract_path.exists():
        return [f"missing contract file: {contract_path}"]
    c = json.loads(contract_path.read_text(encoding="utf-8"))
    errs = [f"missing key: {k}" for k in REQUIRED_CONTRACT_KEYS if k not in c]
    if len(str(c.get("nl_spec", "")).strip()) < 30:
        errs.append("nl_spec too short (< 30 chars)")
    formal = c.get("formal", {})
    stmt = str(formal.get("statement", ""))
    thm = str(formal.get("theorem", ""))
    if thm and thm not in stmt:
        errs.append(f"formal.theorem '{thm}' not found in formal.statement")
    for pat in FORBIDDEN_STMT_PATTERNS:
        if re.search(pat, stmt):
            errs.append(f"forbidden vacuous pattern in statement: {pat}")
    return errs


def find_crosscheck(task_dir: Path, task_id: str) -> Path | None:
    """Task-local `audit/crosscheck.py` wins over the shared copy."""
    local = task_dir / "audit" / "crosscheck.py"
    if local.exists():
        return local
    shared = ROOT_DIR / "scripts" / "crosscheck" / f"{task_id}.py"
    if shared.exists():
        return shared
    return None


def run_crosscheck(script: Path) -> dict[str, Any]:
    try:
        proc = subprocess.run(
            [sys.executable, str(script)],
            cwd=str(ROOT_DIR),
            capture_output=True,
            text=True,
            timeout=300,
        )
    except subprocess.TimeoutExpired:
        return {
            "ran": True, "pass": False, "exit_code": None, "checks": 0,
            "failures": ["crosscheck timed out after 300 s"],
            "script": str(script.relative_to(ROOT_DIR)) if script.is_relative_to(ROOT_DIR) else str(script),
            "discrepancy_class": [],
        }
    lines = (proc.stdout or "").strip().splitlines()
    report: dict[str, Any] | None = None
    if lines:
        try:
            report = json.loads(lines[-1])
        except json.JSONDecodeError:
            report = None
    return {
        "ran": True,
        "pass": proc.returncode == 0 and bool(report and report.get("pass")),
        "exit_code": proc.returncode,
        "checks": (report or {}).get("checks", 0),
        "failures": (report or {}).get("failures", ["no JSON report on stdout"])[:5],
        "script": str(script.relative_to(ROOT_DIR)) if script.is_relative_to(ROOT_DIR) else str(script),
        # Report-only passthrough.  Do NOT use this in crosscheck_ok / overall_pass:
        # audit_runner reads only checks/failures/pass when computing the gate.
        "discrepancy_class": list((report or {}).get("discrepancy_class", []) or []),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Phase 4 adversarial audit for a SilicaMine task")
    ap.add_argument("task_dir", help="Path to research/tasks/<task_id>")
    ap.add_argument("--no-log", action="store_true", help="Do not append to research/logs/proof_log.jsonl")
    ap.add_argument("--no-crosscheck", action="store_true",
                    help="Skip the Independent Verifier cross-check")
    ap.add_argument("--require-independent-mutants", type=int, default=0, metavar="N",
                    help="Require at least N `indep_*.lean` mutants written by the reviewer")
    args = ap.parse_args()

    task_dir = Path(args.task_dir).resolve()
    contract_path = task_dir / "contract.json"
    vacuity_path = task_dir / "audit" / "vacuity.lean"
    mutants_dir = task_dir / "audit" / "mutants"

    # 1. Contract lint
    contract_errs = lint_contract(contract_path)
    task_id = task_dir.name
    if contract_path.exists():
        task_id = json.loads(contract_path.read_text(encoding="utf-8")).get("task_id", task_id)

    # 2. Vacuity witness
    vacuity_ok = False
    vacuity_s = 0.0
    vacuity_msg = "missing audit/vacuity.lean"
    if vacuity_path.exists():
        rc, vacuity_s, vacuity_msg = run_lean(vacuity_path)
        vacuity_ok = rc == 0

    # 3. Mutants (each MUST FAIL Lean typecheck)
    mutant_results: list[dict[str, Any]] = []
    if mutants_dir.exists():
        for mpath in sorted(mutants_dir.glob("*.lean")):
            rc, ms, mout = run_lean(mpath)
            killed = rc != 0
            mutant_results.append(
                {
                    "file": mpath.name,
                    "author": "independent" if mpath.name.startswith("indep_") else "implementer",
                    "killed": killed,
                    "exit_code": rc,
                    "wall_s": ms,
                    "snippet": mout.splitlines()[0] if mout else "",
                }
            )

    killed_count = sum(1 for m in mutant_results if m["killed"])
    total_mutants = len(mutant_results)
    mutants_ok = total_mutants > 0 and killed_count == total_mutants
    indep_total = sum(1 for m in mutant_results if m["author"] == "independent")
    indep_killed = sum(1 for m in mutant_results
                       if m["author"] == "independent" and m["killed"])
    indep_ok = indep_killed >= args.require_independent_mutants

    # 4. Independent Verifier cross-check
    crosscheck: dict[str, Any] = {
        "ran": False, "pass": None, "exit_code": None,
        "checks": 0, "failures": [], "script": None,
        "discrepancy_class": [],
    }
    if not args.no_crosscheck:
        script = find_crosscheck(task_dir, task_id)
        if script is not None:
            crosscheck = run_crosscheck(script)
    crosscheck_ok = crosscheck["pass"] is not False

    overall_pass = ((not contract_errs) and vacuity_ok and mutants_ok
                    and crosscheck_ok and indep_ok)
    report = {
        "timestamp": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
        "task_id": task_id,
        "phase": "G4_adversarial_audit",
        "pass": overall_pass,
        "contract_errors": contract_errs,
        "vacuity_ok": vacuity_ok,
        "vacuity_wall_s": vacuity_s,
        "mutants_killed": killed_count,
        "mutants_total": total_mutants,
        "independent_mutants_killed": indep_killed,
        "independent_mutants_total": indep_total,
        "crosscheck": crosscheck,
        "mutants": mutant_results,
    }

    if not args.no_log:
        LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
        with LOG_PATH.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(report, ensure_ascii=False) + "\n")

    print(json.dumps(report, indent=2, ensure_ascii=False))
    if not overall_pass:
        print("FAIL: Gate G4 adversarial audit did not pass.", file=sys.stderr)
        if not crosscheck_ok:
            print(f"  crosscheck failed: {crosscheck['script']} "
                  f"{crosscheck['failures']}", file=sys.stderr)
        if not indep_ok:
            print(f"  required {args.require_independent_mutants} independent "
                  f"mutant(s), got {indep_killed}", file=sys.stderr)
        return 1
    extra = ""
    if crosscheck["ran"]:
        extra += f", crosscheck={crosscheck['checks']} checks"
    if indep_total:
        extra += f", indep mutants={indep_killed}/{indep_total}"
    print(f"PASS: Gate G4 audit passed for '{task_id}' "
          f"(vacuity=OK, mutants={killed_count}/{total_mutants} killed{extra}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
