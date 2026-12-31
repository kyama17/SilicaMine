#!/usr/bin/env python3
"""Single-entry runner for the fault-secure exploration probe.

Runs the unchanged #148 crosscheck regression, the deterministic fault
campaign, counterexample replay, report generation, and manifest creation.
Exit code is non-zero if any regression/control/check fails.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def find_repo(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    p = HERE
    for cand in [p, *p.parents]:
        if (cand / "scripts/crosscheck/prim-fifo-secure.py").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing "
        "scripts/crosscheck/prim-fifo-secure.py; pass --repo or set SILICAMINE_REPO")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rel(p: Path, repo: Path) -> str:
    try:
        return str(p.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(p.resolve())


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=HERE)
    args = ap.parse_args()
    repo = find_repo(args.repo)
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    log_lines: list[str] = []
    t_all = time.time()

    def log(msg: str = "") -> None:
        print(msg, flush=True)
        log_lines.append(msg)

    def run_step(name: str, cmd: list[str], cwd: Path):
        t0 = time.time()
        cp = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
        dt = time.time() - t0
        log(f"$ {' '.join(cmd)}")
        log(f"[{name}] exit={cp.returncode} wall={dt:.2f}s")
        if cp.stdout:
            log(cp.stdout.rstrip())
        if cp.stderr:
            log(cp.stderr.rstrip())
        (out_dir / f"{name}.log").write_text(
            cp.stdout + (("\n[stderr]\n" + cp.stderr) if cp.stderr else ""),
            encoding="utf-8")
        return cp, dt

    log(f"repo={repo}")
    log(f"out_dir={out_dir}")
    log(f"python={platform.python_version()} ({platform.python_implementation()})")
    log(f"seed=328 (0x148)")

    # 1) Existing frozen crosscheck regression (must stay PASS).
    cc_cmd = [sys.executable, str(repo / "scripts/crosscheck/prim-fifo-secure.py")]
    cc_cp, cc_dt = run_step("crosscheck_regression", cc_cmd, repo)
    cc_last = {}
    for line in reversed(cc_cp.stdout.splitlines()):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            try:
                cc_last = json.loads(line)
                break
            except json.JSONDecodeError:
                pass
    cc_pass = (cc_cp.returncode == 0 and cc_last.get("pass") is True)

    # 2) Fault campaign (writes results.json + fault_summary.csv).
    camp_cmd = [sys.executable, str(HERE / "fault_campaign.py"),
                "--repo", str(repo), "--out-dir", str(out_dir)]
    camp_cp, camp_dt = run_step("fault_campaign", camp_cmd, repo)

    # 3) Counterexample replay.
    replay_cmd = [sys.executable, str(HERE / "counterexamples_replay.py"),
                  "--results", str(out_dir / "results.json"),
                  "--out-dir", str(out_dir), "--repo", str(repo)]
    replay_cp, replay_dt = run_step("counterexamples_replay", replay_cmd, repo)

    # 4) Report generation from results.json.
    report_cmd = [sys.executable, str(HERE / "make_report.py"),
                  "--dir", str(out_dir)]
    report_cp, report_dt = run_step("report", report_cmd, repo)

    failures: list[str] = []
    results = {}
    if not cc_pass:
        failures.append("crosscheck_regression_failed")
    if camp_cp.returncode != 0:
        failures.append("fault_campaign_nonzero_exit")
    if replay_cp.returncode != 0:
        failures.append("counterexamples_replay_nonzero_exit")
    if report_cp.returncode != 0:
        failures.append("report_nonzero_exit")
    results_path = out_dir / "results.json"
    if results_path.is_file():
        results = json.loads(results_path.read_text(encoding="utf-8"))
        failures.extend(results.get("failures", []))
        for cname, c in results.get("controls", {}).items():
            if not c.get("pass"):
                failures.append(f"control_failed:{cname}")
    else:
        failures.append("missing_results_json")
    if not (out_dir / "REPORT.md").is_file():
        failures.append("missing_REPORT_md")
    if not (out_dir / "counterexamples.json").is_file():
        failures.append("missing_counterexamples_json")

    # 5) Manifest (deterministic: no timestamps/elapsed; wall time goes to run.log).
    input_paths = [
        repo / "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json",
        repo / "scripts/crosscheck/prim-fifo-secure.py",
    ]
    script_paths = sorted(HERE.glob("*.py"), key=lambda p: p.name)
    out_names = ["results.json", "fault_summary.csv", "counterexamples.json",
                 "counterexamples.md", "REPORT.md", "README.md"]
    outputs = []
    for name in out_names:
        p = out_dir / name
        if p.is_file():
            outputs.append({
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            })
    manifest = {
        "probe_id": "fault-secure",
        "issue_context": "T-013 non-Lean chip-verification exploration",
        "reproduce_command": "python3 research/explorations/fault-secure/run.py",
        "seed": 328,
        "seed_hex": "0x148",
        "tool_versions": {
            "python": platform.python_version(),
            "python_implementation": platform.python_implementation(),
            "python_executable": sys.executable,
            "platform": platform.platform(),
            "stdlib_only": True,
        },
        "inputs": [
            {
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            }
            for p in input_paths
        ],
        "scripts": [
            {
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            }
            for p in script_paths
        ],
        "outputs": outputs,
        "existing_check_regression": {
            "name": "prim-fifo-secure crosscheck",
            "command": "python3 scripts/crosscheck/prim-fifo-secure.py",
            "exit_code": cc_cp.returncode,
            "checks": cc_last.get("checks"),
            "failures": cc_last.get("failures"),
            "pass": cc_last.get("pass"),
            "log_file": "crosscheck_regression.log",
        },
        "determinism": {
            "fixed_seed": True,
            "timestamp_in_results": False,
            "absolute_repo_path_in_results": False,
            "expected": "results.json, fault_summary.csv, counterexamples.* and REPORT.md are byte-identical across reruns and checkout paths on the same Python/platform",
            "run_log": "run.log includes wall times and is not byte-stable",
            "manifest_note": "output paths are repo-relative for the default artifact directory; --out-dir outside the repo records that external path",
        },
        "non_claims": [
            "synthetic 2-state model sensitivity analysis only",
            "no physical fault completeness or security guarantee",
            "no real-chip / signoff verification",
            "no X/4-state, timing, combinational-cell, or multi-fault coverage",
            "not a publication or artifact metadata update",
        ],
    }
    (out_dir / "manifest.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=False) + "\n", encoding="utf-8")

    wall = time.time() - t_all
    exit_code = 0 if not failures else 1
    log("")
    log(f"summary: failures={failures}")
    log(f"total_wall_seconds={wall:.2f}")
    log(f"exit_code={exit_code}")
    (out_dir / "run.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
