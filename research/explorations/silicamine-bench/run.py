#!/usr/bin/env python3
"""Single-entry runner for the SilicaMineBench adequacy aggregation probe.

Runs the read-only aggregation builder (which also invokes existing
`audit_stats.py --check/--json` and `claims.py check`), renders REPORT.md, and
writes a deterministic manifest.json plus a wall-time run.log.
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
    for cand in [HERE, *HERE.parents]:
        if (cand / "scripts/audit_stats.py").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing scripts/audit_stats.py; "
        "pass --repo or set SILICAMINE_REPO")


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
    t_all = time.time()
    log_lines: list[str] = []

    def log(msg: str = "") -> None:
        print(msg, flush=True)
        log_lines.append(msg)

    def run_step(name: str, cmd: list[str]):
        t0 = time.time()
        cp = subprocess.run(cmd, cwd=str(repo), capture_output=True, text=True)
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
        return cp

    log(f"repo={repo}")
    log(f"out_dir={out_dir}")
    log(f"python={platform.python_version()} ({platform.python_implementation()})")
    log("seed=0 (deterministic census; fixed placeholder)")

    build_cp = run_step(
        "build_benchmark",
        [sys.executable, str(HERE / "build_benchmark.py"),
         "--repo", str(repo), "--out-dir", str(out_dir)])
    report_cp = run_step(
        "report",
        [sys.executable, str(HERE / "make_report.py"), "--dir", str(out_dir)])

    failures: list[str] = []
    results = {}
    results_path = out_dir / "results.json"
    if build_cp.returncode != 0:
        failures.append("build_benchmark_nonzero_exit")
    if report_cp.returncode != 0:
        failures.append("report_nonzero_exit")
    if results_path.is_file():
        results = json.loads(results_path.read_text(encoding="utf-8"))
        failures.extend(results.get("failures", []))
        for cname, c in results.get("controls", {}).items():
            if not c.get("pass"):
                failures.append(f"control_failed:{cname}")
    else:
        failures.append("missing_results_json")
    for req in ("benchmark.json", "benchmark.jsonl", "REPORT.md", "audit_stats.json"):
        if not (out_dir / req).is_file():
            failures.append(f"missing_{req.replace('.', '_')}")
    failures = list(dict.fromkeys(failures))

    # Collect input provenance from core inputs + per-task contract/mutants/crosscheck.
    input_map: dict[str, dict] = {}

    def add_input(relpath: str | None, sha: str | None, size: int | None):
        if not relpath:
            return
        p = Path(relpath)
        if not p.is_absolute():
            p = repo / p
        if p.is_file():
            r = rel(p, repo)
            input_map[r] = {
                "path": r, "size": p.stat().st_size, "sha256": sha256_file(p)}
        else:
            failures.append(f"missing_input:{relpath}")

    for e in (results.get("meta", {}).get("core_inputs") or []):
        add_input(e.get("path"), e.get("sha256"), e.get("size"))
    task_provenance = []
    for row in results.get("per_task", []):
        prov = row.get("provenance") or {}
        if row.get("contract"):
            add_input(row["contract"].get("path"),
                      row["contract"].get("sha256"),
                      row["contract"].get("size"))
        mod = prov.get("module") or {}
        if mod.get("exists"):
            add_input(mod.get("path"), mod.get("sha256"), mod.get("size"))
        cc = row.get("crosscheck") or {}
        if cc.get("present"):
            add_input(cc.get("path"), cc.get("sha256"), cc.get("size"))
        for m in (row.get("on_disk") or {}).get("mutants", []):
            add_input(m.get("path"), m.get("sha256"), m.get("size"))
        task_provenance.append({
            "task_id": row.get("task_id"),
            "contract": prov.get("contract"),
            "module": prov.get("module"),
            "claim": prov.get("claim"),
            "audit_log": prov.get("audit_log"),
            "mutant_files": [
                {"path": m.get("path"), "size": m.get("size"),
                 "sha256": m.get("sha256"), "independent": m.get("independent")}
                for m in (row.get("on_disk") or {}).get("mutants", [])
            ],
            "crosscheck": {
                "kind": cc.get("kind"), "present": cc.get("present"),
                "path": cc.get("path"), "size": cc.get("size"),
                "sha256": cc.get("sha256"),
            },
        })

    scripts = []
    for p in sorted(HERE.glob("*.py"), key=lambda x: x.name):
        scripts.append({
            "path": rel(p, repo),
            "size": p.stat().st_size,
            "sha256": sha256_file(p),
        })

    out_names = [
        "results.json", "benchmark.json", "benchmark.jsonl", "REPORT.md",
        "README.md", "audit_stats.json",
    ]
    outputs = []
    for name in out_names:
        p = out_dir / name
        if p.is_file():
            outputs.append({
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            })

    reg = results.get("regression_checks", {})
    controls = results.get("controls", {})
    manifest = {
        "probe_id": "silicamine-bench",
        "issue_context": "T-013 non-Lean chip-verification exploration (probe2)",
        "reproduce_command": "python3 research/explorations/silicamine-bench/run.py",
        "seed": 0,
        "seed_hex": "0x0",
        "seed_usage": "none; deterministic census/aggregation, seed is a fixed placeholder",
        "tool_versions": {
            "python": platform.python_version(),
            "python_implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "stdlib_only": True,
        },
        "inputs": [input_map[k] for k in sorted(input_map)],
        "task_provenance": task_provenance,
        "scripts": scripts,
        "outputs": outputs,
        "source_of_truth": {
            "command": "python3 scripts/audit_stats.py --json",
            "raw_json": "audit_stats.json",
            "raw_json_sha256": results.get("meta", {}).get("audit_stats_json_sha256"),
        },
        "existing_checks": {
            "audit_stats_check": {
                "command": "python3 scripts/audit_stats.py --check",
                "exit_code": (reg.get("audit_stats_check") or {}).get("exit_code"),
                "pass": (controls.get("audit_stats_check_pass") or {}).get("pass"),
                "log": "audit_stats_check.log",
            },
            "claims_check": {
                "command": "python3 scripts/claims.py check",
                "exit_code": (reg.get("claims_check") or {}).get("exit_code"),
                "pass": (controls.get("claims_check_pass") or {}).get("pass"),
                "log": "claims_check.log",
            },
        },
        "determinism": {
            "fixed_seed": True,
            "timestamp_in_results": False,
            "absolute_repo_path_in_results": False,
            "expected": "results.json, benchmark.json, benchmark.jsonl, REPORT.md and manifest.json are byte-identical across reruns and checkout paths on the same Python/platform",
            "run_log": "run.log and *.log are excluded because they record wall times/commands",
        },
        "non_claims": [
            "aggregation of existing recorded audit assets only; no new verification/audit/Lean execution",
            "logged and on-disk mutant counts are distinct; differences are reported, not reconciled by editing logs",
            "benchmark snapshot for later LLM/agent evaluation; no scored agent results here",
            "no physical/security guarantee, no publication or artifact metadata update",
        ],
    }
    (out_dir / "manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    wall = time.time() - t_all
    exit_code = 0 if not failures else 1
    log("")
    log(f"summary_failures={failures}")
    log(f"total_wall_seconds={wall:.2f}")
    log(f"exit_code={exit_code}")
    (out_dir / "run.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
