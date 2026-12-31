#!/usr/bin/env python3
"""Single-entry runner for the x-diff-fuzzing probe (T-013 probe4)."""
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
        if (cand / "rtl/sync_fifo.sv").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing rtl/sync_fifo.sv; "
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
    ap.add_argument("--iverilog-prefix", type=Path, default=None)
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
    log("seed=0x5EED2026 (fixed)")

    probe_cmd = [sys.executable, str(HERE / "xfuzz_probe.py"),
                 "--repo", str(repo), "--out-dir", str(out_dir)]
    if args.iverilog_prefix is not None:
        probe_cmd += ["--iverilog-prefix", str(args.iverilog_prefix)]
    probe_cp = run_step("xfuzz_probe", probe_cmd)
    report_cp = run_step(
        "report", [sys.executable, str(HERE / "make_report.py"),
                   "--dir", str(out_dir)])

    failures: list[str] = []
    results = {}
    results_path = out_dir / "results.json"
    if probe_cp.returncode != 0:
        failures.append("xfuzz_probe_nonzero_exit")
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
    for req in ("results.json", "REPORT.md"):
        if not (out_dir / req).is_file():
            failures.append(f"missing_{req.replace('.', '_')}")
    failures = list(dict.fromkeys(failures))

    scripts = []
    for p in sorted(HERE.glob("*.py"), key=lambda x: x.name):
        scripts.append({
            "path": rel(p, repo),
            "size": p.stat().st_size,
            "sha256": sha256_file(p),
        })
    inputs = []
    for e in results.get("inputs", []):
        p = repo / e["path"]
        if p.is_file():
            inputs.append({
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
                "role": e.get("role"),
            })
        else:
            failures.append(f"missing_manifest_input:{e.get('path')}")
    outputs = []
    for name in ("results.json", "REPORT.md", "README.md"):
        p = out_dir / name
        if p.is_file():
            outputs.append({
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            })
    for cname in results.get("cex_files", []):
        p = out_dir / cname
        if p.is_file():
            outputs.append({
                "path": rel(p, repo),
                "size": p.stat().st_size,
                "sha256": sha256_file(p),
            })
        else:
            failures.append(f"missing_cex_file:{cname}")

    meta = results.get("meta", {})
    manifest = {
        "probe_id": "x-diff-fuzzing",
        "issue_context": "T-013 non-Lean chip-verification exploration (probe4, acceptance 2d)",
        "reproduce_command": "python3 research/explorations/x-diff-fuzzing/run.py",
        "seed": meta.get("seed"),
        "seed_hex": meta.get("seed_hex"),
        "tool_versions": meta.get("tool_versions", {}),
        "tool_provenance": meta.get("tool_provenance", {}),
        "platform": platform.platform(),
        "python": platform.python_version(),
        "config": results.get("config", {}),
        "detection_definitions": results.get("detection_definitions", {}),
        "oracle_provenance": results.get("oracle_provenance", {}),
        "x_semantics_fixed_tests": results.get("x_semantics_fixed_tests", []),
        "cex_validation": results.get("cex_validation", {}),
        "summary": results.get("summary", {}),
        "inputs": inputs,
        "scripts": scripts,
        "outputs": outputs,
        "regression_checks": results.get("regression_checks", {}),
        "determinism": {
            "fixed_seed": True,
            "timestamp_in_results": False,
            "absolute_repo_path_in_results": False,
            "expected": "results.json, REPORT.md, README.md, manifest.json and cex/*.json are byte-identical across reruns and checkout paths on the same Python/platform and Icarus 12.0",
            "excluded": "logs/ and run.log contain tool output/temporary paths and are excluded",
        },
        "non_claims": [
            "fixed-seed finite differential fuzzing of default sync_fifo and rr_arbiter only; no formal proof or exhaustive coverage",
            "4-state oracle is a documented probe extension, cross-checked against imported crosscheck models on 2-state traces; X on reset is out of scope",
            "Icarus-specific unique-case/if semantics observed and modeled; no timing/glitch/metastability/synthesis/physical/security guarantee",
            "exploration artifact; no publication or artifact metadata change",
        ],
    }
    (out_dir / "manifest.json").write_text(
        json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    wall = time.time() - t_all
    exit_code = 0 if not failures else 1
    log("")
    log(f"failures={failures}")
    log(f"total_wall_seconds={wall:.2f}")
    log(f"exit_code={exit_code}")
    (out_dir / "run.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
