#!/usr/bin/env python3
"""Single-entry runner for the shim-equivalence probe (T-013 probe3)."""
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
        if (cand / "external/opentitan/sources-prim-fifo-secure.json").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing "
        "external/opentitan/sources-prim-fifo-secure.json; pass --repo or set SILICAMINE_REPO")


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
    ap.add_argument("--tools-bin", type=Path, default=None)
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
    log("seed=0 (deterministic formal probe; fixed placeholder)")

    probe_cmd = [sys.executable, str(HERE / "equiv_probe.py"),
                 "--repo", str(repo), "--out-dir", str(out_dir)]
    if args.tools_bin is not None:
        probe_cmd += ["--tools-bin", str(args.tools_bin)]
    probe_cp = run_step("equiv_probe", probe_cmd)
    report_cp = run_step(
        "report",
        [sys.executable, str(HERE / "make_report.py"), "--dir", str(out_dir)])

    failures: list[str] = []
    results = {}
    results_path = out_dir / "results.json"
    if probe_cp.returncode != 0:
        failures.append("equiv_probe_nonzero_exit")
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

    meta = results.get("meta", {})
    manifest = {
        "probe_id": "shim-equivalence",
        "issue_context": "T-013 non-Lean chip-verification exploration (probe3, acceptance 2c)",
        "reproduce_command": "python3 research/explorations/shim-equivalence/run.py",
        "seed": 0,
        "seed_hex": "0x0",
        "seed_usage": "none; deterministic formal runs, fixed placeholder seed 0",
        "tool_versions": meta.get("tool_versions", {}),
        "tool_provenance": meta.get("tool_provenance", {}),
        "commands": (results.get("config", {}) or {}).get("commands", {}),
        "scope": {
            "parameter_configs": (results.get("config", {}) or {}).get("parameter_configs", []),
            "semantics": (results.get("config", {}) or {}).get("semantics", {}),
            "transforms_claimed": (results.get("config", {}) or {}).get("transforms_claimed", []),
            "claim_limits": (results.get("config", {}) or {}).get("claim_limits", {}),
            "outcome_summary": results.get("outcome_summary", {}),
        },
        "platform": platform.platform(),
        "python": platform.python_version(),
        "inputs": inputs,
        "scripts": scripts,
        "outputs": outputs,
        "regression_checks": results.get("regression_checks", {}),
        "determinism": {
            "fixed_seed": True,
            "timestamp_in_results": False,
            "absolute_repo_path_in_results": False,
            "expected": "results.json, REPORT.md, README.md and manifest.json are byte-identical across reruns and checkout paths for the same Python/platform and pinned tool versions",
            "excluded": "logs/ and run.log contain tool output/timestamps/temporary paths and are excluded",
        },
        "non_claims": [
            "shim equivalence for prim_count only, tested parameter instances; not full prim_fifo_sync or all parameters",
            "2-state SMT/async2sync-normalized formal semantics; no X/4-state, timing, glitch, metastability, or physical/synthesis guarantees",
            "gold RTL parsed via yosys-slang plugin (trusted tool dependency); INC_ASSERT assertions not verified",
            "SBY prove uses verification-only dbg_state_o observation port added identically to both copies",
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
