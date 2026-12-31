#!/usr/bin/env python3
"""Single-entry runner for the sva-fpv probe (T-013 probe5)."""
from __future__ import annotations
import argparse, hashlib, json, os, platform, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent

def find_repo(explicit):
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    for cand in [HERE, *HERE.parents]:
        if (cand / "rtl/rr_arbiter.sv").is_file():
            return cand
    raise SystemExit("cannot locate repository root; pass --repo or set SILICAMINE_REPO")

def sha256_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def rel(p, repo):
    try:
        return str(p.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(p.resolve())

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=HERE)
    ap.add_argument("--tools-bin", type=Path, default=None)
    args = ap.parse_args()
    repo = find_repo(args.repo)
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.time()
    log_lines = []
    def log(msg=""):
        print(msg, flush=True); log_lines.append(msg)
    def run_step(name, cmd):
        t0 = time.time()
        cp = subprocess.run(cmd, cwd=str(repo), capture_output=True, text=True)
        dt = time.time() - t0
        log(f"$ {' '.join(cmd)}")
        log(f"[{name}] exit={cp.returncode} wall={dt:.2f}s")
        if cp.stdout: log(cp.stdout.rstrip())
        if cp.stderr: log(cp.stderr.rstrip())
        (out_dir / f"{name}.log").write_text(cp.stdout + (("\n[stderr]\n" + cp.stderr) if cp.stderr else ""), encoding="utf-8")
        return cp
    log(f"repo={repo}"); log(f"out_dir={out_dir}")
    log(f"python={platform.python_version()} ({platform.python_implementation()})")
    log("seed=0 (deterministic formal probe; fixed placeholder)")
    cmd = [sys.executable, str(HERE / "sva_probe.py"), "--repo", str(repo), "--out-dir", str(out_dir)]
    if args.tools_bin is not None:
        cmd += ["--tools-bin", str(args.tools_bin)]
    probe_cp = run_step("sva_probe", cmd)
    report_cp = run_step("report", [sys.executable, str(HERE / "make_report.py"), "--dir", str(out_dir)])
    failures = []
    results = {}
    if probe_cp.returncode != 0: failures.append("sva_probe_nonzero_exit")
    if report_cp.returncode != 0: failures.append("report_nonzero_exit")
    rp = out_dir / "results.json"
    if rp.is_file():
        results = json.loads(rp.read_text(encoding="utf-8"))
        failures.extend(results.get("failures", []))
        for cname, c in results.get("controls", {}).items():
            if not c.get("pass"):
                failures.append(f"control_failed:{cname}")
    else:
        failures.append("missing_results_json")
    for req in ("results.json", "REPORT.md", "kill_matrix.csv"):
        if not (out_dir / req).is_file():
            failures.append(f"missing_{req.replace('.', '_')}")
    failures = list(dict.fromkeys(failures))
    scripts = []
    for p in sorted(HERE.glob("*.py"), key=lambda x: x.name):
        scripts.append({"path": rel(p, repo), "size": p.stat().st_size, "sha256": sha256_file(p)})
    inputs = []
    for e in results.get("inputs", []):
        p = repo / e["path"]
        if p.is_file():
            inputs.append({"path": rel(p, repo), "size": p.stat().st_size,
                           "sha256": sha256_file(p), "role": e.get("role")})
        else:
            failures.append(f"missing_manifest_input:{e.get('path')}")
    outputs = []
    for name in ("results.json", "REPORT.md", "README.md", "kill_matrix.csv"):
        p = out_dir / name
        if p.is_file():
            outputs.append({"path": rel(p, repo), "size": p.stat().st_size,
                            "sha256": sha256_file(p)})
    for sub in ("cex", "witnesses", "mutants"):
        d = out_dir / sub
        if d.is_dir():
            for p in sorted(d.rglob("*")):
                if p.is_file():
                    outputs.append({"path": rel(p, repo), "size": p.stat().st_size,
                                    "sha256": sha256_file(p)})
    meta = results.get("meta", {})
    manifest = {
        "probe_id": "sva-fpv",
        "issue_context": "T-013 non-Lean chip-verification exploration (probe5)",
        "reproduce_command": "python3 research/explorations/sva-fpv/run.py",
        "seed": 0, "seed_hex": "0x0",
        "seed_usage": "none; deterministic formal runs, fixed placeholder seed 0",
        "tool_versions": meta.get("tool_versions", {}),
        "tool_provenance": meta.get("tool_provenance", {}),
        "platform": platform.platform(), "python": platform.python_version(),
        "config": results.get("config", {}),
        "detection_definitions": results.get("detection_definitions", {}),
        "sva_interop": results.get("sva_interop", {}),
        "assertion_catalog": results.get("assertion_catalog", []),
        "assertion_kill_counts": results.get("assertion_kill_counts", {}),
        "golden_runs": results.get("golden_runs", []),
        "broken_property_controls": results.get("broken_property_controls", []),
        "broken_constraint_controls": results.get("broken_constraint_controls", []),
        "mutants": results.get("mutants", []),
        "mutant_diffs": results.get("mutant_diffs", []),
        "cex_files": results.get("cex_files", []),
        "witness_files": results.get("witness_files", []),
        "kill_stats": results.get("kill_stats", {}),
        "kill_matrix": results.get("kill_matrix", []),
        "inputs": inputs, "scripts": scripts, "outputs": outputs,
        "regression_checks": results.get("regression_checks", {}),
        "controls": results.get("controls", {}),
        "failures": failures,
        "determinism": {
            "fixed_seed": True, "timestamp_in_results": False,
            "absolute_repo_path_in_results": False,
            "expected": "results.json, REPORT.md, README.md, kill_matrix.csv and manifest.json are byte-identical across reruns and checkout paths on the same Python/platform and pinned tool versions",
            "excluded": "logs/ and run.log contain tool output/timestamps/temp paths and are excluded",
        },
        "non_claims": [
            "bounded BMC depth 8 primary; unbounded proof not claimed (induction attempt recorded separately)",
            "no LLM generation performed; only baseline/template-generated property sets evaluated",
            "small synthetic mutant set (7) for internal kill-rate comparison only",
            "no complete SVA/SystemVerilog support, industrial FPV, new RTL/OpenTitan vulnerability, or publication/artifact metadata change",
        ],
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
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
