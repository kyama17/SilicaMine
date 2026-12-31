#!/usr/bin/env python3
"""Single-entry runner for the prim_fifo_sync equivalence probe (T-025)."""
from __future__ import annotations
import argparse, hashlib, json, os, platform, subprocess, sys, time
from pathlib import Path
HERE = Path(__file__).resolve().parent

def find_repo(explicit):
    if explicit is not None: return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env: return Path(env).resolve()
    for cand in [HERE, *HERE.parents]:
        if (cand / "external/opentitan/sources-prim-fifo-secure.json").is_file():
            return cand
    raise SystemExit("cannot locate repository root; pass --repo or set SILICAMINE_REPO")

def sha256_file(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def rel(p, repo):
    try: return str(p.resolve().relative_to(repo.resolve()))
    except ValueError: return str(p.resolve())

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=HERE)
    ap.add_argument("--tools-bin", type=Path, default=None)
    args = ap.parse_args()
    repo = find_repo(args.repo); out_dir = args.out_dir.resolve(); out_dir.mkdir(parents=True, exist_ok=True)
    t_all = time.time(); log_lines = []
    def log(msg=""):
        print(msg, flush=True); log_lines.append(msg)
    def run_step(name, cmd):
        t0 = time.time(); cp = subprocess.run(cmd, cwd=str(repo), capture_output=True, text=True); dt = time.time() - t0
        log(f"$ {' '.join(cmd)}"); log(f"[{name}] exit={cp.returncode} wall={dt:.2f}s")
        if cp.stdout: log(cp.stdout.rstrip())
        if cp.stderr: log(cp.stderr.rstrip())
        (out_dir / f"{name}.log").write_text(cp.stdout + (("\n[stderr]\n" + cp.stderr) if cp.stderr else ""), encoding="utf-8")
        return cp
    log(f"repo={repo}"); log(f"out_dir={out_dir}")
    log(f"python={platform.python_version()} ({platform.python_implementation()})")
    log("seed=0 (deterministic formal probe; fixed placeholder)")
    cmd = [sys.executable, str(HERE / "fifo_equiv_probe.py"), "--repo", str(repo), "--out-dir", str(out_dir)]
    if args.tools_bin is not None: cmd += ["--tools-bin", str(args.tools_bin)]
    probe_cp = run_step("fifo_equiv_probe", cmd)
    report_cp = run_step("report", [sys.executable, str(HERE / "make_report.py"), "--dir", str(out_dir)])
    failures = []
    results = {}
    if probe_cp.returncode != 0: failures.append("fifo_equiv_probe_nonzero_exit")
    if report_cp.returncode != 0: failures.append("report_nonzero_exit")
    rp = out_dir / "results.json"
    if rp.is_file():
        results = json.loads(rp.read_text(encoding="utf-8"))
        failures.extend(results.get("failures", []))
        for cname, c in results.get("controls", {}).items():
            if not c.get("pass"): failures.append(f"control_failed:{cname}")
    else: failures.append("missing_results_json")
    for req in ("results.json", "REPORT.md"):
        if not (out_dir / req).is_file(): failures.append(f"missing_{req.replace('.', '_')}")
    failures = list(dict.fromkeys(failures))
    scripts = []
    for p in sorted(HERE.glob("*.py"), key=lambda x: x.name):
        scripts.append({"path": rel(p, repo), "size": p.stat().st_size, "sha256": sha256_file(p)})
    inputs = []
    for e in results.get("inputs", []):
        p = repo / e["path"]
        if p.is_file(): inputs.append({"path": rel(p, repo), "size": p.stat().st_size, "sha256": sha256_file(p), "role": e.get("role")})
        else: failures.append(f"missing_manifest_input:{e.get('path')}")
    outputs = []
    for name in ("results.json", "REPORT.md", "README.md"):
        p = out_dir / name
        if p.is_file(): outputs.append({"path": rel(p, repo), "size": p.stat().st_size, "sha256": sha256_file(p)})
    for sub in ("cex", "witnesses"):
        d = out_dir / sub
        if d.is_dir():
            for p in sorted(d.rglob("*")):
                if p.is_file(): outputs.append({"path": rel(p, repo), "size": p.stat().st_size, "sha256": sha256_file(p)})
    meta = results.get("meta", {})
    manifest = {
        "probe_id": "prim-fifo-sync-equiv",
        "issue_context": "T-025 / T-013 follow-up A1: prim_fifo_sync shim equivalence extension",
        "reproduce_command": "python3 research/explorations/prim-fifo-sync-equiv/run.py",
        "seed": 0, "seed_hex": "0x0", "seed_usage": "none; deterministic formal runs, fixed placeholder seed 0",
        "tool_versions": meta.get("tool_versions", {}),
        "tool_provenance": meta.get("tool_provenance", {}),
        "platform": platform.platform(), "python": platform.python_version(),
        "config": results.get("config", {}),
        "detection_definitions": results.get("detection_definitions", {}),
        "transform_checks": results.get("transform_checks", {}),
        "diagnostics": results.get("diagnostics", {}),
        "inputs": inputs, "scripts": scripts, "outputs": outputs,
        "equivalence": results.get("equivalence", []),
        "outcome_summary": results.get("outcome_summary", {}),
        "status_policy_check": results.get("status_policy_check", {}),
        "sabotage_controls": results.get("sabotage_controls", []),
        "cex_files": results.get("cex_files", []),
        "witness_files": results.get("witness_files", []),
        "regression_checks": results.get("regression_checks", {}),
        "controls": results.get("controls", {}),
        "failures": failures,
        "determinism": {
            "fixed_seed": True, "timestamp_in_results": False, "absolute_repo_path_in_results": False,
            "expected": "results.json, REPORT.md, README.md, manifest.json, cex/* and witnesses/* are byte-identical across reruns and checkout paths on the same Python/platform and pinned tool versions (default repo-contained out-dir)",
            "excluded": "logs/, run.log, fifo_equiv_probe.log and report.log contain tool output/timestamps/temp paths and are excluded",
        },
        "reproducibility": results.get("reproducibility", {}),
        "non_claims": [
            "only Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 NeverClears=0, Secure=0/1; no parameter-wide proof",
            "2-state formal only; no X/4-state/Z behavior, timing, synthesis, or physical/security guarantee",
            "SBY BMC/cover depth 8 and EQY sat depth 6 bounded; SBY prove_plain attempts inconclusive (non-pass); unbounded claim for Yosys equiv-proven cells and for verification-only sby_prove_dbg observation copies under cycle-0 reset assumption and occupancy/storage invariant",
            "prim_util_pkg vbits check is textual/numeric for the used function, not a general package proof; prim_count_pkg/prim_flop/prim_count transform checks are sabotage-checked text/local evidence",
            "storage is reset-less; prove_dbg constrains only occupied slots and legal depth<=2, while BMC/cover/Yosys equiv/EQY compare output behavior on their reset/input models",
            "no new RTL vulnerability or publication/artifact metadata change",
        ],
    }
    (out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    wall = time.time() - t_all; exit_code = 0 if not failures else 1
    log(""); log(f"failures={failures}"); log(f"total_wall_seconds={wall:.2f}"); log(f"exit_code={exit_code}")
    (out_dir / "run.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")
    return exit_code

if __name__ == "__main__":
    raise SystemExit(main())
