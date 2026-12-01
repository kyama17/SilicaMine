#!/usr/bin/env python3
"""Per-depth runner for the sampled-`DEPTH` translation-validation harness.

Task `fifo-depth-harness` (F3b of issue #34).  The Lean tables live in
`SilicaMine/Spec/FifoDepthLink.lean` (built once by CI); this runner

1. refuses `DEPTH = 8` (out of `decide` reach, about 8 h) and any depth outside
   the contracted sampled set `{2,3,4}` at `DATA_W = 1`;
2. re-runs the emitter's byte check for every depth
   (`scripts/yosys_to_lean.py --json ... --depth D --out ... --check`);
3. elaborates `research/tasks/fifo-depth-harness/checks/d{2,3,4}.lean`
   (`lake env lean`) with the contract's per-depth timeouts, so a slow row can be
   sharded without touching the library;
4. prints one JSON line per depth (the depth set, the state-input pair count,
   the Lean exit code and the emitter exit code) and a final summary line.

The check files are thin instantiations of the checked tables; the exhaustive
kernel computation is in the library module.  CI runs the checks as the last
step of `scripts/verify.sh` (18 s after the build); this runner is for local
per-depth runs and for the timeouts/sharding above.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TASK = ROOT / "research" / "tasks" / "fifo-depth-harness"
DEPTHS = (2, 3, 4)
DATA_W = 1
PAIRS = {2: 512, 3: 4096, 4: 16384}
STATES = {2: 64, 3: 512, 4: 2048}
TIMEOUT = {2: 120, 3: 300, 4: 900}


def env() -> dict[str, str]:
    import os

    out = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    local_bin = str(Path.home() / ".local" / "bin")
    path = out.get("PATH", "")
    for part in (local_bin, elan_bin):
        if part not in path.split(":"):
            path = f"{part}:{path}"
    out["PATH"] = path
    return out


def run(cmd: list[str], timeout: int) -> tuple[int, float, str]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd, cwd=str(ROOT), env=env(), capture_output=True, text=True,
            timeout=timeout,
        )
        code = proc.returncode
        out = (proc.stdout + "\n" + proc.stderr).strip()
    except subprocess.TimeoutExpired:
        code = 124
        out = f"timeout after {timeout} s"
    return code, round(time.monotonic() - t0, 2), out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--depth", type=int, action="append", default=None,
                    metavar="D", help="run only this depth (repeatable); "
                    "8 and anything outside {2,3,4} are refused")
    ap.add_argument("--skip-emitter", action="store_true",
                    help="do not re-run the emitter --check (library-only run)")
    args = ap.parse_args(argv)

    wanted = DEPTHS if args.depth is None else tuple(args.depth)
    for depth in wanted:
        if depth == 8:
            print("refused: DEPTH = 8 is outside decide reach (262144 states "
                  "x 8 inputs, about 8 h); it is not in the sampled set",
                  file=sys.stderr)
            return 2
        if depth not in DEPTHS:
            print(f"refused: DEPTH = {depth} is outside the contracted sampled "
                  f"set {list(DEPTHS)} at DATA_W = {DATA_W}", file=sys.stderr)
            return 2

    reports = []
    ok = True
    for depth in wanted:
        image = TASK / "data" / f"fifo_d{depth}_w{DATA_W}.json"
        out = ROOT / "SilicaMine" / "Spec" / "Gen" / f"FifoD{depth}.lean"
        emitter = {"ran": not args.skip_emitter, "exit_code": None, "wall_s": 0.0}
        if not args.skip_emitter:
            code, seconds, _ = run(
                [sys.executable, "scripts/yosys_to_lean.py",
                 "--json", str(image), "--depth", str(depth),
                 "--out", str(out), "--check"],
                180,
            )
            emitter = {"ran": True, "exit_code": code, "wall_s": seconds}
        check = TASK / "checks" / f"d{depth}.lean"
        code, seconds, output = run(
            ["lake", "env", "lean", str(check)], TIMEOUT[depth]
        )
        row_ok = code == 0 and (args.skip_emitter or emitter["exit_code"] == 0)
        ok = ok and row_ok
        report = {
            "depth": depth,
            "data_w": DATA_W,
            "states": STATES[depth],
            "inputs": 8,
            "pairs": PAIRS[depth],
            "invar_relative": depth == 3,
            "lean": {"file": str(check.relative_to(ROOT)), "exit_code": code,
                     "wall_s": seconds, "timeout_s": TIMEOUT[depth]},
            "emitter": emitter,
            "ok": row_ok,
        }
        if not row_ok and output:
            report["lean"]["tail"] = output.splitlines()[-5:]
        reports.append(report)
        print(json.dumps(report), flush=True)

    summary = {
        "task": "fifo-depth-harness",
        "depth_set": list(wanted),
        "data_w": DATA_W,
        "total_pairs": sum(PAIRS[d] for d in wanted),
        "rows_ok": sum(1 for r in reports if r["ok"]),
        "rows": len(reports),
        "pass": ok,
    }
    print(json.dumps(summary), flush=True)
    if not ok:
        print("FAIL: the sampled-depth harness did not pass", file=sys.stderr)
        return 1
    print(f"PASS: {len(reports)} sampled depth row(s) at DATA_W = {DATA_W} "
          f"({summary['total_pairs']} state-input pairs)", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
