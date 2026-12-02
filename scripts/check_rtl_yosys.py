#!/usr/bin/env python3
"""Check that the reference RTL parses with the pinned Yosys.

The RTL-link work reads `rtl/*.sv`; the generated route additionally feeds the
Yosys JSON to `scripts/yosys_to_lean.py`.  A file that Yosys cannot parse is
therefore a dead end for the generated route, and the reason must be recorded,
not discovered later.

Usage:

    YOSYS=/tmp/opencode/yosys/bin/yosys python3 scripts/check_rtl_yosys.py
    python3 scripts/check_rtl_yosys.py --json

Yosys is not a build dependency (CI does not install it), so the script exits 0
with a warning when no binary is found.  The known exceptions below are files
whose construct is outside Yosys 0.33's front end; they must be listed with the
reason, so that a *new* parse failure fails the check.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RTL = ROOT / "rtl"

# file -> why the pinned Yosys cannot read it (and what would change that)
KNOWN: dict[str, str] = {
    "mxfp8_dot.sv": (
        "packed two-dimensional ports (`logic [BLOCK_K-1:0][7:0] a_elems`) are "
        "not in Yosys 0.33's SystemVerilog front end; flattening the ports to "
        "`[BLOCK_K*8-1:0]` would make it parseable, but the module has no "
        "testbench, so the change is deferred until one exists"
    ),
}


def yosys_bin() -> str | None:
    env = os.environ.get("YOSYS")
    if env and Path(env).exists():
        return env
    return shutil.which("yosys")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    yosys = yosys_bin()
    files = sorted(p.name for p in RTL.glob("*.sv"))
    if yosys is None:
        print(f"warning: no yosys on PATH (set YOSYS=...); {len(files)} file(s) unchecked")
        if args.json:
            print(json.dumps({"yosys": None, "checked": 0, "failures": [], "skipped": files}))
        return 0

    failures, results = [], []
    for name in files:
        proc = subprocess.run([yosys, "-q", "-p", f"read_verilog -sv rtl/{name}"],
                              cwd=ROOT, capture_output=True, text=True)
        ok = proc.returncode == 0
        reason = ""
        if not ok:
            for line in (proc.stderr + proc.stdout).splitlines():
                if "ERROR" in line:
                    reason = line.strip()
                    break
        results.append({"file": name, "ok": ok, "reason": reason,
                        "known": name in KNOWN})
        if not ok and name not in KNOWN:
            failures.append(f"{name}: {reason}")

    if args.json:
        print(json.dumps({"yosys": yosys, "checked": len(files),
                          "failures": failures, "results": results}, indent=2))
    else:
        for r in results:
            tag = "ok  " if r["ok"] else ("known" if r["known"] else "FAIL")
            print(f"{tag} {r['file']}" + (f"  -- {r['reason']}" if r["reason"] else ""))
        if failures:
            print(f"check_rtl_yosys: {len(failures)} unexpected parse failure(s)")
        else:
            print(f"check_rtl_yosys: {len(files)} file(s), "
                  f"{len(KNOWN)} known exception(s)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
