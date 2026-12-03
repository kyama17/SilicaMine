#!/usr/bin/env python3
"""Validate the cone definitions `gFull` / `gDepth` against the frozen netlist.

The 49-cell image has 128 control assignments (4 wptr x 4 rptr x 2 underRst x
2 wvalid x 2 rready).  This script evaluates `full_o` / `depth_o` bit-accurately
and compares them with the two Lean definitions before they are admitted as
observables.  `gFull` is checked on all 128 assignments.  `gDepth` is the
occupancy decode, which is only meaningful for the 96 assignments outside the
documented `w = r + 3 (mod 4)` region; those 32 are reported as out of domain,
not as "validated".  Nothing here is a theorem: the Lean kernel checks the
abstract statements afterwards.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path

from netlist_eval import Netlist, decode

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
OUT = ROOT / "research/tasks/curiosity-blindspot/data/ports.json"


def validate(net: Netlist) -> dict:
    full_ok = depth_ok = depth_domain = 0
    failures: list[dict] = []
    for w, r, under, wv, rr in itertools.product(
            range(4), range(4), range(2), range(2), range(2)):
        state = (w, r, under, 0x2211)
        out, _ = net.step(state, 1, wv, 0x5A, rr)
        want_full = int(w == ((r + 2) & 3))
        if out["full"] == want_full:
            full_ok += 1
        else:
            failures.append({"cone": "gFull", "w": w, "r": r, "under": under,
                             "wvalid": wv, "rready": rr,
                             "netlist": out["full"], "expected": want_full})
        if (w - r) & 3 == 3:
            continue  # documented out-of-domain pointer pair
        depth_domain += 1
        want_depth = decode(state)["count"]
        if out["depth"] == want_depth:
            depth_ok += 1
        else:
            failures.append({"cone": "gDepth", "w": w, "r": r, "under": under,
                             "wvalid": wv, "rready": rr,
                             "netlist": out["depth"], "expected": want_depth})
    return {"source": str(SOURCE.relative_to(ROOT)),
            "assignments": 128, "gFull_matches": full_ok,
            "gDepth_domain": depth_domain, "gDepth_matches": depth_ok,
            "out_of_domain": 128 - depth_domain, "failures": failures,
            "pass": full_ok == 128 and depth_ok == depth_domain == 96}


def main() -> int:
    report = validate(Netlist.load(SOURCE))
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(report, indent=2) + "\n")
    print(f"gFull {report['gFull_matches']}/128, gDepth "
          f"{report['gDepth_matches']}/{report['gDepth_domain']}, "
          f"out-of-domain {report['out_of_domain']}, pass={report['pass']}")
    return 0 if report["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
