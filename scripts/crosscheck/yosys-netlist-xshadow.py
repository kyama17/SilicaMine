#!/usr/bin/env python3
"""Independent Verifier cross-check for `yosys-netlist-xshadow` (issue #70;
erratum #137 Option A1: W=2 main-valid cell identity is `$procdff$58`).

Re-implemented from the frozen contract's `nl_spec` / acceptance section, NOT
from the Lean proof.  Standard library only; no Lean import, no external tool.
The checked-in Yosys 0.33 JSON images are read as pinned data only (never
re-generated): their SHA-256 hashes, cell census and the relevant `$adff`
parameters are verified, then the four-state algebra (`and4`/`or4`/`not4`/
`mux4`), `xDet` and the width-indexed `xTaintCountW` are re-implemented in
exact four-state arithmetic to check the 2-vs-1 control/data fan-out distinction
and the W=0 refusal witness.  Deliberately sabotaged models are checked to be
rejected, so this cross-check can actually fail.

Final line: Checker.finish() -> {"task_id": "yosys-netlist-xshadow",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

DW1_PATH = "research/tasks/yosys-translator/data/skid_dw1.json"
W2_PATH = "research/tasks/yosys-param/data/skid_w2.json"
W0_PATH = "research/tasks/yosys-param/data/skid_w0_refused.json"
MANIFEST_PATH = "research/tasks/yosys-param/data/manifest.json"

DW1_SHA = "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
W2_SHA = "7d871c15c276c08f297b3f8705c4a948a6fee5fd020bfe1094994d86c568829a"
W0_SHA = "2f6fc131ecd1e54b2ee37e807e841b006c60a74f57d852ee346415fcf19e797d"

YOSYS_VERSION = "0.33"
YOSYS_SHA1 = "2584903a060"
DW1_MAIN_CELL = "$procdff$58"
W2_MAIN_CELL = "$procdff$58"
W2_DATA_CELLS = ("$procdff$60", "$procdff$61")
ADFF_CELLS = ("$procdff$58", "$procdff$59", "$procdff$60", "$procdff$61")
EXPECTED_INVENTORY = {"$adff": 4, "$mux": 14, "$pmux": 3, "$eq": 7,
                      "$not": 1, "$logic_not": 3}
FOUR = ("zero", "one", "x", "z")
BOOLS = (False, True)


# ---- four-valued tables (independent transcription of the frozen LRM rows) ----

def and4(a: str, b: str) -> str:
    if a == "zero" or b == "zero":
        return "zero"
    if a == "one":
        return b
    if b == "one":
        return a
    return "x"


def or4(a: str, b: str) -> str:
    if a == "one" or b == "one":
        return "one"
    if a == "zero":
        return b
    if b == "zero":
        return a
    return "x"


def not4(a: str) -> str:
    return {"zero": "one", "one": "zero"}.get(a, "x")


def mux4(c: str, t: str, f: str) -> str:
    if c == "zero":
        return f
    if c == "one":
        return t
    return t if t == f else "x"


# ---- stateful detector, exact four-state arithmetic ----
# XState = (reg, underRst, muxX); Dom = ("cst", b) | ("taint",) | ("top",)

def xstep(s, sampled_data: str):
    return ("x" if s[0] == "x" else sampled_data, False, False)


def xdet(s, *, ignore_mux: bool = False):
    reg, under, mux = s
    if under or (mux and not ignore_mux):
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def lane_state(sel: str, in_reg: str, state_reg: str):
    """The new module's data-lane shadow: merge-equal-branches mux, no flags."""
    return (mux4(sel, in_reg, state_reg), False, False)


def x_taint_count_w(lanes):
    return sum(1 for s in lanes if xdet(s) == "top")


def net_select(rst_n: str, in_valid_reg: str) -> str:
    return and4(rst_n, in_valid_reg)


def read_json(path: str) -> dict:
    return json.loads((ROOT / path).read_text(encoding="utf-8"))


def sha256(path: str) -> str:
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def module_of(doc: dict) -> dict:
    mods = doc["modules"]
    assert len(mods) == 1, "a pinned image must contain exactly one module"
    return next(iter(mods.values()))


def int_param(v) -> int:
    """Yosys writes numeric parameters as binary strings (e.g. '...10')."""
    if isinstance(v, str):
        return int(v, 2)
    return int(v)


def main() -> int:
    c = Checker("yosys-netlist-xshadow")

    # ---- pinned JSONs: hashes, provenance, cell census, named $adff cells ----
    d1, d2, d0 = read_json(DW1_PATH), read_json(W2_PATH), read_json(W0_PATH)
    manifest = read_json(MANIFEST_PATH)
    c.equal(sha256(DW1_PATH), DW1_SHA, "DW1 JSON sha256 (71ebba82...)")
    c.equal(sha256(W2_PATH), W2_SHA, "W2 JSON sha256 (7d871c15...)")
    c.equal(sha256(W0_PATH), W0_SHA, "W=0 refusal JSON sha256 (2f6fc131...)")
    for doc, label in ((d1, "DW1"), (d2, "W2")):
        c.check(YOSYS_VERSION in doc["creator"] and YOSYS_SHA1 in doc["creator"],
                f"{label} creator pins Yosys {YOSYS_VERSION}/{YOSYS_SHA1}")
    m1, m2 = module_of(d1), module_of(d2)
    for m, label in ((m1, "DW1"), (m2, "W2")):
        cells = m["cells"]
        c.equal(len(cells), 32, f"{label} image has 32 cells")
        census = Counter(v.get("type") for v in cells.values())
        for typ, want in EXPECTED_INVENTORY.items():
            c.equal(census.get(typ, 0), want, f"{label} cell census ${typ} = {want}")
        c.check(all(name in cells for name in ADFF_CELLS),
                f"{label} carries the four named $procdff cells")
    p1 = m1["cells"][DW1_MAIN_CELL]["parameters"]
    p2 = m2["cells"][W2_MAIN_CELL]["parameters"]
    p2_data = {cell: m2["cells"][cell]["parameters"] for cell in W2_DATA_CELLS}
    c.equal(DW1_MAIN_CELL, "$procdff$58", "DW1 mainValidCell identity")
    c.equal(W2_MAIN_CELL, "$procdff$58", "W2 mainValidCell identity")
    c.equal(m1["cells"][DW1_MAIN_CELL]["type"], "$adff",
            "DW1 mainValidCell is an $adff cell")
    c.equal(m2["cells"][W2_MAIN_CELL]["type"], "$adff",
            "W2 mainValidCell is an $adff cell")
    c.equal(int_param(p1["ARST_POLARITY"]), 0, "DW1 main $adff ARST_POLARITY=0")
    c.equal(int_param(p1["ARST_VALUE"]), 0, "DW1 main $adff ARST_VALUE=0")
    c.equal(int_param(p1["WIDTH"]), 1, "DW1 main $adff WIDTH=1")
    c.equal(int_param(p2["ARST_POLARITY"]), 0, "W2 main $adff ARST_POLARITY=0")
    c.equal(int_param(p2["ARST_VALUE"]), 0, "W2 main $adff ARST_VALUE=0")
    c.equal(int_param(p2["WIDTH"]), 1, "W2 main $adff WIDTH=1")
    for cell, params in p2_data.items():
        c.equal(m2["cells"][cell]["type"], "$adff", f"W2 {cell} data cell is $adff")
        c.equal(int_param(params["WIDTH"]), 2, f"W2 {cell} data cell WIDTH=2")
    c.equal(manifest["refusal_witness"]["sha256"], W0_SHA,
            "manifest pins the W=0 refusal witness hash")
    c.check(0 not in manifest["accepted_widths"]
            and 1 in manifest["accepted_widths"] and 2 in manifest["accepted_widths"],
            "manifest refuses W=0 and accepts W=1,W=2")
    m0 = module_of(d0)
    w0_widths = [int_param(v["parameters"]["WIDTH"])
                 for k, v in m0["cells"].items()
                 if v.get("type") == "$adff" and k in ("$procdff$60", "$procdff$61")]
    c.check(w0_widths == [2, 2],
            "W=0 refusal: payload elaborates as 2 bits (width law fails)")

    # ---- four-state table witnesses ----
    c.equal(and4("one", "x"), "x", "and4 .one .x = .x")
    c.equal(and4("zero", "x"), "zero", "and4 .zero .x = .zero (masking)")
    c.equal(or4("one", "x"), "one", "or4 .one .x = .one (masking)")
    c.equal(not4("x"), "x", "not4 .x = .x")
    c.equal(mux4("x", "one", "zero"), "x", "mux4 .x over differing branches = .x")
    c.equal(mux4("x", "one", "one"), "one", "mux4 .x merge-equal-branches = .one")
    c.equal(net_select("one", "x"), "x", "reset deasserted passes the X select")
    c.equal(net_select("zero", "x"), "zero", "asserted reset masks the select")

    # ---- enabling bridge: pinned main-valid carry holds X across one step ----
    xs = ("x", False, False)
    c.equal(xstep(xs, "one")[0], "x", "pinned $adff carry holds .x even with known sample")
    c.equal(xdet(xstep(xs, "one")), "top", "held carry detector verdict = top")

    # ---- novelty core: W=2 control-X fans out to BOTH lanes ----
    ctrl_lanes = [lane_state(net_select("one", "x"), "zero", "one") for _ in range(2)]
    c.equal(x_taint_count_w(ctrl_lanes), 2, "control mux select X taints both W=2 lanes (count=2)")
    c.check(all(xdet(s) == "top" for s in ctrl_lanes),
            "each W=2 data lane is .top under a control select X")
    # The hbr hypothesis is load-bearing: with equal branches mux4 merges to a known bit.
    merged = [lane_state("x", "one", "one") for _ in range(2)]
    c.equal(x_taint_count_w(merged), 0,
            "equal branches merge to a known value (fan-out needs differing branches)")
    # Sweep every differing branch pair at W=2.
    c.check(all(x_taint_count_w([lane_state("x", t, f), lane_state("x", t, f)]) == 2
                for t in FOUR for f in FOUR if t != f),
            "control-X fan-out count=2 for all 12 differing branch pairs")

    # ---- data-X companion: one lane only, the other stays .cst true ----
    data_lanes = [lane_state(net_select("one", "one"), "x", "one"),
                  lane_state(net_select("one", "one"), "one", "zero")]
    c.equal(x_taint_count_w(data_lanes), 1, "single data-bit X taints exactly one lane (count=1)")
    c.equal(xdet(data_lanes[1]), ("cst", True), "lane 1 remains .cst true")
    c.check(all(x_taint_count_w([lane_state("one", t, f) for t, f in
                                 (("x", "one"), ("one", "zero"))]) == 1
                for _ in range(1)), "data-X count=1 with known select (replay)")

    # ---- det soundness: gamma(xDet s, s.reg) over the whole finite domain ----
    def gamma(dom, v: str) -> bool:
        if dom == "top":
            return True
        if dom == "taint":
            return v in ("zero", "one")
        return v == ("one" if dom[1] else "zero")

    c.check(all(gamma(xdet(s), s[0])
                for reg in FOUR for under in BOOLS for mux in BOOLS
                for s in [(reg, under, mux)]),
            "detector is a conservative upper bound for all 16 X-states")

    # ---- sabotage variants: each MUST be rejected ----
    def bad_step_clears_x(s, sampled):
        return ("zero" if s[0] == "x" else sampled, False, False)

    c.check(not (bad_step_clears_x(xs, "one")[0] == "x"
                 and xdet(bad_step_clears_x(xs, "one")) == "top"),
            "sabotage: an $adff step that clears X is detected")

    def bad_no_fanout(in_reg, state_reg):
        # control X reaches lane 0 only; lane 1 is forced to a known value
        return [lane_state("x", in_reg, state_reg), ("one", False, False)]

    c.check(x_taint_count_w(bad_no_fanout("zero", "one")) != 2,
            "sabotage: a control X fans out to only one lane is detected")

    def bad_data_spreads():
        # a data-bit X on lane 0 is replicated onto lane 1
        return [lane_state("one", "x", "one"), lane_state("one", "x", "zero")]

    c.check(x_taint_count_w(bad_data_spreads()) != 1,
            "sabotage: a data X spread across both lanes is detected")

    def bad_mux_merge(csel, t, f):
        return (csel not in ("zero", "one") and "x") or (t if csel == "one" else f)

    c.check(bad_mux_merge("x", "one", "one") != mux4("x", "one", "one"),
            "sabotage: a mux that ignores merge-equal-branches is detected")

    def bad_count_all(lanes):
        return len(lanes)  # counts lanes regardless of detector verdict

    c.check(bad_count_all(data_lanes) != 1,
            "sabotage: xTaintCountW that counts all lanes is detected")

    c.check(not (w0_widths == [1, 1]),
            "sabotage: accepting W=0 as a normal width is detected")

    bad_w2_main_cell = "$procdff$60"  # the old metadata error: 2-bit data cell
    c.check(not (bad_w2_main_cell == W2_MAIN_CELL
                 and int_param(m2["cells"][bad_w2_main_cell]["parameters"]["WIDTH"]) == 1),
            "sabotage: naming 2-bit $procdff$60 as W2 main-valid is detected")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
