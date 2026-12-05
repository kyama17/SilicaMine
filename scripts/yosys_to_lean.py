#!/usr/bin/env python3
"""Yosys JSON -> Lean `Rtl` emitter (minimal, `DATA_W = 1`).

This is the tool half of task `yosys-translator`: it reads a Yosys `write_json`
netlist, checks that the instance uses only the frozen six-cell subset, and
emits a deterministic Lean module with

* `step : RtlSkidState (BitVec 1) -> Bool -> SkidInput (BitVec 1) -> RtlSkidState (BitVec 1)`
  (the `$adff` next-state cones with the per-register asynchronous reset),
* `out  : RtlSkidState (BitVec 1) -> SkidOutput (BitVec 1)`,
* `init : RtlSkidState (BitVec 1)`.

The source of truth is the checked-in JSON
(`research/tasks/yosys-translator/data/skid_dw1.json`, sha256 `71ebba82...`).
CI cannot run yosys, so the JSON is versioned and this script only consumes it.
The JSON was produced by

    yosys -q -p 'read_verilog -sv rtl/skid_buffer.sv; \
                 chparam -set DATA_W 1 skid_buffer; hierarchy -top skid_buffer; \
                 proc; opt_clean; \
                 write_json research/tasks/yosys-translator/data/skid_dw1.json'

with Yosys 0.33 (git sha1 2584903a060).  Regenerate the file with

    python3 scripts/yosys_to_lean.py
    python3 scripts/yosys_to_lean.py --check   # CI: empty diff

Failure policy: this script never blackboxes and never guesses.  An
unsupported `$type`, an `x`/`z` constant, an undriven or multi-driven net, a
combinational cycle, a width mismatch, a non-literal parameter, an `x` in
`ARST_VALUE`, or a port/register name outside the frozen name map makes the
script exit 2 **without writing an output file**.

Width-symbolic mode (task `yosys-param`, follow-up F1)
------------------------------------------------------

The monomorphic mode above stays byte-identical (`--check` on
`SilicaMine/Spec/Gen/SkidDw1.lean` is the regression gate).  Two flags add a
*family* mode that emits one template at `{W : Nat}`:

    python3 scripts/yosys_to_lean.py --check-family research/tasks/yosys-param/data/manifest.json
    python3 scripts/yosys_to_lean.py --width-symbol --family research/tasks/yosys-param/data/manifest.json \
        --out SilicaMine/Spec/YosysSkidParam.lean

`--check-family` reads the manifest (paths + sha256 + the `DATA_W = 0` refusal
witness), checks L1-L7 of the contract (uniform cell/port/parameter structure;
every width parameter and word source is a constant `c` or `k*DATA_W` with
`1 <= k <= 16`; derived lengths are products; data connections are whole words;
no comparator/adder on the payload; zero data constants and `ARST_VALUE`),
re-emits the template from every member and requires byte-identical text, and
requires the law to *not* fit the `DATA_W = 0` witness.  A single-width family
is refused: at `DATA_W = 1` the constants `1` and `W` coincide, so the law is
not identifiable.  Any violation exits 2 and writes no file.

Memory-array mode (task `yosys-fifo-param`, follow-up F3a)
---------------------------------------------------------

The block family is selected by the manifest's `family` (Yosys module name), so
the F1 `skid_buffer` map is never touched: `--module fifo` is accepted as an
alias for `sync_fifo` and must agree with the manifest when it is given.

    python3 scripts/yosys_to_lean.py --check-family research/tasks/yosys-fifo-param/data/manifest.json
    python3 scripts/yosys_to_lean.py --width-symbol --module fifo \
        --family research/tasks/yosys-fifo-param/data/manifest.json \
        --out SilicaMine/Spec/YosysFifoParam.lean

`sync_fifo` at fixed `DEPTH = 2` adds, on top of F1's cells, `$dff` (no reset),
`$add`/`$sub`/`$lt`/`$and`/`$reduce_bool`, multi-bit control (`count_q : 2`),
the 32-bit `$lt.B` literal `DEPTH` and a two-word `$dff` array.  The extra laws
are the contract's L8-L12:

* L8  a `$dff` word is a state field with no reset; `init` assigns zero (a
  convention: the RTL holds the memory on reset, so no reset equality is
  claimed for it);
* L9  the two `$dff` words are folded into `mem : Fin (fifoDepth 1) -> BitVec W`
  **only if** each word's next-state cone is the canonical write pattern
  `if push then (if tail = k then inData else mem k) else mem k`, checked by
  evaluating the cone under `push = false`, `push = true, tail = k` and
  `push = true, tail = 1-k` (so the `$eq x 0 = $not x` equivalence and either
  arm order are accepted); otherwise the emitter refuses;
* L10 an `x` connection is accepted only as the `A` port of a `$pmux` whose
  selects are a literal and its `$not` (complementary, hence exhaustive); the
  dead default arm is not emitted;
* L11 control-class words of width `c > 1` are `BitVec c` (`$add`/`$sub`
  arithmetic, `$lt` an unsigned `toNat` comparison against a literal,
  `$reduce_bool` as `decide (0 < x.toNat)`), while 1-bit control stays `Bool`;
  the 1-bit `head_q`/`tail_q` registers are *counters* (`$add`-driven) and are
  emitted as `BitVec 1`, so their use as a mux select is `s.head = 1`;
* L12 `DEPTH` is pinned by the manifest (with `depth_parameter`); a family at
  another `DEPTH` is a different contract (F3b).

Sampled-depth mode (task `fifo-depth-harness`, follow-up F3b)
------------------------------------------------------------

The family path above cannot express `DEPTH`: at `DEPTH = 3,4` the netlist
topology changes (28/39/45 cells) and there is no width law to fit.  The
monomorphic `--depth D` path therefore reads one checked-in image and emits one
model at `DEPTH = D`, `DATA_W = 1` for `D in {2,3,4}` (anything else, including
`DEPTH = 8`, is refused with the reason):

    python3 scripts/yosys_to_lean.py --json research/tasks/fifo-depth-harness/data/fifo_d3_w1.json \
        --depth 3 --out SilicaMine/Spec/Gen/FifoD3.lean --check

Its rules are the contract's L12' (the sampled set), L9 (the canonical write
fold re-run for all `DEPTH` words), L10' (the read `$pmux` is accepted only
when its selects are a one-hot literal decode of `head_q` over every `k < DEPTH`
and arm `k` is `mem[k]`; the `$logic_not head_q` form is the accepted `k = 0`
equivalence) and the netlist-derived `$adff` widths.  The emitted read is
`mem (head.toNat % DEPTH)`, a totalisation when `DEPTH != 2^PTR_W`; the report
prints `pointer_space_is_covered` so the link knows which row may drop the
invariant.
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_JSON = ROOT / "research" / "tasks" / "yosys-translator" / "data" / "skid_dw1.json"
DEFAULT_OUT = ROOT / "SilicaMine" / "Spec" / "Gen" / "SkidDw1.lean"
DEFAULT_MODULE = "skid_buffer"
DEFAULT_PARAM = {"DATA_W": 1}

# ---------------------------------------------------------------------------
# Bit-level control-block mode (task `yosys-arbiter`, issue #42)
#
# The monomorphic skid path and the F1/F3a family paths stay byte-frozen.
# This mode consumes the checked-in Yosys 0.33 JSON of `rtl/rr_arbiter.sv` at
# `N_REQ = 4` and emits one model with the six bit-level cells
# `$mod/$shiftx/$shift/$neg/$or/$logic_and` plus the 4-bit `$not/$and` and the
# signed `$add/$sub/$eq` patterns.  Every rule below is the frozen contract's
# `refusal_rules`; a violation exits 2 and writes no output file.
# ---------------------------------------------------------------------------

ARB_JSON = ROOT / "research" / "tasks" / "yosys-arbiter" / "data" / "rr_arbiter_n4.json"
ARB_OUT = ROOT / "SilicaMine" / "Spec" / "Gen" / "ArbiterN4.lean"
ARB_MODULE = "rr_arbiter"
ARB_EXPECTED_JSON_SHA256 = (
    "813fd5f0fdbced9c5d80cdd4dc65a782106021b14c23845c996ad64ec27be7d4"
)
ARB_PIPELINE = (
    "read_verilog -sv rtl/rr_arbiter.sv; chparam -set N_REQ 4 rr_arbiter; "
    "hierarchy -top rr_arbiter; proc; opt_clean; "
    "write_json research/tasks/yosys-arbiter/data/rr_arbiter_n4.json"
)
ARB_ACCEPTED_CELLS = (
    "$add", "$adff", "$and", "$eq", "$logic_and", "$logic_not", "$mod",
    "$mux", "$neg", "$not", "$or", "$shift", "$shiftx", "$sub",
)
ARB_MAX_WIDTH = 64

EXPECTED_JSON_SHA256 = "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
YOSYS_VERSION = "0.33 (git sha1 2584903a060)"
PIPELINE = (
    "read_verilog -sv rtl/skid_buffer.sv; chparam -set DATA_W 1 skid_buffer; "
    "hierarchy -top skid_buffer; proc; opt_clean; "
    "write_json research/tasks/yosys-translator/data/skid_dw1.json"
)

# Frozen instance map (contract.json, translation.name_map).  The translator
# does not guess names: anything outside this map is a refusal.
STATE_ORDER = ["mainValid", "mainData", "skidValid", "skidData"]
STATE_MAP = {
    "main_valid_q": ("mainValid", "bool"),
    "main_data_q": ("mainData", "bits"),
    "skid_valid_q": ("skidValid", "bool"),
    "skid_data_q": ("skidData", "bits"),
}
INPUT_MAP = {
    "in_valid": ("inValid", "bool"),
    "in_data": ("inData", "bits"),
    "out_ready": ("outReady", "bool"),
}
OUTPUT_MAP = {
    "out_valid": ("outValid", "bool"),
    "out_data": ("outData", "bits"),
    "in_ready": ("inReady", "bool"),
}
RST_PORT = "rst_n"
CLK_PORT = "clk"
ACCEPTED_CELLS = ("$adff", "$mux", "$pmux", "$eq", "$not", "$logic_not")


class Refusal(Exception):
    """The netlist is outside the contracted subset; emit nothing."""


def fail(msg: str) -> None:
    raise Refusal(msg)


def parse_bin(text: str, what: str) -> int:
    """Parse a Yosys binary literal; `x`/`z` and other characters refuse."""
    if not isinstance(text, str) or not text:
        fail(f"{what}: expected a non-empty binary literal, got {text!r}")
    if any(ch not in "01" for ch in text):
        fail(f"{what}: non-literal / x-z parameter or value {text!r}")
    return int(text, 2)


def bit_width(params: dict, key: str, default: int = 1) -> int:
    return parse_bin(params[key], key) if key in params else default


def check_width(conn: list, width: int, what: str) -> None:
    if len(conn) != width:
        fail(f"{what}: width mismatch (port has {len(conn)} bits, parameter says {width})")


def lean_state_name(netnames: dict, bit) -> str:
    """Find the frozen register name attached to a `$adff` Q bit.

    Yosys keeps several aliases per bit (`main_valid_q` and the output port
    `out_valid` share one net).  Only names in `STATE_MAP` are candidate
    register names; zero or several distinct candidates is a refusal.
    """
    hits = sorted(
        name
        for name, entry in netnames.items()
        if name in STATE_MAP and entry.get("bits") == [bit]
    )
    if not hits:
        fail(f"register $adff Q bit {bit} has no name in the frozen state map")
    if len(hits) > 1:
        fail(f"register $adff Q bit {bit} has several state names: {hits}")
    return hits[0]


class Netlist:
    def __init__(self, module: dict, module_name: str, params: dict):
        self.module = module
        self.module_name = module_name
        self.params = params
        self.cells = module.get("cells", {})
        self.ports = module.get("ports", {})
        self.netnames = module.get("netnames", {})
        self.producers: dict[object, tuple] = {}
        self.state: dict[str, dict] = {}
        self.cell_y: dict[tuple[str, int], object] = {}
        self.memo: dict[tuple[str, int], str] = {}
        self._check_ports()
        self._scan_producers()
        self._check_cells()

    # -- structure ---------------------------------------------------------

    def _check_ports(self) -> None:
        expected = {CLK_PORT: 1, RST_PORT: 1}
        expected.update({p: 1 for p in INPUT_MAP})
        expected.update({p: 1 for p in OUTPUT_MAP})
        for port, entry in self.ports.items():
            if port not in expected:
                fail(f"port {port!r} is absent from the frozen name map")
            direction = entry.get("direction")
            want = "output" if port in OUTPUT_MAP else "input"
            if direction != want:
                fail(f"port {port!r}: direction {direction!r}, expected {want!r}")
            if len(entry.get("bits", [])) != 1:
                fail(
                    f"port {port!r}: this translator is monomorphic at DATA_W = 1, "
                    f"but the port has {len(entry.get('bits', []))} bits"
                )
        missing = sorted(set(expected) - set(self.ports))
        if missing:
            fail(f"module {self.module_name!r} is missing frozen ports: {missing}")

    def _scan_producers(self) -> None:
        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: connection constant {bit!r} where a net bit was expected")
            if bit in self.producers:
                fail(f"net bit {bit} is multi-driven: {self.producers[bit]} and {producer}")
            self.producers[bit] = producer

        for port in INPUT_MAP:
            bits = self.ports[port]["bits"]
            for idx, bit in enumerate(bits):
                add(bit, ("input", port, idx), f"input port {port!r}")

        for name in sorted(self.cells):
            cell = self.cells[name]
            ctype = cell.get("type")
            if ctype not in ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at cell {name!r}")
            conns = cell.get("connections", {})
            p = cell.get("parameters", {})
            if ctype == "$adff":
                width = bit_width(p, "WIDTH")
                check_width(conns.get("Q", []), width, f"$adff {name!r} Q")
                check_width(conns.get("D", []), width, f"$adff {name!r} D")
                check_width(conns.get("ARST", []), 1, f"$adff {name!r} ARST")
                check_width(conns.get("CLK", []), 1, f"$adff {name!r} CLK")
                qbit = conns["Q"][0]
                reg = lean_state_name(self.netnames, qbit)
                field, kind = STATE_MAP[reg]
                if field in self.state:
                    fail(f"state field {field!r} is produced by more than one $adff")
                self.state[field] = {
                    "cell": name,
                    "reg": reg,
                    "kind": kind,
                    "d": conns.get("D", []),
                    "arst": conns.get("ARST", []),
                    "clk": conns.get("CLK", []),
                    "params": p,
                }
                add(qbit, ("reg", field), f"$adff {name!r} Q")
            else:
                ys = conns.get("Y", [])
                self._check_cell_widths(name, ctype, conns, p)
                for idx, bit in enumerate(ys):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")

        missing = [f for f in STATE_ORDER if f not in self.state]
        if missing:
            fail(f"module {self.module_name!r} is missing state fields: {missing}")
        if len(self.state) != len(STATE_ORDER):
            fail("module has extra registered state not present in the frozen map")

        # Single clock, and the asynchronous reset is the frozen `rst_n` port.
        clocks = {tuple(st["clk"]) for st in self.state.values()}
        if clocks != {tuple(self.ports[CLK_PORT]["bits"])}:
            fail(f"expected one clock port {CLK_PORT!r}; found {sorted(clocks)}")
        for field, st in self.state.items():
            if list(st["arst"]) != list(self.ports[RST_PORT]["bits"]):
                fail(f"$adff for {field!r}: ARST is not the frozen {RST_PORT!r} port")
            if st["params"].get("CLK_POLARITY") not in ("1", "01"):
                fail(f"$adff for {field!r}: only rising-edge CLK_POLARITY = 1 is supported")
            if st["params"].get("ARST_POLARITY") not in ("0", "1"):
                fail(f"$adff for {field!r}: ARST_POLARITY must be 0 or 1")

    def _check_cell_widths(self, name: str, ctype: str, c: dict, p: dict) -> None:
        if ctype == "$mux":
            w = bit_width(p, "WIDTH")
            if w != 1:
                fail(f"$mux {name!r}: WIDTH {w} is outside DATA_W = 1")
            check_width(c.get("A", []), w, f"$mux {name!r} A")
            check_width(c.get("B", []), w, f"$mux {name!r} B")
            check_width(c.get("S", []), 1, f"$mux {name!r} S")
            check_width(c.get("Y", []), w, f"$mux {name!r} Y")
        elif ctype == "$pmux":
            w = bit_width(p, "WIDTH")
            sw = bit_width(p, "S_WIDTH")
            if w != 1:
                fail(f"$pmux {name!r}: WIDTH {w} is outside DATA_W = 1")
            check_width(c.get("A", []), w, f"$pmux {name!r} A")
            check_width(c.get("B", []), sw * w, f"$pmux {name!r} B")
            check_width(c.get("S", []), sw, f"$pmux {name!r} S")
            check_width(c.get("Y", []), w, f"$pmux {name!r} Y")
        elif ctype == "$eq":
            aw = bit_width(p, "A_WIDTH")
            bw = bit_width(p, "B_WIDTH")
            if aw != bw:
                fail(f"$eq {name!r}: A_WIDTH {aw} != B_WIDTH {bw}")
            check_width(c.get("A", []), aw, f"$eq {name!r} A")
            check_width(c.get("B", []), bw, f"$eq {name!r} B")
            check_width(c.get("Y", []), 1, f"$eq {name!r} Y")
        elif ctype == "$not":
            aw = bit_width(p, "A_WIDTH")
            yw = bit_width(p, "Y_WIDTH")
            if aw != 1 or yw != 1:
                fail(f"$not {name!r}: bitwise word form (A_WIDTH {aw}, Y_WIDTH {yw}) is unsupported")
            check_width(c.get("A", []), aw, f"$not {name!r} A")
            check_width(c.get("Y", []), yw, f"$not {name!r} Y")
        elif ctype == "$logic_not":
            aw = bit_width(p, "A_WIDTH")
            yw = bit_width(p, "Y_WIDTH")
            if yw != 1:
                fail(f"$logic_not {name!r}: Y_WIDTH {yw} != 1")
            check_width(c.get("A", []), aw, f"$logic_not {name!r} A")
            check_width(c.get("Y", []), yw, f"$logic_not {name!r} Y")

    def _check_cells(self) -> None:
        for field, st in self.state.items():
            p = st["params"]
            width = bit_width(p, "WIDTH")
            if width != 1:
                fail(f"$adff for {field!r}: WIDTH {width} is outside DATA_W = 1")
            if p.get("ARST_VALUE") is None:
                fail(f"$adff for {field!r}: missing ARST_VALUE")
            parse_bin(p["ARST_VALUE"], f"$adff {st['cell']!r} ARST_VALUE")
            if len(p["ARST_VALUE"]) != width:
                fail(f"$adff for {field!r}: ARST_VALUE width does not match WIDTH")

    # -- expressions -------------------------------------------------------

    def bit(self, bit, stack: frozenset) -> str:
        if isinstance(bit, str):
            if bit == "0":
                return "false"
            if bit == "1":
                return "true"
            fail(f"x/z connection constant {bit!r}")
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        kind = prod[0]
        if kind == "input":
            port = prod[1]
            if len(self.ports[port]["bits"]) != 1:
                fail(f"input port {port!r} is wider than one bit")
            return f"i.{INPUT_MAP[port][0]}"
        if kind == "reg":
            return f"s.{prod[1]}"
        if kind == "cell":
            cell = prod[1]
            if cell in stack:
                fail(f"combinational cycle through cell {cell!r}")
            key = (cell, prod[2])
            if key in self.memo:
                return self.memo[key]
            expr = self.cell(cell, frozenset(stack | {cell}))
            self.memo[key] = expr
            return expr
        fail(f"internal: unknown producer {prod!r}")

    def word(self, bits: list, stack: frozenset, what: str) -> str:
        if len(bits) != 1:
            fail(f"{what}: word width {len(bits)} is outside DATA_W = 1")
        return self.bit(bits[0], stack)

    def cell(self, name: str, stack: frozenset) -> str:
        cell = self.cells[name]
        ctype = cell["type"]
        c = cell["connections"]
        p = cell.get("parameters", {})
        if ctype == "$mux":
            s = self.bit(c["S"][0], stack)
            b = self.word(c["B"], stack, f"$mux {name!r} B")
            a = self.word(c["A"], stack, f"$mux {name!r} A")
            return f"(if {s} then {b} else {a})"
        if ctype == "$pmux":
            w = bit_width(p, "WIDTH")
            sw = bit_width(p, "S_WIDTH")
            acc = self.word(c["A"], stack, f"$pmux {name!r} A")
            chunks = [c["B"][i * w : (i + 1) * w] for i in range(sw)]
            # Emit from the lowest priority select to the highest: S[0] wins.
            for i in reversed(range(sw)):
                acc = (
                    f"(if {self.bit(c['S'][i], stack)} then "
                    f"{self.word(chunks[i], stack, f'$pmux {name!r} B[{i}]')} else {acc})"
                )
            return acc
        if ctype == "$eq":
            parts = [
                f"({self.bit(a, stack)} == {self.bit(b, stack)})"
                for a, b in zip(c["A"], c["B"])
            ]
            return "(" + " && ".join(parts) + ")"
        if ctype == "$not":
            return f"(!{self.bit(c['A'][0], stack)})"
        if ctype == "$logic_not":
            parts = [self.bit(a, stack) for a in c["A"]]
            return "(!(" + " || ".join(parts) + "))"
        fail(f"unsupported cell type {ctype!r} at cell {name!r}")

    # -- emission ----------------------------------------------------------

    def field_expr(self, field: str) -> str:
        st = self.state[field]
        return self.word(st["d"], frozenset(), f"$adff {st['cell']!r} D")

    def arst_value(self, field: str) -> str:
        st = self.state[field]
        value = parse_bin(st["params"]["ARST_VALUE"], f"$adff {st['cell']!r} ARST_VALUE")
        if st["kind"] == "bool":
            return "true" if value else "false"
        return str(value)

    def step_expr(self, field: str) -> str:
        d = self.field_expr(field)
        v = self.arst_value(field)
        polarity = self.state[field]["params"]["ARST_POLARITY"]
        if polarity == "0":
            return f"(if rst_n then {d} else {v})"
        return f"(if rst_n then {v} else {d})"

    def out_expr(self, port: str) -> str:
        return self.word(self.ports[port]["bits"], frozenset(), f"output port {port!r}")

    def render(self, json_sha256: str) -> str:
        inventory = {}
        for cell in self.cells.values():
            inventory[cell["type"]] = inventory.get(cell["type"], 0) + 1
        inv = ", ".join(f"{t} {inventory[t]}" for t in sorted(inventory))
        out_valid = self.out_expr("out_valid")
        out_data = self.out_expr("out_data")
        in_ready = self.out_expr("in_ready")
        lines = [
            "-- Generated by scripts/yosys_to_lean.py from a Yosys JSON netlist.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- source: research/tasks/yosys-translator/data/skid_dw1.json",
            f"-- json sha256: {json_sha256}",
            f"-- yosys: {YOSYS_VERSION}",
            f"-- pipeline: {PIPELINE}",
            f"-- module: {self.module_name}  parameters: DATA_W = 1 (monomorphic)",
            f"-- cells: {len(self.cells)} ({inv})",
            f"-- accepted cells: {' '.join(ACCEPTED_CELLS)}",
            "-- no bv_decide, no native_decide, no custom axiom: the bridge file",
            "-- closes the equalities with `decide` on the finite state space.",
            "",
            "import SilicaMine.Spec.RtlSkid",
            "",
            "set_option autoImplicit false",
            "",
            "namespace SilicaMine.Spec.Gen.SkidDw1",
            "",
            "open SilicaMine.Spec SilicaMine.Protocol",
            "",
            "/-- Netlist-derived clock-edge transition.  Every `$adff` contributes one",
            "state field; its asynchronous reset is applied per register from",
            "`ARST_POLARITY`/`ARST_VALUE` (`rst_n` is the frozen async-reset port). -/",
            "def step (s : RtlSkidState (BitVec 1)) (rst_n : Bool)",
            "    (i : SkidInput (BitVec 1)) : RtlSkidState (BitVec 1) :=",
        ]
        body = ",\n    ".join(f"{f} := {self.step_expr(f)}" for f in STATE_ORDER)
        lines.append(f"  {{ {body} }}")
        lines += [
            "",
            "/-- Netlist-derived combinational output.  `out_data` is a plain wire;",
            "the `Option` payload is gated by the `out_valid` cone, which is the",
            "frozen `SkidOutput` interface (not an extra netlist cell). -/",
            "def out (s : RtlSkidState (BitVec 1)) : SkidOutput (BitVec 1) :=",
            f"  {{ outValid := {out_valid}",
            f"    outData := if {out_valid} then some ({out_data}) else none",
            f"    inReady := {in_ready} }}",
            "",
            "/-- Post-reset state: the record of every `$adff` `ARST_VALUE`. -/",
            "def init : RtlSkidState (BitVec 1) :=",
        ]
        init_body = ",\n    ".join(f"{f} := {self.arst_value(f)}" for f in STATE_ORDER)
        lines.append(f"  {{ {init_body} }}")
        lines += ["", "end SilicaMine.Spec.Gen.SkidDw1", ""]
        return "\n".join(lines)


def translate(json_path: Path, module_name: str, params: dict) -> tuple[str, str]:
    raw = json_path.read_bytes()
    json_sha256 = hashlib.sha256(raw).hexdigest()
    if json_sha256 != EXPECTED_JSON_SHA256:
        fail(
            f"{json_path}: sha256 {json_sha256} does not match the frozen "
            f"{EXPECTED_JSON_SHA256}"
        )
    try:
        data = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        fail(f"{json_path}: not valid JSON: {exc}")
    modules = data.get("modules")
    if not isinstance(modules, dict) or not modules:
        fail(f"{json_path}: no modules")
    if module_name not in modules:
        if len(modules) == 1:
            fail(
                f"{json_path}: module {module_name!r} not found "
                f"(the file contains {sorted(modules)})"
            )
        fail(f"{json_path}: module {module_name!r} not found in {sorted(modules)}")
    module = modules[module_name]
    defaults = module.get("parameter_default_values", {})
    for key, want in params.items():
        if key not in defaults:
            fail(f"module {module_name!r}: missing parameter {key!r}")
        got = parse_bin(defaults[key], f"parameter {key!r}")
        if got != want:
            fail(f"module {module_name!r}: parameter {key!r} = {got}, expected {want}")
    extra = sorted(set(defaults) - set(params))
    if extra:
        fail(f"module {module_name!r}: unbound parameters {extra}")
    netlist = Netlist(module, module_name, params)
    return netlist.render(json_sha256), json_sha256


# ---------------------------------------------------------------------------
# Width-symbolic mode (task `yosys-param`, follow-up F1)
#
# The monomorphic path above is untouched: `--check` on
# `SilicaMine/Spec/Gen/SkidDw1.lean` must stay byte-identical (contract
# `emission.modes.monomorphic`, the regression gate).  The mode below fits a
# width law over a *family* of JSONs (`DATA_W` in F, |F| >= 2) and renders one
# template at `{W : Nat}`.  A single `DATA_W = 1` JSON cannot identify the law
# (`1` and `1*W` coincide), which is why the family, not one file, is the input.
# ---------------------------------------------------------------------------

WIDTH_KEYS = ("WIDTH", "A_WIDTH", "B_WIDTH", "Y_WIDTH", "S_WIDTH")
# Contract L5: a data-class port on any of these cells is a refusal (the
# issue's falsifier).  `$logic_not` stays legal on a control net.
PAYLOAD_ARITHMETIC = (
    "$eq", "$ne", "$lt", "$le", "$gt", "$ge", "$add", "$sub", "$mul", "$div",
    "$mod", "$and", "$or", "$xor", "$xnor", "$shl", "$shr", "$sshl", "$sshr",
    "$shift", "$shiftx", "$reduce_bool", "$logic_and", "$logic_or",
)
DATA_K_MAX = 16
SYM_NAMESPACE = "SilicaMine.Spec.YosysSkidParam"
SYM_OUT = ROOT / "SilicaMine" / "Spec" / "YosysSkidParam.lean"
FIFO_SYM_OUT = ROOT / "SilicaMine" / "Spec" / "YosysFifoParam.lean"
FAMILY_MANIFEST = ROOT / "research" / "tasks" / "yosys-param" / "data" / "manifest.json"
EXPECTED_CENSUS = {"ctrl_1": 63, "ctrl_2": 17, "ctrl_3": 5, "data_1": 27, "data_3": 1}

# ---------------------------------------------------------------------------
# F3a: the `sync_fifo` block (`DEPTH = 2`, symbolic `DATA_W`)
#
# The name map is keyed by the Yosys module name (`manifest.family`), so the
# frozen F1 `skid_buffer` map above is not touched.  State kinds:
#   "bool"  a 1-bit control register (`Bool` in Lean),
#   "bv1"   a 1-bit counter (`$add`-driven, `BitVec 1`),
#   "bv2"   the occupancy counter (`BitVec c`, c > 1),
#   "data"  a payload word (`BitVec W`), or the folded array.
# ---------------------------------------------------------------------------

FIFO_STATE_MAP = {
    "head_q": ("head", "bv1"),
    "tail_q": ("tail", "bv1"),
    "count_q": ("count", "bv2"),
}
FIFO_STATE_ORDER = ["head", "tail", "count", "mem"]
FIFO_INPUT_MAP = {
    "in_valid": ("inValid", "bool"),
    "in_data": ("inData", "data"),
    "out_ready": ("outReady", "bool"),
}
FIFO_OUTPUT_MAP = {
    "out_valid": ("outValid", "bool"),
    "out_data": ("outData", "data"),
    "in_ready": ("inReady", "bool"),
}
FIFO_ARRAY_FIELD = "mem"
# `mem[k][DATA_W-1:0]`: the contract's regex, with Yosys' escaped-alias prefix
# `$0\` and the concrete width range both handled explicitly.  The fold also
# requires the plain alias `mem[k]` on the very same bits, i.e. the SV-declared
# array word, not a guess.
FIFO_ARRAY_REGEX = re.compile(r"^(?:\$0\\)?mem\[([0-9]+)\]\[[0-9]+:0\]$")
# The register side of the same SV array element: Yosys names it `mem[k]`.
FIFO_ARRAY_PLAIN_REGEX = re.compile(r"^(?:\$0\\)?mem\[([0-9]+)\]$")
BOOL_CELLS = ("$eq", "$lt", "$reduce_bool", "$and", "$not", "$logic_not")
FIFO_BV_CELLS = ("$mux", "$pmux", "$add", "$sub")
FIFO_REG_CELLS = ("$adff", "$dff")

SKID_BLOCK = {
    "key": "skid",
    "module": DEFAULT_MODULE,
    "aliases": ("skid", "skid_buffer"),
    "source": "rtl/skid_buffer.sv",
    "namespace": SYM_NAMESPACE,
    "imports": ("SilicaMine.Spec.RtlSkid",),
    "state_map": STATE_MAP,
    "state_order": STATE_ORDER,
    "input_map": INPUT_MAP,
    "output_map": OUTPUT_MAP,
    "array_field": None,
    "census": EXPECTED_CENSUS,
    "width_census": None,
    "accepted": " ".join(ACCEPTED_CELLS),
    "word_sources": "an input port, an $adff Q, a cell Y",
    "notes": [
        "-- the only port wider than one word is $pmux$19.B = S_WIDTH*WIDTH =",
        "-- 3*DATA_W; it is sliced into three W arms at emission time, never",
        "-- materialised as BitVec (3*W). DATA_W = 0 is refused by the law.",
        "-- no bv_decide, no native_decide, no custom axiom: the link file",
        "-- closes the 16 control cases with `simp` at an arbitrary W.",
    ],
}
FIFO_BLOCK = {
    "key": "fifo",
    "module": "sync_fifo",
    "aliases": ("fifo", "sync_fifo"),
    "source": "rtl/sync_fifo.sv",
    "namespace": "SilicaMine.Spec.YosysFifoParam",
    "imports": ("SilicaMine.Spec.RtlSyncFifo",),
    "state_map": FIFO_STATE_MAP,
    "state_order": FIFO_STATE_ORDER,
    "input_map": FIFO_INPUT_MAP,
    "output_map": FIFO_OUTPUT_MAP,
    "array_field": FIFO_ARRAY_FIELD,
    "census": {"ctrl_1": 54, "ctrl_2": 16, "ctrl_4": 1, "ctrl_32": 1,
               "data_1": 24, "data_2": 1},
    "width_census": {"ctrl_1": 26, "ctrl_2": 14, "ctrl_32": 1, "data_1": 9},
    "word_sources": "an input port, an $adff Q, a $dff Q, a cell Y",
    "accepted": "$adff $dff $mux $pmux $eq $lt $add $sub $and $reduce_bool $not $logic_not",
    "notes": [
        "-- the two $dff words mem[0], mem[1] are folded into the array field",
        "-- mem : Fin (fifoDepth 1) -> BitVec W only after L9 checks each word's",
        "-- next-state cone is the canonical write pattern; the read $pmux$77 has",
        "-- A = x with the complementary select set {head_q, !head_q} (L10), so",
        "-- its dead default arm is not emitted. DATA_W = 0 is refused by the law.",
        "-- no bv_decide, no native_decide, no custom axiom: the link file",
        "-- enumerates the 64 control/input cases at an arbitrary W.",
    ],
}
BLOCKS = {"skid": SKID_BLOCK, "fifo": FIFO_BLOCK}
DEFAULT_DEPTH_PARAMETER = "DEPTH"


def fit(values: list[int], widths: list[int]) -> tuple[str, int] | None:
    """Fit one length sequence against the family widths.

    Returns `('ctrl', c)` when every member has the same length `c`,
    `('data', k)` when every member has length `k * DATA_W` with
    `1 <= k <= DATA_K_MAX`, `('ambiguous', 0)` when both fit, else `None`.
    `|F| >= 2` makes constant and `k * W` candidates distinguishable in
    principle (they coincide only on a single-width family).
    """
    ctrl = ("ctrl", values[0]) if len(set(values)) == 1 else None
    data = None
    for k in range(1, DATA_K_MAX + 1):
        if all(v == k * w for v, w in zip(values, widths)):
            data = ("data", k)
            break
    if ctrl and data:
        return ("ambiguous", 0)
    return ctrl or data


def rel(path) -> str:
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def block_for(module_name: str) -> dict:
    """Select the frozen name map by Yosys module name (F1 skid / F3a fifo)."""
    for block in BLOCKS.values():
        if module_name in block["aliases"]:
            return block
    fail(f"no frozen name map for module {module_name!r}; known: "
         f"{sorted(b['module'] for b in BLOCKS.values())}")


def resolve_block(hint: str | None, module_name: str) -> dict:
    """`--module` may name an alias (`fifo`) or the Yosys module (`sync_fifo`)."""
    block = block_for(module_name)
    if hint is None:
        return block
    if hint in block["aliases"]:
        return block
    fail(f"--module {hint!r} does not belong to the family module {module_name!r}")


class Family:
    """A checked-in family of Yosys JSONs at `DATA_W = f`, and its width law.

    Construction checks L1 (uniformity), L2 (the fit over `F`), L3 (derived
    connection lengths), and L5 (no comparator/arithmetic on the payload).
    L4 (whole words) and L6/L7 (zero payload reset) are checked while
    rendering.  Every violation raises `Refusal`: the caller exits 2 and
    writes no file.
    """

    def __init__(self, manifest_path: Path) -> None:
        self.manifest_path = Path(manifest_path)
        try:
            manifest = json.loads(self.manifest_path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            fail(f"{self.manifest_path}: cannot read the family manifest: {exc}")
        self.wparam = manifest.get("width_parameter")
        if not isinstance(self.wparam, str) or not self.wparam:
            fail("manifest: missing 'width_parameter'")
        self.module_name = manifest.get("family", DEFAULT_MODULE)
        self.block = block_for(self.module_name)
        self.dparam = manifest.get("depth_parameter", DEFAULT_DEPTH_PARAMETER)
        self.depth = manifest.get("depth")
        if self.block["key"] == "fifo":
            if not isinstance(self.dparam, str) or not self.dparam:
                fail("manifest: missing 'depth_parameter' for a memory-array block")
            if not isinstance(self.depth, int) or self.depth < 1:
                fail("manifest: 'depth' must be a positive integer")
            if self.depth != 2:
                fail(f"L12: DEPTH = {self.depth}; this contract pins DEPTH = 2")
        self.pipeline = manifest.get("pipeline_template") \
            or manifest.get("pipeline", "")
        entries = manifest.get("members")
        if not isinstance(entries, dict) or len(entries) < 2:
            fail("manifest: need at least two members; one width cannot identify the law")
        self.members: dict[int, dict] = {}
        for key in sorted(entries, key=int):
            width = int(key)
            entry = entries[key]
            path = ROOT / entry["path"]
            try:
                raw = path.read_bytes()
            except OSError as exc:
                fail(f"{path}: cannot read family member: {exc}")
            digest = hashlib.sha256(raw).hexdigest()
            if digest != entry.get("sha256"):
                fail(f"{rel(path)}: sha256 {digest} != manifest {entry.get('sha256')}")
            try:
                modules = json.loads(raw.decode("utf-8"))["modules"]
            except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
                fail(f"{rel(path)}: not a Yosys JSON with modules: {exc}")
            if self.module_name not in modules:
                fail(f"{rel(path)}: module {self.module_name!r} not found")
            self.members[width] = modules[self.module_name]
        self.widths = sorted(self.members)
        declared = manifest.get("accepted_widths")
        if declared is not None and sorted(int(w) for w in declared) != self.widths:
            fail(f"manifest: accepted_widths {declared} != member keys {self.widths}")
        for width, module in self.members.items():
            defaults = module.get("parameter_default_values", {})
            fixed = {self.dparam: self.depth} if self.block["key"] == "fifo" else {}
            if set(defaults) != {self.wparam} | set(fixed):
                fail(
                    f"member {width}: parameter set {sorted(defaults)} is not "
                    f"exactly {sorted({self.wparam} | set(fixed))}"
                )
            got = parse_bin(defaults[self.wparam], f"member {width}: {self.wparam}")
            if got != width:
                fail(f"member {width}: {self.wparam} = {got} does not match the file key")
            for key, want in fixed.items():
                got = parse_bin(defaults[key], f"member {width}: {key}")
                if got != want:
                    fail(f"member {width}: {key} = {got}, the manifest pins {want}")
        self.refusal = manifest.get("refusal_witness")
        self.wlaw = self._width_law()
        self.wordlaw = self._word_law()
        self._check_uniformity()
        self._check_derived_lengths()
        self._check_payload_arithmetic()

    # -- L1 -----------------------------------------------------------------

    def _check_uniformity(self) -> None:
        base = self.members[self.widths[0]]
        cells = set(base.get("cells", {}))
        if not cells:
            fail("member family: no cells")
        ports = set(base.get("ports", {}))
        expected_ports = {CLK_PORT, RST_PORT} | set(self.block["input_map"]) \
            | set(self.block["output_map"])
        if ports != expected_ports:
            fail(f"L1: module {self.module_name!r} has ports {sorted(ports)}, "
                 f"the frozen map is {sorted(expected_ports)}")
        for width, module in self.members.items():
            if set(module.get("cells", {})) != cells:
                fail(f"L1: member {width} has a different cell-name set")
            if set(module.get("ports", {})) != ports:
                fail(f"L1: member {width} has a different port set")
            for name in ports:
                if module["ports"][name].get("direction") != base["ports"][name].get("direction"):
                    fail(f"L1: member {width}: port {name!r} direction differs")
            for name in cells:
                a = base["cells"][name]
                b = module["cells"][name]
                if a["type"] != b["type"]:
                    fail(f"L1: member {width}: cell {name!r} type differs")
                if set(a["connections"]) != set(b["connections"]):
                    fail(f"L1: member {width}: cell {name!r} port set differs")
                if set(a.get("parameters", {})) != set(b.get("parameters", {})):
                    fail(f"L1: member {width}: cell {name!r} parameter set differs")
        for port, (field, kind) in sorted(self.block["input_map"].items()):
            entry = base["ports"][port]
            if entry.get("direction") != "input":
                fail(f"L1: port {port!r} must be an input")
            if kind == "bool" and len(entry["bits"]) != 1:
                fail(f"L1: control port {port!r} is not one bit")
        for port, (field, kind) in sorted(self.block["output_map"].items()):
            entry = base["ports"][port]
            if entry.get("direction") != "output":
                fail(f"L1: port {port!r} must be an output")
            if kind == "bool" and len(entry["bits"]) != 1:
                fail(f"L1: control port {port!r} is not one bit")
        if len(base["ports"][CLK_PORT]["bits"]) != 1 or len(base["ports"][RST_PORT]["bits"]) != 1:
            fail(f"L1: {CLK_PORT!r}/{RST_PORT!r} are not one bit")
        for net, (field, kind) in sorted(self.block["state_map"].items()):
            for width, module in self.members.items():
                entry = module["netnames"].get(net)
                if entry is None:
                    fail(f"L1: member {width}: state net {net!r} is missing")
                nbits = len(entry["bits"])
                if kind == "bv1" and nbits != 1:
                    fail(f"L1: member {width}: {net!r} is not one bit")
                if kind == "bv2" and nbits < 2:
                    fail(f"L1: member {width}: {net!r} is not a multi-bit control word")
        if self.block["key"] == "fifo":
            self._check_fifo_structure()

    # -- L2 -----------------------------------------------------------------

    def _width_law(self) -> dict:
        law = {}
        base = self.members[self.widths[0]]
        for cell in sorted(base["cells"]):
            for key in sorted(base["cells"][cell].get("parameters", {})):
                if key not in WIDTH_KEYS:
                    continue
                values = [
                    parse_bin(self.members[w]["cells"][cell]["parameters"][key],
                              f"member {w}: {cell}.{key}")
                    for w in self.widths
                ]
                got = fit(values, self.widths)
                if got is None:
                    fail(f"L2: {cell}.{key} lengths {values} fit neither c nor k*DATA_W")
                if got[0] == "ambiguous":
                    fail(f"L2: {cell}.{key} lengths {values} are ambiguous (constant and k*DATA_W)")
                law[(cell, key)] = got
        return law

    def _word_law(self) -> dict:
        law = {}
        base = self.members[self.widths[0]]
        sources: list[tuple[str, str]] = [
            ("port", p) for p, e in sorted(base["ports"].items())
            if e.get("direction") == "input"
        ]
        sources += [("Q", n) for n, c in sorted(base["cells"].items()) if c["type"] == "$adff"]
        sources += [("Q", n) for n, c in sorted(base["cells"].items()) if c["type"] == "$dff"]
        sources += [("Y", n) for n, c in sorted(base["cells"].items())
                    if c["type"] not in FIFO_REG_CELLS]
        for kind, name in sources:
            values = []
            for w in self.widths:
                module = self.members[w]
                if kind == "port":
                    values.append(len(module["ports"][name].get("bits", [])))
                else:
                    values.append(len(module["cells"][name]["connections"][kind]))
            got = fit(values, self.widths)
            if got is None:
                fail(f"L2: word {kind}:{name} lengths {values} fit neither c nor k*DATA_W")
            if got[0] == "ambiguous":
                fail(f"L2: word {kind}:{name} lengths {values} are ambiguous")
            law[(kind, name)] = got
        return law

    def cell_class(self, cell: str) -> tuple[str, int]:
        for key in ("WIDTH", "A_WIDTH", "B_WIDTH", "Y_WIDTH", "S_WIDTH"):
            if (cell, key) in self.wlaw:
                return self.wlaw[(cell, key)]
        fail(f"L3: cell {cell!r} has no width parameter")

    def port_class(self, cell: str, port: str) -> tuple[str, int]:
        """Class of one cell port, derived from the cell's width parameters (L3)."""
        entry = self.members[self.widths[0]]["cells"][cell]
        ctype = entry["type"]
        params = entry.get("parameters", {})
        if ctype == "$adff":
            table = {"D": self.wlaw[(cell, "WIDTH")], "Q": self.wlaw[(cell, "WIDTH")],
                     "ARST": ("ctrl", 1), "CLK": ("ctrl", 1)}
        elif ctype == "$dff":
            table = {"D": self.wlaw[(cell, "WIDTH")], "Q": self.wlaw[(cell, "WIDTH")],
                     "CLK": ("ctrl", 1)}
        elif ctype == "$mux":
            table = {"A": self.wlaw[(cell, "WIDTH")], "B": self.wlaw[(cell, "WIDTH")],
                     "Y": self.wlaw[(cell, "WIDTH")], "S": ("ctrl", 1)}
        elif ctype == "$pmux":
            wcls = self.wlaw[(cell, "WIDTH")]
            sw = parse_bin(params["S_WIDTH"], f"{cell}.S_WIDTH")
            if port == "B" and wcls[0] == "data":
                table = {"A": wcls, "Y": wcls, "S": ("ctrl", sw)}
                table["B"] = ("data", wcls[1] * sw)
            else:
                table = {"A": wcls, "Y": wcls, "B": ("ctrl", sw * wcls[1]),
                         "S": ("ctrl", sw)}
        elif ctype == "$eq":
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "B": self.wlaw[(cell, "B_WIDTH")],
                     "Y": ("ctrl", 1)}
        elif ctype in ("$lt", "$le", "$gt", "$ge"):
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "B": self.wlaw[(cell, "B_WIDTH")],
                     "Y": ("ctrl", 1)}
        elif ctype in ("$add", "$sub", "$mul"):
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "B": self.wlaw[(cell, "B_WIDTH")],
                     "Y": self.wlaw[(cell, "Y_WIDTH")]}
        elif ctype in ("$and", "$or", "$xor", "$xnor"):
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "B": self.wlaw[(cell, "B_WIDTH")],
                     "Y": self.wlaw[(cell, "Y_WIDTH")]}
        elif ctype == "$reduce_bool":
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "Y": ("ctrl", 1)}
        elif ctype in ("$not", "$neg"):
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "Y": self.wlaw[(cell, "Y_WIDTH")]}
        elif ctype == "$logic_not":
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "Y": self.wlaw[(cell, "Y_WIDTH")]}
        else:
            fail(f"L3: no width rule for cell type {ctype!r} at {cell!r}")
        if port not in table:
            fail(f"L3: cell {cell!r} ({ctype}) has no width rule for port {port!r}")
        return table[port]

    # -- L8-L10 (the sync_fifo block) ---------------------------------------

    def _check_fifo_structure(self) -> None:
        self.fifo_info: dict[int, dict] = {
            width: self._fifo_analyze(width) for width in self.widths
        }

    def _fifo_analyze(self, width: int) -> dict:
        """Resolve the frozen fifo name map and check L8-L10 on one member.

        Everything the renderer needs is derived here from the JSON alone: the
        producers, the register/array fold, `push`/`pop`, and the L9 check of
        each `$dff` word's next-state cone.  Any violation raises `Refusal`.
        """
        module = self.members[width]
        cells = module["cells"]
        ports = module["ports"]
        netnames = module["netnames"]
        depth = self.depth
        what = f"member {width}"

        def const_int(bits: list):
            """Integer value of an all-literal connection word (`x`/`z`: None)."""
            if not all(isinstance(b, str) for b in bits):
                return None
            if not all(b in "01" for b in bits):
                return None
            return sum(int(b) << i for i, b in enumerate(bits))

        producers: dict = {}
        words: dict = {}
        for name, entry in ports.items():
            if entry.get("direction") != "input":
                continue
            words[tuple(entry["bits"])] = ("port", name)
            for idx, bit in enumerate(entry["bits"]):
                producers[bit] = ("port", name, idx)
        for name, cell in cells.items():
            if cell["type"] in FIFO_REG_CELLS:
                bits = cell["connections"]["Q"]
                words[tuple(bits)] = ("reg", name)
                for idx, bit in enumerate(bits):
                    producers[bit] = ("reg", name, idx)
            else:
                bits = cell["connections"]["Y"]
                words[tuple(bits)] = ("cell", name)
                for idx, bit in enumerate(bits):
                    producers[bit] = ("cell", name, idx)

        reg: dict[str, tuple[str, str, int]] = {}
        array: dict[str, int] = {}
        field_cell: dict[str, str] = {}
        for name, cell in sorted(cells.items()):
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype == "$adff":
                q = conns["Q"]
                hits = sorted(n for n in netnames
                              if n in FIFO_STATE_MAP and netnames[n].get("bits") == q)
                if len(hits) != 1:
                    fail(f"L1: {what}: $adff {name!r} Q bits {q} name "
                         f"{len(hits)} frozen state nets {hits}")
                field, kind = FIFO_STATE_MAP[hits[0]]
                if field in field_cell:
                    fail(f"L1: {what}: state field {field!r} is driven twice")
                if kind == "bv1" and len(q) != 1:
                    fail(f"L1: {what}: counter {field!r} is not one bit")
                if kind == "bv2" and len(q) < 2:
                    fail(f"L11: {what}: {field!r} is not a multi-bit control word")
                if self.cell_class(name) != ("ctrl", len(q)):
                    fail(f"L8: {what}: control register {name!r} has class "
                         f"{self.cell_class(name)}")
                reg[name] = (field, kind, len(q))
                field_cell[field] = name
            elif ctype == "$dff":
                q = conns["Q"]
                if set(conns) != {"CLK", "D", "Q"}:
                    fail(f"L8: {what}: $dff {name!r} has ports {sorted(conns)} "
                         f"(a $dff carries no reset)")
                if conns["CLK"] != ports[CLK_PORT]["bits"]:
                    fail(f"L8: {what}: $dff {name!r} is not on the frozen clock")
                if parse_bin(params["CLK_POLARITY"], f"{what}: {name}.CLK_POLARITY") != 1:
                    fail(f"L8: {what}: $dff {name!r} is not rising-edge")
                if self.cell_class(name)[0] != "data":
                    fail(f"L8: {what}: $dff {name!r} is not a payload word")
                named = sorted(n for n in netnames
                               if FIFO_ARRAY_PLAIN_REGEX.match(n)
                               and netnames[n].get("bits") == q)
                if not named:
                    fail(f"L9: {what}: $dff {name!r} Q bits {q} are not a "
                         f"declared array word mem[k]")
                indices = {int(FIFO_ARRAY_PLAIN_REGEX.match(n).group(1)) for n in named}
                if len(indices) != 1:
                    fail(f"L9: {what}: $dff {name!r} aliases several array words {sorted(indices)}")
                k = indices.pop()
                # The contract's `mem[k][DATA_W-1:0]` form must exist for the
                # same index (the escaped alias of the D-side of the element).
                ranged = sorted(n for n in netnames
                                if FIFO_ARRAY_REGEX.match(n)
                                and int(FIFO_ARRAY_REGEX.match(n).group(1)) == k)
                if not ranged:
                    fail(f"L9: {what}: no netname mem[{k}][DATA_W-1:0] for the array word")
                if not 0 <= k < depth:
                    fail(f"L9: {what}: array word index {k} is outside [0:{depth})")
                if k in array.values():
                    fail(f"L9: {what}: array word {k} is driven twice")
                array[name] = k
                reg[name] = (FIFO_ARRAY_FIELD, "data", len(q))
        for field in ("head", "tail", "count"):
            if field not in field_cell:
                fail(f"L1: {what}: no $adff drives the state field {field!r}")
        if set(array.values()) != set(range(depth)):
            fail(f"L9: {what}: array words {sorted(array.values())} != "
                 f"{list(range(depth))}")

        # Register parameters, signedness and the frozen clock/reset ports.
        for name, cell in sorted(cells.items()):
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype == "$adff":
                if conns["ARST"] != ports[RST_PORT]["bits"]:
                    fail(f"L8: {what}: $adff {name!r} ARST is not the frozen {RST_PORT!r}")
                if conns["CLK"] != ports[CLK_PORT]["bits"]:
                    fail(f"L8: {what}: $adff {name!r} is not on the frozen clock")
                if parse_bin(params["ARST_POLARITY"], f"{what}: {name}.ARST_POLARITY") != 0:
                    fail(f"L8: {what}: $adff {name!r} is not active-low")
                if parse_bin(params["CLK_POLARITY"], f"{what}: {name}.CLK_POLARITY") != 1:
                    fail(f"L8: {what}: $adff {name!r} is not rising-edge")
                if any(ch != "0" for ch in params["ARST_VALUE"]):
                    fail(f"L7: {what}: $adff {name!r} ARST_VALUE is not all-zero")
            elif ctype in PAYLOAD_ARITHMETIC:
                for key in ("A_SIGNED", "B_SIGNED"):
                    if key in params and parse_bin(params[key], f"{what}: {name}.{key}") != 0:
                        fail(f"L11: {what}: {name!r}.{key} is signed")

        # `push = in_valid & in_ready`, found structurally, never by name.
        def and_of(x: list, y: list) -> str:
            hits = [
                n for n, c in cells.items()
                if c["type"] == "$and"
                and {tuple(c["connections"]["A"]), tuple(c["connections"]["B"])}
                == {tuple(x), tuple(y)}
                and len(c["connections"]["Y"]) == 1
            ]
            if len(hits) != 1:
                fail(f"L9: {what}: {len(hits)} $and cells compute the frozen gate")
            return cells[hits[0]]["connections"]["Y"][0]

        push_bit = and_of(ports["in_valid"]["bits"], ports["in_ready"]["bits"])
        pop_bit = and_of(ports["out_ready"]["bits"], ports["out_valid"]["bits"])

        # L9: each word's D cone is the canonical write pattern, checked by
        # evaluating the cone under push = 0, push = 1 with tail = k and with
        # tail = j != k.  The `$eq x 0 = $not x` equivalence and either arm
        # order are handled by the evaluator, not by string matching.
        def data_tree(bits: list, stack: frozenset):
            cw = const_int(bits)
            if cw is not None:
                return ("const", cw)
            src = words.get(tuple(bits))
            if src is None:
                fail(f"L4: {what}: {bits} is not a whole word")
            kind, name = src
            if kind == "port":
                return ("in", name)
            if kind == "reg":
                field, _rk, _size = reg[name]
                if field == FIFO_ARRAY_FIELD:
                    return ("mem", array[name])
                return ("reg", field)
            if name in stack:
                fail(f"L4: {what}: combinational cycle through {name!r}")
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            if ctype == "$mux":
                return ("mux", conns["S"][0],
                        data_tree(conns["B"], stack | {name}),
                        data_tree(conns["A"], stack | {name}))
            if ctype == "$pmux":
                params = cell["parameters"]
                sw = parse_bin(params["S_WIDTH"], f"{what}: {name}.S_WIDTH")
                w = parse_bin(params["WIDTH"], f"{what}: {name}.WIDTH")
                acc = data_tree(conns["A"], stack | {name})
                for i in reversed(range(sw)):
                    arm = conns["B"][i * w:(i + 1) * w]
                    acc = ("mux", conns["S"][i], data_tree(arm, stack | {name}), acc)
                return acc
            fail(f"L5: {what}: the data cone of {name!r} goes through {ctype}")

        def eval_word(bits: list, fieldvals: dict):
            cw = const_int(bits)
            if cw is not None:
                return cw
            src = words.get(tuple(bits))
            if src is None or src[0] != "reg":
                return None
            field = reg[src[1]][0]
            return fieldvals.get(field)

        def eval_bool(bit, bitvals: dict, fieldvals: dict, fuel: int = 64):
            if fuel == 0:
                return None
            if isinstance(bit, str):
                return bit == "1" if bit in "01" else None
            if bit in bitvals:
                return bitvals[bit]
            prod = producers.get(bit)
            if prod is None:
                return None
            kind, name, idx = prod
            if kind == "reg":
                field = reg[name][0]
                if field in fieldvals:
                    return ((fieldvals[field] >> idx) & 1) == 1
                return None
            if kind != "cell":
                return None
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            if ctype == "$not":
                v = eval_bool(conns["A"][0], bitvals, fieldvals, fuel - 1)
                return None if v is None else not v
            if ctype == "$and":
                a = eval_bool(conns["A"][0], bitvals, fieldvals, fuel - 1)
                b = eval_bool(conns["B"][0], bitvals, fieldvals, fuel - 1)
                return None if a is None or b is None else (a and b)
            if ctype in ("$eq", "$lt"):
                av = eval_word(conns["A"], fieldvals)
                bv = eval_word(conns["B"], fieldvals)
                if av is None or bv is None:
                    return None
                return av == bv if ctype == "$eq" else av < bv
            if ctype == "$reduce_bool":
                av = eval_word(conns["A"], fieldvals)
                return None if av is None else av != 0
            return None

        def eval_tree(tree, bitvals: dict, fieldvals: dict):
            if tree[0] == "mux":
                s = eval_bool(tree[1], bitvals, fieldvals)
                if s is None:
                    return None
                return eval_tree(tree[2] if s else tree[3], bitvals, fieldvals)
            return tree

        for name, k in sorted(array.items(), key=lambda kv: kv[1]):
            tree = data_tree(cells[name]["connections"]["D"], frozenset())
            rst_bit = ports[RST_PORT]["bits"][0]
            if eval_tree(tree, {rst_bit: False}, {}) != ("mem", k):
                fail(f"L9: {what}: word {k} is not held when rst_n is low")
            if eval_tree(tree, {rst_bit: True, push_bit: False}, {}) != ("mem", k):
                fail(f"L9: {what}: word {k} does not hold itself when push is low")
            if eval_tree(tree, {rst_bit: True, push_bit: True},
                         {"tail": k}) != ("in", "in_data"):
                fail(f"L9: {what}: word {k} is not written from in_data when "
                     f"push and tail = {k}")
            for other in range(depth):
                if other != k and eval_tree(tree, {rst_bit: True, push_bit: True},
                                            {"tail": other}) != ("mem", k):
                    fail(f"L9: {what}: word {k} is overwritten when tail = {other}")

        return {
            "module": module,
            "const_int": const_int,
            "producers": producers,
            "words": words,
            "reg": reg,
            "array": array,
            "field_cell": field_cell,
            "push_bit": push_bit,
            "pop_bit": pop_bit,
        }

    # -- L3 -----------------------------------------------------------------

    def _check_derived_lengths(self) -> None:
        for width in self.widths:
            module = self.members[width]
            for cell, entry in sorted(module["cells"].items()):
                ctype = entry["type"]
                params = entry.get("parameters", {})
                conns = entry["connections"]

                def p(key: str) -> int:
                    return parse_bin(params[key], f"member {width}: {cell}.{key}")

                if ctype == "$adff":
                    expect = {"D": p("WIDTH"), "Q": p("WIDTH"), "ARST": 1, "CLK": 1}
                elif ctype == "$dff":
                    expect = {"D": p("WIDTH"), "Q": p("WIDTH"), "CLK": 1}
                elif ctype == "$mux":
                    expect = {"A": p("WIDTH"), "B": p("WIDTH"), "Y": p("WIDTH"), "S": 1}
                elif ctype == "$pmux":
                    expect = {"A": p("WIDTH"), "Y": p("WIDTH"),
                              "B": p("S_WIDTH") * p("WIDTH"), "S": p("S_WIDTH")}
                elif ctype == "$eq":
                    expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": 1}
                elif ctype in ("$lt", "$le", "$gt", "$ge"):
                    expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": 1}
                elif ctype in ("$add", "$sub"):
                    if p("Y_WIDTH") != max(p("A_WIDTH"), p("B_WIDTH")):
                        fail(f"L3: member {width}: {cell}.Y_WIDTH {p('Y_WIDTH')} != "
                             f"max(A_WIDTH, B_WIDTH)")
                    expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": p("Y_WIDTH")}
                elif ctype in ("$and", "$or", "$xor", "$xnor"):
                    expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": p("Y_WIDTH")}
                elif ctype == "$reduce_bool":
                    expect = {"A": p("A_WIDTH"), "Y": 1}
                elif ctype in ("$not", "$logic_not"):
                    expect = {"A": p("A_WIDTH"), "Y": p("Y_WIDTH")}
                else:
                    fail(f"unsupported cell type {ctype!r} at cell {cell!r}")
                if set(conns) != set(expect):
                    fail(f"L3: member {width}: cell {cell!r} ports {sorted(conns)} "
                         f"have no width rule {sorted(expect)}")
                for port, want in expect.items():
                    if len(conns[port]) != want:
                        fail(f"L3: member {width}: {cell}.{port} has "
                             f"{len(conns[port])} bits, the law says {want}")

    # -- L5 -----------------------------------------------------------------

    def _check_payload_arithmetic(self) -> None:
        base = self.members[self.widths[0]]
        for cell in sorted(base["cells"]):
            ctype = base["cells"][cell]["type"]
            if ctype not in PAYLOAD_ARITHMETIC:
                continue
            for port in sorted(base["cells"][cell]["connections"]):
                cls = self.port_class(cell, port)
                if cls[0] == "data":
                    fail(f"L5: data-class port {cell}.{port} on a {ctype} cell")

    # -- census -------------------------------------------------------------

    def census(self, width: int) -> dict[str, int]:
        counts: dict[str, int] = {}
        module = self.members[width]
        for cell, entry in module["cells"].items():
            for port in entry["connections"]:
                cls, k = self.port_class(cell, port)
                key = f"data_{k}" if cls == "data" else f"ctrl_{k}"
                counts[key] = counts.get(key, 0) + 1
        return counts

    def width_census(self, width: int) -> dict[str, int]:
        """Census of the cell *width parameters*, as in the contract's table."""
        counts: dict[str, int] = {}
        module = self.members[width]
        for cell, entry in module["cells"].items():
            for key, _raw in sorted(entry.get("parameters", {}).items()):
                if key in WIDTH_KEYS:
                    cls, k = self.wlaw[(cell, key)]
                    label = f"data_{k}" if cls == "data" else f"ctrl_{k}"
                    counts[label] = counts.get(label, 0) + 1
        return counts

    # -- emission (L4, L6, L7) ----------------------------------------------

    def _render_body(self, width: int) -> str:
        if self.block["key"] == "fifo":
            return self._render_body_fifo(width)
        return self._render_body_skid(width)

    def _render_body_skid(self, width: int) -> str:
        module = self.members[width]
        # The family law is the source of truth; the member data only supplies
        # the netlist topology and the net numbers.
        words: dict[tuple, tuple[str, str]] = {}
        producers: dict[object, tuple] = {}
        for name, entry in module["ports"].items():
            if entry.get("direction") == "input":
                words[tuple(entry["bits"])] = ("port", name)
                for idx, bit in enumerate(entry["bits"]):
                    producers[bit] = ("input", name, idx)
        for name, cell in module["cells"].items():
            key = "Q" if cell["type"] == "$adff" else "Y"
            words[tuple(cell["connections"][key])] = (key, name)
            for idx, bit in enumerate(cell["connections"][key]):
                producers[bit] = (key, name, idx)
        memo: dict[tuple, str] = {}

        def state_field(bits: list) -> str:
            for net, entry in module["netnames"].items():
                if net in STATE_MAP and entry.get("bits") == list(bits):
                    return STATE_MAP[net][0]
            fail(f"L4: register bits {bits} have no name in the frozen state map")

        def state_class(field: str) -> str:
            for _net, (name, kind) in STATE_MAP.items():
                if name == field:
                    return "ctrl" if kind == "bool" else "data"
            fail(f"internal: unknown state field {field!r}")

        def bit_leaf(bit, stack: frozenset) -> str:
            if isinstance(bit, str):
                if bit == "0":
                    return "false"
                if bit == "1":
                    return "true"
                fail(f"x/z connection constant {bit!r}")
            if bit not in producers:
                fail(f"net bit {bit} is undriven")
            kind, name, idx = producers[bit]
            if kind == "input":
                field, klass = INPUT_MAP[name]
                if klass != "bool":
                    fail(f"L4: control bit taken from the data port {name!r}")
                return f"i.{field}"
            if kind == "Q":
                field = state_field([bit])
                if state_class(field) != "ctrl":
                    fail(f"L4: control bit taken from the data register {field!r}")
                return f"s.{field}"
            if kind == "Y":
                if self.cell_class(name)[0] != "ctrl":
                    fail(f"L4: control bit taken from the data cell {name!r}")
                if name in stack:
                    fail(f"L4: combinational cycle through cell {name!r}")
                if (name, idx) not in memo:
                    memo[(name, idx)] = ctrl_cell(name, stack | {name})
                return memo[(name, idx)]
            fail(f"internal: unknown producer {kind!r}")

        def ctrl_word(bits: list, stack: frozenset) -> str:
            if len(bits) != 1:
                fail(f"L4: control word of {len(bits)} bits")
            return bit_leaf(bits[0], stack)

        def ctrl_cell(name: str, stack: frozenset) -> str:
            cell = module["cells"][name]
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype == "$mux":
                select = bit_leaf(conns["S"][0], stack)
                if_true = ctrl_word(conns["B"], stack)
                if_false = ctrl_word(conns["A"], stack)
                return f"(if {select} then {if_true} else {if_false})"
            if ctype == "$pmux":
                s_width = parse_bin(params["S_WIDTH"], f"{name}.S_WIDTH")
                acc = ctrl_word(conns["A"], stack)
                for i in reversed(range(s_width)):
                    select = bit_leaf(conns["S"][i], stack)
                    acc = f"(if {select} then {ctrl_word(conns['B'][i:i + 1], stack)} else {acc})"
                return acc
            if ctype == "$eq":
                parts = [
                    f"({bit_leaf(a, stack)} == {bit_leaf(b, stack)})"
                    for a, b in zip(conns["A"], conns["B"])
                ]
                return "(" + " && ".join(parts) + ")"
            if ctype == "$not":
                return f"(!{bit_leaf(conns['A'][0], stack)})"
            if ctype == "$logic_not":
                parts = [bit_leaf(a, stack) for a in conns["A"]]
                return "(!(" + " || ".join(parts) + "))"
            fail(f"L5: control cell {ctype!r} at {name!r}")

        def data_chunks(bits: list, k: int, stack: frozenset, what: str) -> list[str]:
            if k < 1 or len(bits) % k:
                fail(f"L4: {what}: {len(bits)} bits are not {k} whole words")
            size = len(bits) // k
            out: list[str] = []
            for i in range(k):
                block = tuple(bits[i * size:(i + 1) * size])
                if any(isinstance(b, str) for b in block):
                    if any(b != "0" for b in block):
                        fail(f"L6: {what}: constant payload word is not all-zero")
                    out.append("BitVec.ofNat W 0")
                    continue
                source = words.get(block)
                if source is None:
                    fail(f"L4: {what}: block {i} is not a whole word in its own bit order")
                kind, name = source
                if kind == "port":
                    field, klass = INPUT_MAP[name]
                    if klass != "bits":
                        fail(f"L4: {what}: block {i} is the control port {name!r}")
                    out.append(f"i.{field}")
                elif kind == "Q":
                    field = state_field(list(block))
                    if state_class(field) != "data":
                        fail(f"L4: {what}: block {i} is the control register {field!r}")
                    out.append(f"s.{field}")
                else:
                    if self.cell_class(name)[0] != "data":
                        fail(f"L4: {what}: block {i} is the control cell {name!r}")
                    if name in stack:
                        fail(f"L4: combinational cycle through cell {name!r}")
                    if (name, i) not in memo:
                        memo[(name, i)] = data_cell(name, stack | {name})
                    out.append(memo[(name, i)])
            return out

        def data_word(bits: list, stack: frozenset, what: str) -> str:
            return data_chunks(bits, 1, stack, what)[0]

        def data_cell(name: str, stack: frozenset) -> str:
            cell = module["cells"][name]
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype in PAYLOAD_ARITHMETIC:
                fail(f"L5: data-class {ctype!r} at cell {name!r}")
            _cls, k = self.cell_class(name)
            if ctype == "$mux":
                if_false = data_word(conns["A"], stack, f"{name}.A")
                if_true = data_word(conns["B"], stack, f"{name}.B")
                select = bit_leaf(conns["S"][0], stack)
                return f"(if {select} then {if_true} else {if_false})"
            if ctype == "$pmux":
                s_width = parse_bin(params["S_WIDTH"], f"{name}.S_WIDTH")
                acc = data_word(conns["A"], stack, f"{name}.A")
                arms = data_chunks(conns["B"], s_width * k, stack, f"{name}.B")
                for i in reversed(range(s_width)):
                    select = bit_leaf(conns["S"][i], stack)
                    acc = f"(if {select} then {arms[i]} else {acc})"
                return acc
            fail(f"L5: data cell {ctype!r} at {name!r}")

        def register(field: str) -> tuple[dict, str, str]:
            for name, cell in module["cells"].items():
                if cell["type"] != "$adff":
                    continue
                if state_field(cell["connections"]["Q"]) == field:
                    return cell, name, ("ctrl" if state_class(field) == "ctrl" else "data")
            fail(f"no $adff drives the state field {field!r}")

        def step_field(field: str) -> str:
            cell, name, klass = register(field)
            params = cell["parameters"]
            polarity = parse_bin(params["ARST_POLARITY"], f"{name}.ARST_POLARITY")
            arst = params["ARST_VALUE"]
            if klass == "ctrl":
                data = bit_leaf(cell["connections"]["D"][0], frozenset())
                value = "true" if arst[-1] == "1" else "false"
            else:
                _cls, k = self.cell_class(name)
                data = data_word(cell["connections"]["D"], frozenset(), f"{name}.D")
                if any(ch != "0" for ch in arst):
                    fail(f"L7: {name}: data-class ARST_VALUE is not all-zero")
                value = "BitVec.ofNat W 0"
            # ARST_POLARITY = 0 => active-low `rst_n`: reset when rst_n is false.
            return f"(if rst_n then {data} else {value})" if polarity == 0 \
                else f"(if rst_n then {value} else {data})"

        body = ",\n    ".join(f"{field} := {step_field(field)}" for field in STATE_ORDER)
        out_valid = bit_leaf(module["ports"]["out_valid"]["bits"][0], frozenset())
        out_data = data_word(module["ports"]["out_data"]["bits"], frozenset(), "out_data")
        in_ready = bit_leaf(module["ports"]["in_ready"]["bits"][0], frozenset())
        init_body = ",\n    ".join(
            f"{field} := {'false' if state_class(field) == 'ctrl' else 'BitVec.ofNat W 0'}"
            for field in STATE_ORDER
        )
        return (
            f"def step {{W : Nat}} (s : RtlSkidState (BitVec W)) (rst_n : Bool)\n"
            f"    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=\n"
            f"  {{ {body} }}\n"
            f"\n"
            f"def out {{W : Nat}} (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=\n"
            f"  {{ outValid := {out_valid}\n"
            f"    outData := if {out_valid} then some ({out_data}) else none\n"
            f"    inReady := {in_ready} }}\n"
            f"\n"
            f"def init (W : Nat) : RtlSkidState (BitVec W) :=\n"
            f"  {{ {init_body} }}"
        )

    def _render_body_fifo(self, width: int) -> str:
        """Render the `sync_fifo` template at a symbolic `DATA_W`.

        Control words follow L11: `$add`/`$sub` are `BitVec c` arithmetic,
        `$eq` is a bitwise conjunction, `$lt` an unsigned `toNat` comparison
        against the literal, `$reduce_bool` a `decide (0 < x.toNat)`, and 1-bit
        control stays `Bool`.  The 1-bit `head_q`/`tail_q` counters are
        `BitVec 1`, so their use as a mux select is `s.head = 1` (L11).  The
        array field is the canonical `Function.update` at `tail`, which is
        sound only because L9 checked each `$dff` word's cone.
        """
        info = self.fifo_info[width] if hasattr(self, "fifo_info") \
            else self._fifo_analyze(width)
        module = info["module"]
        cells = module["cells"]
        ports = module["ports"]
        reg = info["reg"]
        array = info["array"]
        producers = info["producers"]
        words = info["words"]
        push_bit = info["push_bit"]
        pop_bit = info["pop_bit"]
        const_int = info["const_int"]
        depth = self.depth
        n = depth - 1
        memo: dict = {}
        what = f"member {width}"

        def bool_bit(bit, stack: frozenset, use_alias: bool = True) -> str:
            if isinstance(bit, str):
                if bit == "0":
                    return "false"
                if bit == "1":
                    return "true"
                fail(f"L10: x/z connection constant {bit!r} in a control position")
            if use_alias and bit == push_bit:
                return "push"
            if use_alias and bit == pop_bit:
                return "pop"
            prod = producers.get(bit)
            if prod is None:
                fail(f"L4: net bit {bit} is undriven")
            kind, name, idx = prod
            if kind == "port":
                field, klass = FIFO_INPUT_MAP[name]
                if klass != "bool":
                    fail(f"L11: control bit taken from the data port {name!r}")
                return "rst_n" if name == RST_PORT else f"i.{field}"
            if kind == "reg":
                field, rk, _size = reg[name]
                if rk == "bool":
                    return f"s.{field}"
                if rk == "bv1":
                    return f"(s.{field} = 1)"
                fail(f"L11: a single bit of the {rk} register {field!r} is not a Bool")
            cell = cells[name]
            if cell["type"] not in BOOL_CELLS:
                fail(f"L11: control bit taken from the {cell['type']} cell {name!r}")
            if name in stack:
                fail(f"L4: combinational cycle through {name!r}")
            key = ("b", name, idx)
            if key not in memo:
                memo[key] = bool_cell(name, stack | {name})
            return memo[key]

        def bool_cell(name: str, stack: frozenset) -> str:
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype == "$eq":
                parts: list[str] = []
                for a, b in zip(conns["A"], conns["B"]):
                    lhs = bool_bit(a, stack)
                    if isinstance(b, str):
                        if b == "1":
                            parts.append(lhs)
                        elif b == "0":
                            parts.append(f"(!{lhs})")
                        else:
                            fail(f"L10: x/z constant in the $eq {name!r}")
                    else:
                        parts.append(f"({lhs} == {bool_bit(b, stack)})")
                return "(" + " && ".join(parts) + ")"
            if ctype == "$and":
                if len(conns["A"]) != 1 or len(conns["B"]) != 1:
                    fail(f"L11: {name!r}: only 1-bit $and is supported")
                return f"({bool_bit(conns['A'][0], stack)} && {bool_bit(conns['B'][0], stack)})"
            if ctype == "$not":
                return f"(!{bool_bit(conns['A'][0], stack)})"
            if ctype == "$logic_not":
                parts = [bool_bit(a, stack) for a in conns["A"]]
                return "(!(" + " || ".join(parts) + "))"
            if ctype == "$lt":
                lhs = bv_word(conns["A"], stack, f"{name}.A")
                k = const_int(conns["B"])
                if k is None:
                    fail(f"L11: {name!r}: $lt.B is not a literal")
                return f"decide ({lhs}.toNat < {k})"
            if ctype == "$reduce_bool":
                lhs = bv_word(conns["A"], stack, f"{name}.A")
                return f"decide (0 < {lhs}.toNat)"
            fail(f"L11: control cell {ctype!r} at {name!r}")

        def bv_cell(name: str, stack: frozenset) -> str:
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype == "$mux":
                select = bool_bit(conns["S"][0], stack)
                if_true = bv_word(conns["B"], stack, f"{name}.B")
                if_false = bv_word(conns["A"], stack, f"{name}.A")
                return f"(if {select} then {if_true} else {if_false})"
            if ctype == "$pmux":
                s_width = parse_bin(params["S_WIDTH"], f"{what}: {name}.S_WIDTH")
                w = parse_bin(params["WIDTH"], f"{what}: {name}.WIDTH")
                acc = bv_word(conns["A"], stack, f"{name}.A")
                for i in reversed(range(s_width)):
                    select = bool_bit(conns["S"][i], stack)
                    arm = bv_word(conns["B"][i * w:(i + 1) * w], stack,
                                  f"{name}.B[{i}]")
                    acc = f"(if {select} then {arm} else {acc})"
                return acc
            if ctype in ("$add", "$sub"):
                y_width = parse_bin(params["Y_WIDTH"], f"{what}: {name}.Y_WIDTH")
                lhs = bv_word(conns["A"], stack, f"{name}.A")
                rhs_const = const_int(conns["B"])
                if rhs_const is not None:
                    rhs = str(rhs_const)
                elif len(conns["B"]) == y_width:
                    rhs = bv_word(conns["B"], stack, f"{name}.B")
                else:
                    fail(f"L11: {name!r}: zero-extension of a non-constant operand")
                return f"({lhs} {'+' if ctype == '$add' else '-'} {rhs})"
            fail(f"L11: control cell {ctype!r} at {name!r}")

        def bv_word(bits: list, stack: frozenset, what_: str) -> str:
            cw = const_int(bits)
            if cw is not None:
                return str(cw)
            src = words.get(tuple(bits))
            if src is None:
                fail(f"L4: {what_}: {bits} is not a whole word")
            kind, name = src
            if kind == "port":
                fail(f"L11: {what_}: the port {name!r} is not a control word")
            if kind == "reg":
                field, rk, _size = reg[name]
                if rk == "data":
                    fail(f"L11: {what_}: the payload register {field!r} is not control")
                return f"s.{field}"
            if self.cell_class(name)[0] != "ctrl":
                fail(f"L11: {what_}: {name!r} is not a control word")
            if name in stack:
                fail(f"L4: combinational cycle through {name!r}")
            key = ("w", name)
            if key not in memo:
                memo[key] = bv_cell(name, stack | {name})
            return memo[key]

        def complement_of(a, b) -> bool:
            """`a` is the literal complement of `b`: `$not b` or `$eq b 0`."""
            if isinstance(a, str) or isinstance(b, str):
                return False
            prod = producers.get(a)
            if prod is None or prod[0] != "cell":
                return False
            cell = cells[prod[1]]
            if cell["type"] == "$not":
                return cell["connections"]["A"] == [b]
            if cell["type"] == "$eq":
                conns = cell["connections"]
                if conns["A"] == [b] and const_int(conns["B"]) == 0:
                    return True
                if conns["B"] == [b] and const_int(conns["A"]) == 0:
                    return True
            return False

        def data_cell(name: str, stack: frozenset) -> str:
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype in PAYLOAD_ARITHMETIC:
                fail(f"L5: data-class {ctype!r} at cell {name!r}")
            if ctype == "$mux":
                select = bool_bit(conns["S"][0], stack)
                if_true = data_word(conns["B"], stack, f"{name}.B")
                if_false = data_word(conns["A"], stack, f"{name}.A")
                return f"(if {select} then {if_true} else {if_false})"
            if ctype == "$pmux":
                s_width = parse_bin(params["S_WIDTH"], f"{what}: {name}.S_WIDTH")
                w = parse_bin(params["WIDTH"], f"{what}: {name}.WIDTH")
                arms = [conns["B"][i * w:(i + 1) * w] for i in range(s_width)]
                default = conns["A"]
                if any(isinstance(b, str) for b in default):
                    if not all(isinstance(b, str) and b in "xz" for b in default):
                        fail(f"L10: {name!r}: the default arm mixes x/z and nets")
                    # L10: the dead default is dropped only when the selects are
                    # a literal and its complement (hence exhaustive).
                    if s_width != 2:
                        fail(f"L10: {name!r}: an x default needs a two-way $pmux")
                    s0, s1 = conns["S"]
                    if complement_of(s1, s0):
                        pos, neg = 0, 1
                    elif complement_of(s0, s1):
                        pos, neg = 1, 0
                    else:
                        fail(f"L10: {name!r}: the x default is not dead "
                             f"(selects are not complementary literals)")
                    arm_pos = data_word(arms[pos], stack, f"{name}.B[{pos}]")
                    arm_neg = data_word(arms[neg], stack, f"{name}.B[{neg}]")
                    return (f"(if {bool_bit(conns['S'][pos], stack)} then "
                            f"{arm_pos} else {arm_neg})")
                acc = data_word(default, stack, f"{name}.A")
                for i in reversed(range(s_width)):
                    select = bool_bit(conns["S"][i], stack)
                    acc = f"(if {select} then {data_word(arms[i], stack, f'{name}.B[{i}]')} else {acc})"
                return acc
            fail(f"L5: data cell {ctype!r} at {name!r}")

        def data_word(bits: list, stack: frozenset, what_: str) -> str:
            cw = const_int(bits)
            if cw is not None:
                if cw != 0:
                    fail(f"L6: {what_}: constant payload word {cw} is not all-zero")
                return "BitVec.ofNat W 0"
            src = words.get(tuple(bits))
            if src is None:
                fail(f"L4: {what_}: {bits} is not a whole word")
            kind, name = src
            if kind == "port":
                field, klass = FIFO_INPUT_MAP[name]
                if klass != "data":
                    fail(f"L4: {what_}: the control port {name!r} is not a payload word")
                return f"i.{field}"
            if kind == "reg":
                if name in array:
                    return f"s.mem ⟨{array[name]}, by simp [fifoDepth]⟩"
                fail(f"L4: {what_}: the register {name!r} is not an array word")
            if self.cell_class(name)[0] != "data":
                fail(f"L5: {what_}: the control cell {name!r} is not a payload word")
            if name in stack:
                fail(f"L4: combinational cycle through {name!r}")
            key = ("w", name)
            if key not in memo:
                memo[key] = data_cell(name, stack | {name})
            return memo[key]

        push = bool_bit(push_bit, frozenset(), use_alias=False)
        pop = bool_bit(pop_bit, frozenset(), use_alias=False)

        def step_field(field: str, reset_value: str) -> str:
            name = info["field_cell"][field]
            data = bv_word(cells[name]["connections"]["D"], frozenset(), f"{field}.D")
            return f"(if rst_n then {data} else {reset_value})"

        head = step_field("head", "0")
        tail = step_field("tail", "0")
        count = step_field("count", "0")
        mem = (f"(if (rst_n && push) then Function.update s.mem "
               f"⟨s.tail.toNat % fifoDepth {n}, Nat.mod_lt _ (fifoDepth_pos {n})⟩ "
               f"i.inData else s.mem)")
        out_valid = bool_bit(ports["out_valid"]["bits"][0], frozenset())
        out_data = data_word(ports["out_data"]["bits"], frozenset(), "out_data")
        in_ready = bool_bit(ports["in_ready"]["bits"][0], frozenset())
        return (
            f"def step {{W : Nat}} (s : GState W) (rst_n : Bool)\n"
            f"    (i : FifoInput (BitVec W)) : GState W :=\n"
            f"  let push := {push}\n"
            f"  let pop := {pop}\n"
            f"  {{ head := {head},\n"
            f"    tail := {tail},\n"
            f"    count := {count},\n"
            f"    mem := {mem} }}\n"
            f"\n"
            f"def out {{W : Nat}} (s : GState W) : FifoOutput (BitVec W) :=\n"
            f"  {{ outValid := {out_valid}\n"
            f"    outData := if {out_valid} then some ({out_data}) else none\n"
            f"    inReady := {in_ready} }}\n"
            f"\n"
            f"def init (W : Nat) : GState W :=\n"
            f"  {{ head := 0,\n"
            f"    tail := 0,\n"
            f"    count := 0,\n"
            f"    mem := fun _ => 0 }}"
        )

    def text(self, width: int) -> str:
        module = self.members[width]
        inventory: dict[str, int] = {}
        for cell in module["cells"].values():
            inventory[cell["type"]] = inventory.get(cell["type"], 0) + 1
        inv = ", ".join(f"{t} {inventory[t]}" for t in sorted(inventory))
        widths = ", ".join(str(w) for w in self.widths)
        counts = self.census(width)
        census = json.dumps(dict(sorted(counts.items())))
        lines = [
            "-- Generated by scripts/yosys_to_lean.py --width-symbol; DO NOT EDIT.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- family manifest: {rel(self.manifest_path)}",
            f"-- family: {self.module_name}, {self.wparam} in {{{widths}}} "
            f"({len(self.widths)} members)",
            f"-- source: {self.block['source']}",
            f"-- yosys: {YOSYS_VERSION}",
            f"-- pipeline: {self.pipeline}",
            f"-- module: {self.module_name}  parameter: {self.wparam} = W (symbolic)",
            f"-- cells: {len(module['cells'])} ({inv})",
            f"-- accepted cells: {self.block['accepted']}",
            f"-- width law: every cell width parameter ({', '.join(WIDTH_KEYS)}) and",
            f"-- every word source ({self.block['word_sources']}) is either",
            f"-- c for all family members or k*DATA_W, 1 <= k <= {DATA_K_MAX}; the law",
            "-- is fitted over the family, not typed by hand from one instance.",
            f"-- connection census (identical at every member): {census}",
            *self.block["notes"],
            "",
            f"import {self.block['imports'][0]}",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace {self.block['namespace']}",
            "",
            "open SilicaMine.Spec SilicaMine.Protocol",
            "",
        ]
        if self.block["key"] == "fifo":
            lines += [
                "/-- Generated state of `sync_fifo` at `DEPTH = 2` (Lean `N = 1`):",
                "1-bit pointers, a 2-bit occupancy counter and the two-word memory",
                "array.  The `$dff` words carry no reset; `mem` is a checked fold of",
                "them (L9), and `init` assigns zero by convention (L8). -/",
                "structure GState (W : Nat) where",
                "  /-- `head_q`, the read pointer. -/",
                "  head : BitVec 1",
                "  /-- `tail_q`, the write pointer. -/",
                "  tail : BitVec 1",
                "  /-- `count_q`, the occupancy. -/",
                "  count : BitVec 2",
                "  /-- `mem[0:1]`, folded from the two `$dff` words. -/",
                "  mem : Fin (fifoDepth 1) → BitVec W",
                "",
                "/-- Netlist-derived clock-edge transition at a symbolic data width:",
                "the `$adff` cones with the active-low reset, and the `$dff` memory",
                "with the checked canonical write (hold on reset, L8/L9). -/",
            ]
        else:
            lines += [
                "/-- Netlist-derived clock-edge transition at a symbolic data width.",
                "Every `$adff` contributes one state field; its asynchronous reset is",
                "applied per register from `ARST_POLARITY`/`ARST_VALUE` (`rst_n` is the",
                "frozen async-reset port). -/",
            ]
        lines.append(self._render_body(width))
        lines += ["", f"end {self.block['namespace']}", ""]
        return "\n".join(lines)

    # -- family checks ------------------------------------------------------

    def refusal_witness(self) -> tuple[bool, str]:
        """The fitted law must NOT fit the checked-in `DATA_W = 0` witness."""
        if not isinstance(self.refusal, dict) or "path" not in self.refusal:
            fail("manifest: missing 'refusal_witness'")
        path = ROOT / self.refusal["path"]
        try:
            raw = path.read_bytes()
        except OSError as exc:
            fail(f"{path}: cannot read the refusal witness: {exc}")
        digest = hashlib.sha256(raw).hexdigest()
        if digest != self.refusal.get("sha256"):
            fail(f"{rel(path)}: sha256 {digest} != manifest {self.refusal.get('sha256')}")
        module = json.loads(raw.decode("utf-8"))["modules"][self.module_name]
        defaults = module.get("parameter_default_values", {})
        zero = parse_bin(defaults.get(self.wparam, ""), f"{rel(path)}: {self.wparam}")
        if zero != 0:
            return True, f"{rel(path)}: {self.wparam} = {zero}, not the W = 0 witness"
        for (kind, name), (cls, k) in sorted(self.wordlaw.items()):
            if kind == "port":
                entry = module["ports"].get(name)
                if entry is None:
                    return True, f"the witness has no port {name!r}"
                observed = len(entry["bits"])
            else:
                entry = module["cells"].get(name)
                if entry is None:
                    return True, f"the witness has no cell {name!r}"
                observed = len(entry["connections"][kind])
            predicted = 0 if cls == "data" else k
            if observed != predicted:
                return True, (
                    f"{kind} {name!r} is {observed} bits, the law predicts "
                    f"{predicted} at DATA_W = 0"
                )
        return False, "the fitted law also fits DATA_W = 0"

    def family_report(self) -> dict:
        texts = {w: self.text(w) for w in self.widths}
        base_width = self.widths[0]
        base = texts[base_width]
        same = all(t == base for t in texts.values())
        counts = {w: self.census(w) for w in self.widths}
        census_ok = all(c == counts[base_width] for c in counts.values())
        census = counts[base_width]
        expected = self.block["census"]
        refused, why = self.refusal_witness()
        ok = (same and census_ok and refused and census == expected)
        lines = [
            f"family widths: {self.widths}",
            f"members: {len(self.widths)} (sha256 verified against the manifest)",
            f"width law: {len(self.wlaw)} cell width parameters and "
            f"{len(self.wordlaw)} word sources fitted (c or k*DATA_W, 1 <= k <= {DATA_K_MAX})",
            f"connection census: {json.dumps(dict(sorted(census.items())))}",
            f"template: {len(base)} chars, identical across the family: {same}",
            f"DATA_W = 0 refusal witness: {'refused' if refused else 'NOT refused'} ({why})",
        ]
        if self.block["width_census"] is not None:
            wcounts = {w: self.width_census(w) for w in self.widths}
            wcensus = wcounts[base_width]
            width_ok = (all(c == wcensus for c in wcounts.values())
                        and wcensus == self.block["width_census"])
            ok = ok and width_ok
            lines.append(f"width-parameter census: {json.dumps(dict(sorted(wcensus.items())))}")
            if not width_ok:
                lines.append(
                    f"width-parameter census {json.dumps(dict(sorted(wcensus.items())))} "
                    f"!= contract {json.dumps(dict(sorted(self.block['width_census'].items())))}"
                )
        if not census_ok:
            lines.append(f"census differs across the family: {counts}")
        if census != expected:
            lines.append(f"census {json.dumps(dict(sorted(census.items())))} "
                         f"!= contract {json.dumps(dict(sorted(expected.items())))}")
        return {"ok": ok, "lines": lines, "text": base, "census": census,
                "template_length": len(base), "identical": same, "refused": refused}


# ---------------------------------------------------------------------------
# F3b: sampled `DEPTH` (`{2,3,4}`, `DATA_W = 1`) monomorphic path (task
# `fifo-depth-harness`)
#
# This path is separate from the F3a family mode on purpose: at `DEPTH = 3,4`
# the netlist topology changes (28/39/45 cells, a `D`-way one-hot read decode),
# so there is no width law to fit.  The frozen F3a path and its byte checks are
# untouched (`--check-family`, `--width-symbol`, `--check` above).
#
# The rules are the contract's L9/L10'/L12':
#   * L12' `--depth D` accepts `D in {2,3,4}` only (`DATA_W = 1`); `D = 8` is
#     refused with the reason (out of `decide` reach);
#   * the state widths are read from the `$adff` `WIDTH` parameters
#     (`PTR_W = max 1 ($clog2 DEPTH)`, `COUNT_W = $clog2 (DEPTH + 1)`) and the
#     `Fin` index from the `$dff` word count, never typed by hand;
#   * L9 folds every `$dff` word only if its next-state cone is the canonical
#     write pattern `if push then (if tail = k then inData else mem k) else
#     mem k`, evaluated under `push = false`, `push = true` with `tail = k` and
#     with every other word index (all `D` of them);
#   * L10' accepts the `x` default of the read `$pmux` only when its selects
#     are a one-hot decode of `head_q` against every literal `k < DEPTH`
#     (`$eq head_q k`, `$logic_not head_q` for `k = 0`, and the bare
#     `head_q`/`$not head_q` forms at `PTR_W = 1`) and arm `k` is `mem[k]`;
#     the emitted read is `mem (head.toNat % DEPTH)`, and the report records
#     `pointer_space_is_covered = (DEPTH = 2^PTR_W)`.
# ---------------------------------------------------------------------------

DEPTH_SET = (2, 3, 4)
DEPTH_DATA_W = 1
DEPTH_ALLOWED_CELLS = (
    "$adff", "$dff", "$mux", "$pmux", "$eq", "$lt", "$add", "$sub", "$and",
    "$reduce_bool", "$not", "$logic_not",
)


def clog2(n: int) -> int:
    """Yosys `$clog2`: the least `k` with `n <= 2^k` (0 for `n <= 1`)."""
    k = 0
    while (1 << k) < n:
        k += 1
    return k


def depth_out_path(depth: int) -> Path:
    return ROOT / "SilicaMine" / "Spec" / "Gen" / f"FifoD{depth}.lean"


class DepthImage:
    """One monomorphic `sync_fifo` Yosys image at a sampled `DEPTH`.

    The two constructor checks are L12' (the sampled depth set and `DATA_W = 1`,
    both read from `parameter_default_values`) and the port map.  `_analyze`
    then derives the state widths from the `$adff` cells, folds the `$dff`
    words (L9) and accepts the read `$pmux` (L10'), so the emitted text has no
    hand-written width constant.
    """

    def __init__(self, json_path: Path, depth: int, module_name: str = "sync_fifo") -> None:
        self.path = Path(json_path)
        self.depth = depth
        if depth not in DEPTH_SET:
            if depth == 8:
                fail(
                    "L12': DEPTH = 8 is refused: its table is 262144 states x 8 "
                    "inputs (about 8 h of kernel evaluation) and is outside this "
                    "contract's sampled set {2,3,4}"
                )
            fail(f"L12': --depth {depth} is outside the contracted sampled set "
                 f"{list(DEPTH_SET)} (DATA_W = 1 only)")
        block = block_for(module_name)
        if block["key"] != "fifo":
            fail(f"--depth is only defined for the fifo block, not {module_name!r}")
        self.block = block
        json_name = block["module"]
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{self.path}: cannot read the depth image: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        try:
            payload = json.loads(raw.decode("utf-8"))
            modules = payload["modules"]
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
            fail(f"{self.path}: not a Yosys JSON with modules: {exc}")
        if json_name not in modules:
            fail(f"{self.path}: module {json_name!r} not found")
        self.module_name = json_name
        self.module = modules[json_name]
        defaults = self.module.get("parameter_default_values", {})
        if set(defaults) != {"DEPTH", "DATA_W"}:
            fail(f"L12': parameter set {sorted(defaults)} is not exactly "
                 f"['DATA_W', 'DEPTH']")
        got_depth = parse_bin(defaults["DEPTH"], f"{self.path}: DEPTH")
        got_width = parse_bin(defaults["DATA_W"], f"{self.path}: DATA_W")
        if got_depth != depth:
            fail(f"L12': the image was elaborated at DEPTH = {got_depth}, not {depth}")
        if got_width != DEPTH_DATA_W:
            fail(f"L12': DEPTH = {depth} is only contracted at DATA_W = "
                 f"{DEPTH_DATA_W}, the image has DATA_W = {got_width}")
        self.ptrw = max(1, clog2(depth))
        self.cntw = clog2(depth + 1)
        self._check_ports()
        self._check_cell_widths()
        self._analyze()

    # -- L12', L1 -----------------------------------------------------------

    def _check_ports(self) -> None:
        ports = self.module.get("ports", {})
        expected = {CLK_PORT, RST_PORT} | set(FIFO_INPUT_MAP) | set(FIFO_OUTPUT_MAP)
        if set(ports) != expected:
            fail(f"L1: module {self.module_name!r} has ports {sorted(ports)}, "
                 f"the frozen map is {sorted(expected)}")
        for port, entry in sorted(ports.items()):
            if port in FIFO_INPUT_MAP or port in (CLK_PORT, RST_PORT):
                if entry.get("direction") != "input":
                    fail(f"L1: port {port!r} must be an input")
            elif entry.get("direction") != "output":
                fail(f"L1: port {port!r} must be an output")
            if port != "in_data" and port != "out_data" and len(entry["bits"]) != 1:
                fail(f"L1: port {port!r} is not one bit")
        for port in ("in_data", "out_data"):
            if len(ports[port]["bits"]) != DEPTH_DATA_W:
                fail(f"L1: port {port!r} is {len(ports[port]['bits'])} bits, "
                     f"DATA_W = {DEPTH_DATA_W}")

    def _check_cell_widths(self) -> None:
        """L3 for one monomorphic image: every connection length from its parameters."""
        what = f"DEPTH {self.depth}"
        for name, entry in sorted(self.module.get("cells", {}).items()):
            ctype = entry["type"]
            if ctype not in DEPTH_ALLOWED_CELLS:
                fail(f"L5: {what}: unsupported cell type {ctype!r} at {name!r}")
            conns = entry["connections"]
            params = entry.get("parameters", {})

            def p(key: str) -> int:
                return parse_bin(params[key], f"{what}: {name}.{key}")

            if ctype == "$adff":
                expect = {"D": p("WIDTH"), "Q": p("WIDTH"), "ARST": 1, "CLK": 1}
            elif ctype == "$dff":
                expect = {"D": p("WIDTH"), "Q": p("WIDTH"), "CLK": 1}
            elif ctype == "$mux":
                expect = {"A": p("WIDTH"), "B": p("WIDTH"), "Y": p("WIDTH"), "S": 1}
            elif ctype == "$pmux":
                expect = {"A": p("WIDTH"), "Y": p("WIDTH"),
                          "B": p("S_WIDTH") * p("WIDTH"), "S": p("S_WIDTH")}
            elif ctype == "$eq":
                expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": 1}
            elif ctype == "$lt":
                expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": 1}
            elif ctype in ("$add", "$sub"):
                if p("Y_WIDTH") != max(p("A_WIDTH"), p("B_WIDTH")):
                    fail(f"L3: {what}: {name}.Y_WIDTH {p('Y_WIDTH')} != "
                         f"max(A_WIDTH, B_WIDTH)")
                expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": p("Y_WIDTH")}
            elif ctype == "$and":
                expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": p("Y_WIDTH")}
            elif ctype == "$reduce_bool":
                expect = {"A": p("A_WIDTH"), "Y": 1}
            elif ctype in ("$not", "$logic_not"):
                expect = {"A": p("A_WIDTH"), "Y": p("Y_WIDTH")}
            else:  # pragma: no cover - the whitelist above is exhaustive
                fail(f"L3: no width rule for {ctype!r} at {name!r}")
            if set(conns) != set(expect):
                fail(f"L3: {what}: cell {name!r} ports {sorted(conns)} have no "
                     f"width rule {sorted(expect)}")
            for port, want in expect.items():
                if len(conns[port]) != want:
                    fail(f"L3: {what}: {name}.{port} has {len(conns[port])} bits, "
                         f"the parameters say {want}")

    # -- L8/L9/L10' ---------------------------------------------------------

    def _analyze(self) -> None:
        module = self.module
        cells = module["cells"]
        ports = module["ports"]
        netnames = module["netnames"]
        depth = self.depth
        what = f"DEPTH {depth}"

        # L5: no comparison/arithmetic consumes the payload word.  DATA_W = 1
        # makes the control/data widths coincide, so the check names the two
        # payload words explicitly (the input port and the `$dff` words) rather
        # than classifying by length.
        payload_words = {tuple(ports["in_data"]["bits"])}
        payload_words |= {tuple(c["connections"]["Q"]) for c in cells.values()
                          if c["type"] == "$dff"}
        for name, entry in sorted(cells.items()):
            if entry["type"] not in PAYLOAD_ARITHMETIC:
                continue
            for port in ("A", "B"):
                if tuple(entry["connections"].get(port, [])) in payload_words:
                    fail(f"L5: {what}: the payload is compared/added at {name}.{port}")

        producers: dict = {}
        words: dict = {}
        for name, entry in ports.items():
            if entry.get("direction") != "input":
                continue
            words[tuple(entry["bits"])] = ("port", name)
            for idx, bit in enumerate(entry["bits"]):
                producers[bit] = ("port", name, idx)
        for name, cell in cells.items():
            if cell["type"] in FIFO_REG_CELLS:
                bits = cell["connections"]["Q"]
                words[tuple(bits)] = ("reg", name)
                for idx, bit in enumerate(bits):
                    producers[bit] = ("reg", name, idx)
            else:
                bits = cell["connections"]["Y"]
                words[tuple(bits)] = ("cell", name)
                for idx, bit in enumerate(bits):
                    producers[bit] = ("cell", name, idx)

        reg: dict[str, tuple[str, str, int]] = {}
        array: dict[str, int] = {}
        field_cell: dict[str, str] = {}
        want_width = {"head": self.ptrw, "tail": self.ptrw, "count": self.cntw}
        for name, cell in sorted(cells.items()):
            ctype = cell["type"]
            conns = cell["connections"]
            params = cell.get("parameters", {})
            if ctype == "$adff":
                q = conns["Q"]
                hits = sorted(n for n in netnames
                              if n in FIFO_STATE_MAP and netnames[n].get("bits") == q)
                if len(hits) != 1:
                    fail(f"L1: {what}: $adff {name!r} Q bits {q} name "
                         f"{len(hits)} frozen state nets {hits}")
                field, kind = FIFO_STATE_MAP[hits[0]]
                if field in field_cell:
                    fail(f"L1: {what}: state field {field!r} is driven twice")
                if len(q) != want_width[field]:
                    fail(f"L8: {what}: {field!r} is {len(q)} bits, "
                         f"PTR_W/COUNT_W says {want_width[field]}")
                if parse_bin(params["WIDTH"], f"{what}: {name}.WIDTH") != len(q):
                    fail(f"L8: {what}: $adff {name!r} WIDTH != its Q length")
                if conns["ARST"] != ports[RST_PORT]["bits"]:
                    fail(f"L8: {what}: $adff {name!r} ARST is not {RST_PORT!r}")
                if conns["CLK"] != ports[CLK_PORT]["bits"]:
                    fail(f"L8: {what}: $adff {name!r} is not on the frozen clock")
                if parse_bin(params["ARST_POLARITY"], f"{what}: {name}.ARST_POLARITY") != 0:
                    fail(f"L8: {what}: $adff {name!r} is not active-low")
                if parse_bin(params["CLK_POLARITY"], f"{what}: {name}.CLK_POLARITY") != 1:
                    fail(f"L8: {what}: $adff {name!r} is not rising-edge")
                if any(ch != "0" for ch in params["ARST_VALUE"]):
                    fail(f"L7: {what}: $adff {name!r} ARST_VALUE is not all-zero")
                reg[name] = (field, kind, len(q))
                field_cell[field] = name
            elif ctype == "$dff":
                q = conns["Q"]
                if set(conns) != {"CLK", "D", "Q"}:
                    fail(f"L8: {what}: $dff {name!r} has ports {sorted(conns)}")
                if conns["CLK"] != ports[CLK_PORT]["bits"]:
                    fail(f"L8: {what}: $dff {name!r} is not on the frozen clock")
                if parse_bin(params["CLK_POLARITY"], f"{what}: {name}.CLK_POLARITY") != 1:
                    fail(f"L8: {what}: $dff {name!r} is not rising-edge")
                if len(q) != DEPTH_DATA_W:
                    fail(f"L8: {what}: $dff {name!r} is not a DATA_W word")
                named = sorted(n for n in netnames
                               if FIFO_ARRAY_PLAIN_REGEX.match(n)
                               and netnames[n].get("bits") == q)
                if not named:
                    fail(f"L9: {what}: $dff {name!r} Q bits {q} are not a "
                         f"declared array word mem[k]")
                indices = {int(FIFO_ARRAY_PLAIN_REGEX.match(n).group(1)) for n in named}
                if len(indices) != 1:
                    fail(f"L9: {what}: $dff {name!r} aliases several words {sorted(indices)}")
                k = indices.pop()
                ranged = sorted(n for n in netnames
                                if FIFO_ARRAY_REGEX.match(n)
                                and int(FIFO_ARRAY_REGEX.match(n).group(1)) == k)
                if not ranged:
                    fail(f"L9: {what}: no netname mem[{k}][DATA_W-1:0] for the word")
                if not 0 <= k < depth:
                    fail(f"L9: {what}: word index {k} is outside [0:{depth})")
                if k in array.values():
                    fail(f"L9: {what}: array word {k} is driven twice")
                array[name] = k
                reg[name] = (FIFO_ARRAY_FIELD, "data", len(q))
        for field in ("head", "tail", "count"):
            if field not in field_cell:
                fail(f"L1: {what}: no $adff drives the state field {field!r}")
        if set(array.values()) != set(range(depth)):
            fail(f"L9: {what}: array words {sorted(array.values())} != {list(range(depth))}")
        if len(field_cell) != 3 or sum(1 for c in cells.values() if c["type"] == "$dff") != depth:
            fail(f"L8: {what}: expected 3 $adff and {depth} $dff cells")
        # The emitted widths are the netlist `$adff` widths themselves (already
        # checked against the RTL localparams just above): no width numeral is
        # typed by hand.
        self.ptrw = reg[field_cell["head"]][2]
        self.cntw = reg[field_cell["count"]][2]

        # L10': the only driver of out_data is the read $pmux.
        read_drivers = [n for n, c in cells.items()
                        if c["connections"].get("Y") == ports["out_data"]["bits"]]
        if len(read_drivers) != 1:
            fail(f"L10': {what}: out_data has {len(read_drivers)} drivers")
        read_name = read_drivers[0]
        read = cells[read_name]
        if read["type"] != "$pmux":
            fail(f"L10': {what}: the read driver is {read['type']}, not a $pmux")
        if not all(isinstance(b, str) and b in "xz" for b in read["connections"]["A"]):
            fail(f"L10': {what}: the read $pmux default is not x/z")
        read_params = read["parameters"]
        s_width = parse_bin(read_params["S_WIDTH"], f"{what}: {read_name}.S_WIDTH")
        width = parse_bin(read_params["WIDTH"], f"{what}: {read_name}.WIDTH")
        if width != DEPTH_DATA_W or s_width != depth:
            fail(f"L10': {what}: the read $pmux is {s_width}x{width}, "
                 f"expected DEPTH x DATA_W = {depth}x{DEPTH_DATA_W}")
        head_bits = tuple(netnames["head_q"]["bits"])
        decode: dict[int, int] = {}
        for i in range(s_width):
            k = self._decode_select(read["connections"]["S"][i], head_bits, producers,
                                    cells, reg, what)
            if not 0 <= k < depth:
                fail(f"L10': {what}: select {i} decodes the literal {k}, "
                     f"outside [0:{depth})")
            if k in decode:
                fail(f"L10': {what}: the literal {k} is decoded twice")
            decode[k] = i
            arm = tuple(read["connections"]["B"][i * width:(i + 1) * width])
            src = words.get(arm)
            if src is None or src[0] != "reg" or src[1] not in array:
                fail(f"L10': {what}: arm {i} is not a memory word")
            if array[src[1]] != k:
                fail(f"L10': {what}: arm {i} is mem[{array[src[1]]}], "
                     f"the select decodes {k}")
        if set(decode) != set(range(depth)):
            fail(f"L10': {what}: the read decode covers {sorted(decode)}, "
                 f"not every literal [0:{depth})")

        # The gates `push = in_valid & in_ready` and `pop = out_ready & out_valid`.
        def and_of(x: list, y: list) -> str:
            hits = [
                n for n, c in cells.items()
                if c["type"] == "$and"
                and {tuple(c["connections"]["A"]), tuple(c["connections"]["B"])}
                == {tuple(x), tuple(y)}
                and len(c["connections"]["Y"]) == 1
            ]
            if len(hits) != 1:
                fail(f"L9: {what}: {len(hits)} $and cells compute the frozen gate")
            return cells[hits[0]]["connections"]["Y"][0]

        self.cells = cells
        self.ports = ports
        self.netnames = netnames
        self.producers = producers
        self.words = words
        self.reg = reg
        self.array = array
        self.field_cell = field_cell
        self.read_name = read_name
        self.read_s_width = s_width
        self.read_decode = decode
        self.pointer_space_is_covered = (1 << self.ptrw) == depth
        self.push_bit = and_of(ports["in_valid"]["bits"], ports["in_ready"]["bits"])
        self.pop_bit = and_of(ports["out_ready"]["bits"], ports["out_valid"]["bits"])
        self._check_write_fold()

    def _decode_select(self, bit, head_bits, producers, cells, reg, what: str) -> int:
        """Decode one read `$pmux` select into the literal it tests `head_q` against.

        Accepted: `$eq(head_q, k)`, `$logic_not(head_q)` (= `head_q == 0`),
        and at `PTR_W = 1` the bare `head_q` bit (= 1) and `$not(head_q)` (= 0).
        These are the only forms the three images contain; anything else is
        refused (L10').
        """
        def lit(bits: list):
            if not all(isinstance(b, str) and b in "01" for b in bits):
                return None
            return sum(int(b) << i for i, b in enumerate(bits))

        if isinstance(bit, str):
            fail(f"L10': {what}: a read select is the literal {bit!r}")
        prod = producers.get(bit)
        if prod is not None and prod[0] == "reg":
            name = prod[1]
            if reg[name][0] == "head" and len(head_bits) == 1:
                return 1
        if prod is not None and prod[0] == "cell":
            name = prod[1]
            conns = cells[name]["connections"]
            ctype = cells[name]["type"]
            if ctype == "$eq":
                A, B = conns["A"], conns["B"]
                if tuple(A) == head_bits:
                    k = lit(B)
                    if k is None:
                        fail(f"L10': {what}: {name!r} compares head_q to a non-literal")
                    return k
                if tuple(B) == head_bits:
                    k = lit(A)
                    if k is None:
                        fail(f"L10': {what}: {name!r} compares head_q to a non-literal")
                    return k
            if ctype == "$logic_not" and tuple(conns["A"]) == head_bits:
                return 0
            if ctype == "$not" and len(head_bits) == 1 and tuple(conns["A"]) == head_bits:
                return 0
        fail(f"L10': {what}: the read select {bit} is not a one-hot head_q literal")

    def _check_write_fold(self) -> None:
        """L9: each memory word's D cone is the canonical write pattern."""
        cells = self.cells
        ports = self.ports
        reg = self.reg
        array = self.array
        words = self.words
        producers = self.producers
        depth = self.depth
        what = f"DEPTH {depth}"

        def const_int(bits: list):
            if not all(isinstance(b, str) for b in bits):
                return None
            if not all(b in "01" for b in bits):
                return None
            return sum(int(b) << i for i, b in enumerate(bits))

        def data_tree(bits: list, stack: frozenset):
            cw = const_int(bits)
            if cw is not None:
                return ("const", cw)
            src = words.get(tuple(bits))
            if src is None:
                fail(f"L4: {what}: {bits} is not a whole word")
            kind, name = src
            if kind == "port":
                return ("in", name)
            if kind == "reg":
                field, _rk, _size = reg[name]
                if field == FIFO_ARRAY_FIELD:
                    return ("mem", array[name])
                return ("reg", field)
            if name in stack:
                fail(f"L4: {what}: combinational cycle through {name!r}")
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            if ctype == "$mux":
                return ("mux", conns["S"][0],
                        data_tree(conns["B"], stack | {name}),
                        data_tree(conns["A"], stack | {name}))
            if ctype == "$pmux":
                params = cell["parameters"]
                sw = parse_bin(params["S_WIDTH"], f"{what}: {name}.S_WIDTH")
                w = parse_bin(params["WIDTH"], f"{what}: {name}.WIDTH")
                acc = data_tree(conns["A"], stack | {name})
                for i in reversed(range(sw)):
                    arm = conns["B"][i * w:(i + 1) * w]
                    acc = ("mux", conns["S"][i], data_tree(arm, stack | {name}), acc)
                return acc
            fail(f"L5: {what}: the data cone of {name!r} goes through {ctype}")

        def eval_word(bits: list, fieldvals: dict):
            cw = const_int(bits)
            if cw is not None:
                return cw
            src = words.get(tuple(bits))
            if src is None or src[0] != "reg":
                return None
            return fieldvals.get(reg[src[1]][0])

        def eval_bool(bit, bitvals: dict, fieldvals: dict, fuel: int = 64):
            if fuel == 0:
                return None
            if isinstance(bit, str):
                return bit == "1" if bit in "01" else None
            if bit in bitvals:
                return bitvals[bit]
            prod = producers.get(bit)
            if prod is None:
                return None
            kind, name, idx = prod
            if kind == "reg":
                field = reg[name][0]
                if field in fieldvals:
                    return ((fieldvals[field] >> idx) & 1) == 1
                return None
            if kind != "cell":
                return None
            cell = cells[name]
            ctype = cell["type"]
            conns = cell["connections"]
            if ctype == "$not":
                v = eval_bool(conns["A"][0], bitvals, fieldvals, fuel - 1)
                return None if v is None else not v
            if ctype == "$and":
                a = eval_bool(conns["A"][0], bitvals, fieldvals, fuel - 1)
                b = eval_bool(conns["B"][0], bitvals, fieldvals, fuel - 1)
                return None if a is None or b is None else (a and b)
            if ctype in ("$eq", "$lt"):
                av = eval_word(conns["A"], fieldvals)
                bv = eval_word(conns["B"], fieldvals)
                if av is None or bv is None:
                    return None
                return av == bv if ctype == "$eq" else av < bv
            if ctype == "$logic_not":
                # Verilog logical not: `!(a)` is `a == 0`, not bitwise not.
                av = eval_word(conns["A"], fieldvals)
                return None if av is None else av == 0
            if ctype == "$reduce_bool":
                av = eval_word(conns["A"], fieldvals)
                return None if av is None else av != 0
            return None

        def eval_tree(tree, bitvals: dict, fieldvals: dict):
            if tree[0] == "mux":
                s = eval_bool(tree[1], bitvals, fieldvals)
                if s is None:
                    return None
                return eval_tree(tree[2] if s else tree[3], bitvals, fieldvals)
            return tree

        rst_bit = ports[RST_PORT]["bits"][0]
        for name, k in sorted(array.items(), key=lambda kv: kv[1]):
            tree = data_tree(cells[name]["connections"]["D"], frozenset())
            if eval_tree(tree, {rst_bit: False}, {}) != ("mem", k):
                fail(f"L9: {what}: word {k} is not held when rst_n is low")
            if eval_tree(tree, {rst_bit: True, self.push_bit: False}, {}) != ("mem", k):
                fail(f"L9: {what}: word {k} does not hold itself when push is low")
            if eval_tree(tree, {rst_bit: True, self.push_bit: True},
                         {"tail": k}) != ("in", "in_data"):
                fail(f"L9: {what}: word {k} is not written from in_data when "
                     f"push and tail = {k}")
            for other in range(depth):
                if other != k and eval_tree(tree, {rst_bit: True, self.push_bit: True},
                                            {"tail": other}) != ("mem", k):
                    fail(f"L9: {what}: word {k} is overwritten when tail = {other}")

    # -- emission -----------------------------------------------------------

    def _bool_bit(self, bit, stack: frozenset, use_alias: bool = True) -> str:
        if isinstance(bit, str):
            if bit == "0":
                return "false"
            if bit == "1":
                return "true"
            fail(f"L10': x/z connection constant {bit!r} in a control position")
        if use_alias and bit == self.push_bit:
            return "push"
        if use_alias and bit == self.pop_bit:
            return "pop"
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"L4: net bit {bit} is undriven")
        kind, name, idx = prod
        if kind == "port":
            field, _klass = FIFO_INPUT_MAP[name]
            return "rst_n" if name == RST_PORT else f"i.{field}"
        if kind == "reg":
            field, rk, _size = self.reg[name]
            if rk == "bool":
                return f"s.{field}"
            if rk == "bv1":
                return f"(s.{field} = 1)"
            fail(f"L11: a single bit of the {rk} register {field!r} is not a Bool")
        cell = self.cells[name]
        if cell["type"] not in BOOL_CELLS:
            fail(f"L11: control bit taken from the {cell['type']} cell {name!r}")
        if name in stack:
            fail(f"L4: combinational cycle through {name!r}")
        key = ("b", name, idx)
        if key not in self.memo:
            self.memo[key] = self._bool_cell(name, stack | {name})
        return self.memo[key]

    def _bool_cell(self, name: str, stack: frozenset) -> str:
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        params = cell.get("parameters", {})
        if ctype == "$eq":
            whole = self.words.get(tuple(conns["A"]))
            literal = all(isinstance(b, str) and b in "01" for b in conns["B"])
            if whole is not None and literal:
                lhs = self._bv_word(conns["A"], stack, f"{name}.A")
                k = sum(int(b) << i for i, b in enumerate(conns["B"]))
                return f"({lhs} = {k})"
            parts: list[str] = []
            for a, b in zip(conns["A"], conns["B"]):
                lhs = self._bool_bit(a, stack)
                if isinstance(b, str):
                    if b == "1":
                        parts.append(lhs)
                    elif b == "0":
                        parts.append(f"(!{lhs})")
                    else:
                        fail(f"L10': x/z constant in the $eq {name!r}")
                else:
                    parts.append(f"({lhs} == {self._bool_bit(b, stack)})")
            return "(" + " && ".join(parts) + ")"
        if ctype == "$and":
            if len(conns["A"]) != 1 or len(conns["B"]) != 1:
                fail(f"L11: {name!r}: only 1-bit $and is supported")
            return f"({self._bool_bit(conns['A'][0], stack)} && " \
                   f"{self._bool_bit(conns['B'][0], stack)})"
        if ctype == "$not":
            return f"(!{self._bool_bit(conns['A'][0], stack)})"
        if ctype == "$logic_not":
            if self.words.get(tuple(conns["A"])) is not None:
                lhs = self._bv_word(conns["A"], stack, f"{name}.A")
                return f"({lhs} = 0)"
            parts = [self._bool_bit(a, stack) for a in conns["A"]]
            return "(!(" + " || ".join(parts) + "))"
        if ctype == "$lt":
            lhs = self._bv_word(conns["A"], stack, f"{name}.A")
            k = sum(int(b) << i for i, b in enumerate(conns["B"])) \
                if all(isinstance(b, str) and b in "01" for b in conns["B"]) else None
            if k is None:
                fail(f"L11: {name!r}: $lt.B is not a literal")
            return f"decide ({lhs}.toNat < {k})"
        if ctype == "$reduce_bool":
            lhs = self._bv_word(conns["A"], stack, f"{name}.A")
            return f"decide (0 < {lhs}.toNat)"
        fail(f"L11: control cell {ctype!r} at {name!r}")

    def _bv_word(self, bits: list, stack: frozenset, what: str) -> str:
        if all(isinstance(b, str) and b in "01" for b in bits):
            return str(sum(int(b) << i for i, b in enumerate(bits)))
        src = self.words.get(tuple(bits))
        if src is None:
            fail(f"L4: {what}: {bits} is not a whole word")
        kind, name = src
        if kind == "port":
            fail(f"L11: {what}: the port {name!r} is not a control word")
        if kind == "reg":
            field, rk, _size = self.reg[name]
            if rk == "data":
                fail(f"L11: {what}: the payload register {field!r} is not control")
            return f"s.{field}"
        if self.cells[name]["type"] not in FIFO_BV_CELLS:
            fail(f"L11: {what}: {name!r} is not a control word")
        if name in stack:
            fail(f"L4: combinational cycle through {name!r}")
        key = ("w", name)
        if key not in self.memo:
            self.memo[key] = self._bv_cell(name, stack | {name})
        return self.memo[key]

    def _bv_cell(self, name: str, stack: frozenset) -> str:
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        params = cell.get("parameters", {})
        what = f"DEPTH {self.depth}"
        if ctype == "$mux":
            select = self._bool_bit(conns["S"][0], stack)
            if_true = self._bv_word(conns["B"], stack, f"{name}.B")
            if_false = self._bv_word(conns["A"], stack, f"{name}.A")
            return f"(if {select} then {if_true} else {if_false})"
        if ctype == "$pmux":
            s_width = parse_bin(params["S_WIDTH"], f"{what}: {name}.S_WIDTH")
            w = parse_bin(params["WIDTH"], f"{what}: {name}.WIDTH")
            acc = self._bv_word(conns["A"], stack, f"{name}.A")
            for i in reversed(range(s_width)):
                select = self._bool_bit(conns["S"][i], stack)
                arm = self._bv_word(conns["B"][i * w:(i + 1) * w], stack, f"{name}.B[{i}]")
                acc = f"(if {select} then {arm} else {acc})"
            return acc
        if ctype in ("$add", "$sub"):
            y_width = parse_bin(params["Y_WIDTH"], f"{what}: {name}.Y_WIDTH")
            lhs = self._bv_word(conns["A"], stack, f"{name}.A")
            if all(isinstance(b, str) and b in "01" for b in conns["B"]):
                rhs = str(sum(int(b) << i for i, b in enumerate(conns["B"])))
            elif len(conns["B"]) == y_width:
                rhs = self._bv_word(conns["B"], stack, f"{name}.B")
            else:
                fail(f"L11: {name!r}: zero-extension of a non-constant operand")
            return f"({lhs} {'+' if ctype == '$add' else '-'} {rhs})"
        fail(f"L11: control cell {ctype!r} at {name!r}")

    def _step_field(self, field: str) -> str:
        name = self.field_cell[field]
        data = self._bv_word(self.cells[name]["connections"]["D"], frozenset(), f"{field}.D")
        return f"(if rst_n then {data} else 0)"

    def body(self) -> str:
        self.memo = {}
        push = self._bool_bit(self.push_bit, frozenset(), use_alias=False)
        pop = self._bool_bit(self.pop_bit, frozenset(), use_alias=False)
        head = self._step_field("head")
        tail = self._step_field("tail")
        count = self._step_field("count")
        n = self.depth - 1
        mem = (f"(if (rst_n && push) then Function.update s.mem "
               f"⟨s.tail.toNat % fifoDepth {n}, Nat.mod_lt _ (fifoDepth_pos {n})⟩ "
               f"i.inData else s.mem)")
        out_valid = self._bool_bit(self.ports["out_valid"]["bits"][0], frozenset())
        in_ready = self._bool_bit(self.ports["in_ready"]["bits"][0], frozenset())
        read = (f"s.mem ⟨s.head.toNat % fifoDepth {n}, "
                f"Nat.mod_lt _ (fifoDepth_pos {n})⟩")
        return (
            f"def step (s : GState) (rst_n : Bool)\n"
            f"    (i : FifoInput (BitVec {DEPTH_DATA_W})) : GState :=\n"
            f"  let push := {push}\n"
            f"  let pop := {pop}\n"
            f"  {{ head := {head},\n"
            f"    tail := {tail},\n"
            f"    count := {count},\n"
            f"    mem := {mem} }}\n"
            f"\n"
            f"def out (s : GState) : FifoOutput (BitVec {DEPTH_DATA_W}) :=\n"
            f"  {{ outValid := {out_valid}\n"
            f"    outData := if {out_valid} then some ({read}) else none\n"
            f"    inReady := {in_ready} }}\n"
            f"\n"
            f"def init : GState :=\n"
            f"  {{ head := 0,\n"
            f"    tail := 0,\n"
            f"    count := 0,\n"
            f"    mem := fun _ => 0 }}"
        )

    def text(self) -> str:
        module = self.module
        inventory: dict[str, int] = {}
        for cell in module["cells"].values():
            inventory[cell["type"]] = inventory.get(cell["type"], 0) + 1
        inv = ", ".join(f"{t} {inventory[t]}" for t in sorted(inventory))
        n = self.depth - 1
        lines = [
            f"-- Generated by scripts/yosys_to_lean.py --depth {self.depth}; DO NOT EDIT.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- task: fifo-depth-harness (F3b), sampled DEPTH, DATA_W = {DEPTH_DATA_W}",
            f"-- image: {rel(self.path)}",
            f"-- image sha256: {self.sha256}",
            f"-- module: {self.module_name}  parameters: DEPTH = {self.depth}, "
            f"DATA_W = {DEPTH_DATA_W} (monomorphic)",
            f"-- yosys: {YOSYS_VERSION}",
            f"-- cells: {len(module['cells'])} ({inv})",
            f"-- PTR_W = max 1 ($clog2 DEPTH) = {self.ptrw}; COUNT_W = "
            f"$clog2 (DEPTH + 1) = {self.cntw}; array words: {self.depth}",
            f"-- read $pmux: S_WIDTH = {self.read_s_width}, A = x, one-hot decode "
            f"of head_q for every k in [0:{self.depth}); arms are mem[k]",
            f"-- pointer space covered by the decode (DEPTH = 2^PTR_W): "
            f"{'yes' if self.pointer_space_is_covered else 'NO (read totalised with % DEPTH)'}",
            "-- state widths are read from the $adff WIDTH parameters; the array is a",
            "-- checked fold of the $dff words (L9) and the read is mem (head % DEPTH) (L10').",
            "-- no bv_decide, no native_decide, no custom axiom.",
            "",
            f"import {self.block['imports'][0]}",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace SilicaMine.Spec.FifoD{self.depth}",
            "",
            "open SilicaMine.Spec SilicaMine.Protocol",
            "",
            f"/-- Generated state of `sync_fifo` at `DEPTH = {self.depth}` "
            f"(Lean `N = {n}`): {self.ptrw}-bit pointers, a",
            f"{self.cntw}-bit occupancy counter and the {self.depth}-word memory array.",
            "The `$dff` words carry no reset; `mem` is a checked fold of them (L9),",
            "and `init` assigns zero by convention (L8). -/",
            "structure GState where",
            "  /-- `head_q`, the read pointer. -/",
            f"  head : BitVec {self.ptrw}",
            "  /-- `tail_q`, the write pointer. -/",
            f"  tail : BitVec {self.ptrw}",
            "  /-- `count_q`, the occupancy. -/",
            f"  count : BitVec {self.cntw}",
            f"  /-- `mem[0:{n}]`, folded from the {self.depth} `$dff` words. -/",
            f"  mem : Fin (fifoDepth {n}) → BitVec {DEPTH_DATA_W}",
            "",
            "/-- Netlist-derived clock-edge transition at a monomorphic data width:",
            "the `$adff` cones with the active-low reset, and the `$dff` memory with",
            "the checked canonical write (hold on reset, L8/L9). -/",
            self.body(),
            "",
            f"end SilicaMine.Spec.FifoD{self.depth}",
            "",
        ]
        return "\n".join(lines)

    def report(self) -> dict:
        return {
            "depth": self.depth,
            "cells": len(self.module["cells"]),
            "ptr_w": self.ptrw,
            "count_w": self.cntw,
            "array_words": self.depth,
            "read_s_width": self.read_s_width,
            "pointer_space_is_covered": self.pointer_space_is_covered,
        }


class ArbiterImage:
    """The checked-in `rr_arbiter` (`N_REQ = 4`) Yosys JSON and its emission.

    The constructor checks the frozen module map (ports, `$adff` state, reset
    polarity/value), every cell's signedness/width pattern, the `$shiftx`
    in-range amount cone and the netlist hygiene rules (x/z constants,
    undriven/multi-driven nets, combinational cycles).  The renderer is the
    Stage-1 probe's let-binding body, so a fresh `--check` emission can be
    diffed against `probe/ArbGen.lean`'s `rawStep`.
    """

    def __init__(self, json_path: Path, module_name: str = ARB_MODULE) -> None:
        self.path = Path(json_path)
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{self.path}: cannot read the netlist: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        if self.sha256 != ARB_EXPECTED_JSON_SHA256:
            fail(
                f"{self.path}: sha256 {self.sha256} does not match the frozen "
                f"{ARB_EXPECTED_JSON_SHA256}"
            )
        try:
            data = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            fail(f"{self.path}: not valid JSON: {exc}")
        modules = data.get("modules")
        if not isinstance(modules, dict) or module_name not in modules:
            fail(f"{self.path}: module {module_name!r} not found")
        if len(modules) != 1:
            fail(f"{self.path}: expected exactly one module, found {sorted(modules)}")
        self.module_name = module_name
        self.module = modules[module_name]
        self.cells: dict[str, dict] = self.module.get("cells", {})
        self.ports: dict[str, dict] = self.module.get("ports", {})
        self.netnames: dict[str, dict] = self.module.get("netnames", {})
        self.drivers: dict[object, list[tuple]] = {}
        self.bybit: dict[object, tuple] = {}
        self.words: dict[str, tuple[str, int]] = {}
        self._check_parameters()
        self._check_ports()
        self._scan_netlist()
        self._check_cells()
        self.order = self._topological_order()
        self.ptr_d: str = ""
        self.grant_d: str = ""

    # -- frozen module map -------------------------------------------------

    def _check_parameters(self) -> None:
        defaults = self.module.get("parameter_default_values", {})
        if set(defaults) != {"N_REQ"}:
            fail(
                f"module {self.module_name!r}: expected exactly the frozen "
                f"parameter N_REQ, found {sorted(defaults)}"
            )
        n_req = parse_bin(defaults["N_REQ"], "parameter N_REQ")
        if n_req != 4:
            fail(f"module {self.module_name!r}: N_REQ = {n_req}; this contract is frozen at N_REQ = 4")

    def _check_ports(self) -> None:
        expected = {
            "clk": ("input", 1),
            "rst_n": ("input", 1),
            "req": ("input", 4),
            "grant": ("output", 4),
        }
        for port, entry in self.ports.items():
            if port not in expected:
                fail(f"port {port!r} is absent from the frozen name map")
            direction, width = expected[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r}, expected {direction!r}")
            if len(entry.get("bits", [])) != width:
                fail(f"port {port!r}: width {len(entry.get('bits', []))}, expected {width}")
        missing = sorted(set(expected) - set(self.ports))
        if missing:
            fail(f"module {self.module_name!r} is missing frozen ports: {missing}")

    # -- netlist hygiene ---------------------------------------------------

    def _add_driver(self, bit, driver: tuple, what: str) -> None:
        if isinstance(bit, str):
            return
        self.drivers.setdefault(bit, []).append(driver)

    def _scan_netlist(self) -> None:
        for port in ("clk", "rst_n", "req"):
            for idx, bit in enumerate(self.ports[port]["bits"]):
                self._add_driver(bit, ("input", port, idx), f"input port {port!r}")
        for idx, bit in enumerate(self.ports["grant"]["bits"]):
            self._add_driver(bit, ("output", "grant", idx), "output port 'grant'")

        adff_count = 0
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype == "$adff":
                adff_count += 1
                p = cell.get("parameters", {})
                width = bit_width(p, "WIDTH")
                field = "ptr" if width == 2 else "grant" if width == 4 else None
                if field is None:
                    fail(f"$adff {name!r}: WIDTH {width} is not 2 or 4")
                for idx, bit in enumerate(cell.get("connections", {}).get("Q", [])):
                    self._add_driver(bit, ("reg", field, idx), f"$adff {name!r} Q")
            elif ctype in ARB_ACCEPTED_CELLS:
                for idx, bit in enumerate(cell.get("connections", {}).get("Y", [])):
                    self._add_driver(bit, ("cell", name, idx), f"cell {name!r} Y")
            else:
                fail(f"unsupported cell type {ctype!r} at cell {name!r}")
        if adff_count != 2:
            fail(f"expected two $adff registers (ptr, grant), found {adff_count}")

        for bit, ds in self.drivers.items():
            kinds = {(d[0], d[1]) for d in ds}
            allowed_alias = kinds == {("output", "grant"), ("reg", "grant")}
            if len(ds) > 1 and not allowed_alias:
                fail(f"net bit {bit} is multi-driven: {ds}")
            # Output ports are never read as sources; the register alias wins.
            self.bybit[bit] = next(d for d in ds if d[0] != "output")

        # The output `grant` port is exactly the grant register's Q word.
        grant_q = sorted(
            (d[2], b) for b, d in self.bybit.items()
            if d[0] == "reg" and d[1] == "grant"
        )
        if list(self.ports["grant"]["bits"]) != [b for _, b in grant_q]:
            fail("the output port 'grant' is not the grant register Q word")

    def _check_connection_bits(self, name: str, port: str, bits: list) -> None:
        for bit in bits:
            if isinstance(bit, str):
                if bit not in ("0", "1"):
                    fail(f"cell {name!r} port {port}: x/z connection constant {bit!r}")
            elif bit not in self.drivers:
                fail(f"cell {name!r} port {port}: net bit {bit} is undriven")

    # -- cell rules --------------------------------------------------------

    def _check_cells(self) -> None:
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            conns = cell.get("connections", {})
            p = cell.get("parameters", {})
            if ctype == "$adff":
                self._check_adff(name, conns, p)
            else:
                self._check_cell(name, ctype, conns, p)
            for port, bits in conns.items():
                if port in ("Y", "Q"):
                    continue
                self._check_connection_bits(name, port, bits)

    def _check_adff(self, name: str, c: dict, p: dict) -> None:
        width = bit_width(p, "WIDTH")
        if width not in (2, 4):
            fail(f"$adff {name!r}: WIDTH {width} is not 2 or 4")
        check_width(c.get("Q", []), width, f"$adff {name!r} Q")
        check_width(c.get("D", []), width, f"$adff {name!r} D")
        check_width(c.get("ARST", []), 1, f"$adff {name!r} ARST")
        check_width(c.get("CLK", []), 1, f"$adff {name!r} CLK")
        if p.get("ARST_POLARITY") != "0":
            fail(f"$adff {name!r}: ARST_POLARITY must be 0 (active low)")
        if p.get("CLK_POLARITY") != "1":
            fail(f"$adff {name!r}: CLK_POLARITY must be 1 (rising edge)")
        if p.get("ARST_VALUE") is None:
            fail(f"$adff {name!r}: missing ARST_VALUE")
        value = parse_bin(p["ARST_VALUE"], f"$adff {name!r} ARST_VALUE")
        if value != 0:
            fail(f"$adff {name!r}: ARST_VALUE is {value}, expected 0")
        if len(p["ARST_VALUE"]) != width:
            fail(f"$adff {name!r}: ARST_VALUE width does not match WIDTH")
        if list(c.get("ARST", [])) != list(self.ports["rst_n"]["bits"]):
            fail(f"$adff {name!r}: ARST is not the frozen rst_n port")
        if list(c.get("CLK", [])) != list(self.ports["clk"]["bits"]):
            fail(f"$adff {name!r}: CLK is not the frozen clk port")
        reg = "ptr_q" if width == 2 else "grant"
        q = c.get("Q", [])
        entry = self.netnames.get(reg, {})
        if list(entry.get("bits", [])) != list(q):
            fail(f"$adff {name!r}: Q bits are not the frozen register {reg!r}")

    def _check_cell(self, name: str, ctype: str, c: dict, p: dict) -> None:
        for key in ("WIDTH", "A_WIDTH", "B_WIDTH", "Y_WIDTH", "S_WIDTH"):
            if key in p and bit_width(p, key) > ARB_MAX_WIDTH:
                fail(f"{ctype} {name!r}: {key} > {ARB_MAX_WIDTH}")

        def W(key: str) -> int:
            return bit_width(p, key)

        def signed(key: str) -> bool:
            return parse_bin(p.get(key, "0"), f"{ctype} {name!r} {key}") != 0

        if ctype == "$mux":
            w = W("WIDTH")
            check_width(c.get("A", []), w, f"$mux {name!r} A")
            check_width(c.get("B", []), w, f"$mux {name!r} B")
            check_width(c.get("S", []), 1, f"$mux {name!r} S")
            check_width(c.get("Y", []), w, f"$mux {name!r} Y")
            return
        if ctype == "$eq":
            if not (W("A_WIDTH") == 32 and W("B_WIDTH") == 32 and W("Y_WIDTH") == 1
                    and signed("A_SIGNED") and signed("B_SIGNED")):
                fail(f"$eq {name!r}: only the signed 32x32->1 pattern is accepted")
            check_width(c.get("A", []), 32, f"$eq {name!r} A")
            check_width(c.get("B", []), 32, f"$eq {name!r} B")
            check_width(c.get("Y", []), 1, f"$eq {name!r} Y")
            return
        if ctype == "$not":
            aw, yw = W("A_WIDTH"), W("Y_WIDTH")
            if aw != yw:
                fail(f"$not {name!r}: A_WIDTH {aw} != Y_WIDTH {yw}")
            if signed("A_SIGNED"):
                fail(f"$not {name!r}: signed A is not accepted")
            check_width(c.get("A", []), aw, f"$not {name!r} A")
            check_width(c.get("Y", []), yw, f"$not {name!r} Y")
            return
        if ctype == "$logic_not":
            aw, yw = W("A_WIDTH"), W("Y_WIDTH")
            if yw != 1:
                fail(f"$logic_not {name!r}: Y_WIDTH {yw} != 1")
            if signed("A_SIGNED"):
                fail(f"$logic_not {name!r}: signed A is not accepted")
            check_width(c.get("A", []), aw, f"$logic_not {name!r} A")
            check_width(c.get("Y", []), yw, f"$logic_not {name!r} Y")
            return
        if ctype == "$add":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            ok = ((aw, bw, yw, signed("A_SIGNED"), signed("B_SIGNED"))
                  in {(2, 32, 32, False, False), (32, 32, 32, True, True)})
            if not ok:
                fail(f"$add {name!r}: only unsigned 2+32->32 and signed 32+32->32 are accepted")
            check_width(c.get("A", []), aw, f"$add {name!r} A")
            check_width(c.get("B", []), bw, f"$add {name!r} B")
            check_width(c.get("Y", []), yw, f"$add {name!r} Y")
            return
        if ctype == "$sub":
            if not (W("A_WIDTH") == 33 and W("B_WIDTH") == 32 and W("Y_WIDTH") == 33
                    and signed("A_SIGNED") and signed("B_SIGNED")):
                fail(f"$sub {name!r}: only the signed 33-32->33 pattern is accepted")
            check_width(c.get("A", []), 33, f"$sub {name!r} A")
            check_width(c.get("B", []), 32, f"$sub {name!r} B")
            check_width(c.get("Y", []), 33, f"$sub {name!r} Y")
            return
        if ctype == "$mod":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            if signed("A_SIGNED") or signed("B_SIGNED"):
                fail(f"$mod {name!r}: signed $mod is not accepted (truncating smod)")
            if not (aw == bw == yw):
                fail(f"$mod {name!r}: A/B/Y widths differ")
            if not self._all_const(c.get("B", [])):
                fail(f"$mod {name!r}: B is not a literal")
            if self._const_val(c["B"]) == 0:
                fail(f"$mod {name!r}: B = 0")
            check_width(c.get("A", []), aw, f"$mod {name!r} A")
            check_width(c.get("B", []), bw, f"$mod {name!r} B")
            check_width(c.get("Y", []), yw, f"$mod {name!r} Y")
            return
        if ctype == "$shiftx":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            if signed("A_SIGNED"):
                fail(f"$shiftx {name!r}: signed A is not accepted")
            if not signed("B_SIGNED"):
                fail(f"$shiftx {name!r}: B_SIGNED must be 1")
            if not (aw == 4 and yw == 1):
                fail(f"$shiftx {name!r}: only A_WIDTH = 4 and Y_WIDTH = 1 are accepted")
            if bw > ARB_MAX_WIDTH:
                fail(f"$shiftx {name!r}: B_WIDTH > {ARB_MAX_WIDTH}")
            self._check_shiftx_amount(name, c.get("B", []), aw)
            check_width(c.get("A", []), aw, f"$shiftx {name!r} A")
            check_width(c.get("B", []), bw, f"$shiftx {name!r} B")
            check_width(c.get("Y", []), yw, f"$shiftx {name!r} Y")
            return
        if ctype == "$shift":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            if signed("A_SIGNED"):
                fail(f"$shift {name!r}: signed A is not accepted")
            if not signed("B_SIGNED"):
                fail(f"$shift {name!r}: B_SIGNED must be 1")
            if not (aw == 1 and yw == 4):
                fail(f"$shift {name!r}: only A_WIDTH = 1 and Y_WIDTH = 4 are accepted")
            if bw > ARB_MAX_WIDTH:
                fail(f"$shift {name!r}: B_WIDTH > {ARB_MAX_WIDTH}")
            self._check_shift_amount(name, c.get("B", []))
            check_width(c.get("A", []), aw, f"$shift {name!r} A")
            check_width(c.get("B", []), bw, f"$shift {name!r} B")
            check_width(c.get("Y", []), yw, f"$shift {name!r} Y")
            return
        if ctype == "$neg":
            aw, yw = W("A_WIDTH"), W("Y_WIDTH")
            if not signed("A_SIGNED"):
                fail(f"$neg {name!r}: unsigned A is not accepted")
            if aw != yw:
                fail(f"$neg {name!r}: A_WIDTH {aw} != Y_WIDTH {yw}")
            check_width(c.get("A", []), aw, f"$neg {name!r} A")
            check_width(c.get("Y", []), yw, f"$neg {name!r} Y")
            return
        if ctype in ("$or", "$and"):
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            if signed("A_SIGNED") or signed("B_SIGNED"):
                fail(f"{ctype} {name!r}: signed operands are not accepted")
            if not (aw == bw == yw):
                fail(f"{ctype} {name!r}: A/B/Y widths differ")
            check_width(c.get("A", []), aw, f"{ctype} {name!r} A")
            check_width(c.get("B", []), bw, f"{ctype} {name!r} B")
            check_width(c.get("Y", []), yw, f"{ctype} {name!r} Y")
            return
        if ctype == "$logic_and":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            if signed("A_SIGNED") or signed("B_SIGNED"):
                fail(f"$logic_and {name!r}: signed operands are not accepted")
            if not (aw == bw == yw == 1):
                fail(f"$logic_and {name!r}: only the 1-bit pattern is accepted")
            check_width(c.get("A", []), aw, f"$logic_and {name!r} A")
            check_width(c.get("B", []), bw, f"$logic_and {name!r} B")
            check_width(c.get("Y", []), yw, f"$logic_and {name!r} Y")
            return
        fail(f"unsupported cell type {ctype!r} at cell {name!r}")

    @staticmethod
    def _all_const(bits: list) -> bool:
        return all(isinstance(b, str) and b in ("0", "1") for b in bits)

    @staticmethod
    def _const_val(bits: list) -> int:
        return sum(int(b) << i for i, b in enumerate(bits))

    def _word_cell(self, bits: list) -> str | None:
        """The cell whose Y word is exactly `bits` (indices 0..n-1), or None."""
        if not bits or any(isinstance(b, str) for b in bits):
            return None
        first = self.bybit.get(bits[0])
        if first is None or first[0] != "cell":
            return None
        cell = first[1]
        for idx, bit in enumerate(bits):
            d = self.bybit.get(bit)
            if d is None or d[0] != "cell" or d[1] != cell or d[2] != idx:
                return None
        return cell

    def _check_shiftx_amount(self, name: str, bits: list, aw: int) -> None:
        if self._all_const(bits):
            value = self._const_val(bits)
            if not 0 <= value < aw:
                fail(f"$shiftx {name!r}: literal amount {value} is outside [0, {aw})")
            return
        cell = self._word_cell(bits)
        if cell is None:
            fail(f"$shiftx {name!r}: amount is neither a literal nor an in-range umod cone")
        mod = self.cells[cell]
        if mod.get("type") != "$mod":
            fail(f"$shiftx {name!r}: amount cone is {mod.get('type')!r}, not $mod")
        mc = mod.get("connections", {})
        if not self._all_const(mc.get("B", [])):
            fail(f"$shiftx {name!r}: umod divisor is not a literal")
        divisor = self._const_val(mc["B"])
        if not 0 < divisor <= aw:
            fail(f"$shiftx {name!r}: umod divisor {divisor} is outside (0, {aw}]")

    def _check_shift_amount(self, name: str, bits: list) -> None:
        cell = self._word_cell(bits)
        if cell is None:
            fail(f"$shift {name!r}: amount is not the frozen $neg cone")
        neg = self.cells[cell]
        if neg.get("type") != "$neg":
            fail(f"$shift {name!r}: amount cone is {neg.get('type')!r}, not $neg")

    # -- topology and expressions -----------------------------------------

    def _topological_order(self) -> list[str]:
        order: list[str] = []
        done: set[str] = set()
        active: set[str] = set()

        def visit(cell_name: str) -> None:
            if cell_name in done:
                return
            if cell_name in active:
                fail(f"combinational cycle through cell {cell_name!r}")
            active.add(cell_name)
            cell = self.cells[cell_name]
            for port, bits in cell.get("connections", {}).items():
                if port in ("Y", "Q", "CLK", "ARST"):
                    continue
                for bit in bits if isinstance(bits, list) else [bits]:
                    if isinstance(bit, str):
                        continue
                    d = self.bybit.get(bit)
                    if d is not None and d[0] == "cell":
                        visit(d[1])
            active.remove(cell_name)
            done.add(cell_name)
            order.append(cell_name)

        for cell_name in self.cells:
            visit(cell_name)
        return order

    @staticmethod
    def _lname(cell_name: str) -> str:
        return "c_" + re.sub(r"[^A-Za-z0-9_]", "_", cell_name)

    def _src_of(self, bit) -> tuple:
        if isinstance(bit, str):
            return ("const", bit, 0)
        d = self.bybit.get(bit)
        if d is None:
            fail(f"net bit {bit} is undriven")
        return d

    def _width_of(self, kind: str, name: str) -> int:
        if kind == "input":
            return len(self.ports[name]["bits"])
        if kind == "reg":
            return 2 if name == "ptr" else 4
        if kind == "cell":
            if name not in self.words:
                fail(f"internal: cell {name!r} is read before its emission")
            return self.words[name][1]
        fail(f"internal: unknown word source {(kind, name)!r}")

    def _name_expr(self, src: tuple) -> str:
        kind, name, _ = src
        if kind == "cell":
            return self._lname(name)
        if kind == "reg":
            return "s." + name
        if kind == "input":
            if name != "req":
                fail(f"input port {name!r} is not the frozen 4-bit request word")
            return "i"
        fail(f"internal: cannot name source {src!r}")

    def _bit_expr(self, src: tuple) -> str:
        kind, name, idx = src
        if kind == "const":
            return "true" if name == "1" else "false"
        return f"{self._name_expr(src)}.getLsbD {idx}"

    @staticmethod
    def _ext(term: str, width: int, want: int, signed: bool) -> str:
        if width == want:
            return term
        op = "signExtend" if signed else "zeroExtend"
        return f"(BitVec.{op} {want} {term})"

    @staticmethod
    def _sound(term: str, width: int, want: int) -> str:
        if width == want:
            return term
        return f"(BitVec.setWidth {want} {term})"

    def _word_expr(self, bits: list, signed: bool = False) -> str:
        n = len(bits)
        if self._all_const(bits):
            return f"({self._const_val(bits)} : BitVec {n})"
        srcs = [self._src_of(b) for b in bits]
        if all(s[0] == srcs[0][0] and s[1] == srcs[0][1] for s in srcs) \
                and [s[2] for s in srcs] == list(range(n)):
            if self._width_of(srcs[0][0], srcs[0][1]) == n:
                return self._name_expr(srcs[0])
        base = [s for s in srcs if s[0] != "const"]
        if base:
            bkind, bname, _ = base[0]
            if all(s[0] == bkind and s[1] == bname for s in base):
                idxs = [s[2] for s in srcs if s[0] == bkind and s[1] == bname]
                w0 = self._width_of(bkind, bname)
                if idxs == list(range(w0)) + [w0 - 1] * (n - w0):
                    return f"(BitVec.signExtend {n} {self._name_expr(base[0])})"
                if idxs == list(range(w0)) and all(
                        s[0] == "const" and s[1] == "0" for s in srcs[w0:]):
                    return f"(BitVec.zeroExtend {n} {self._name_expr(base[0])})"
        terms = []
        for i, s in enumerate(srcs):
            if s[0] == "const":
                if s[1] == "1":
                    terms.append(f"(2^{i})")
            else:
                terms.append(f"(if {self._bit_expr(s)} then 2^{i} else 0)")
        return f"(BitVec.ofNat {n} ({' + '.join(terms) if terms else '0'}))"

    def _shift_term(self, a: str, b: str, aw: int, yw: int, signed_a: bool) -> str:
        w = max(aw, yw)
        a2 = self._ext(a, aw, w, signed_a)
        body = (
            f"(if {b}.toInt >= 0 then {a2} >>> {b}.toNat "
            f"else {a2} <<< (-{b}).toNat)"
        )
        return self._sound(body, w, yw)

    def _cell_expr(self, name: str) -> tuple[str, int]:
        cell = self.cells[name]
        ctype = cell["type"]
        c = cell["connections"]
        p = cell.get("parameters", {})

        def W(key: str) -> int:
            return bit_width(p, key)

        def B(port: str) -> str:
            key = port + "_SIGNED"
            return self._word_expr(
                c[port],
                signed=(parse_bin(p.get(key, "0"), f"{ctype} {name!r} {key}") != 0)
                if key in p else False,
            )

        if ctype in ("$add", "$sub"):
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            a = self._ext(B("A"), aw, yw, parse_bin(p["A_SIGNED"], "A_SIGNED") != 0)
            b = self._ext(B("B"), bw, yw, parse_bin(p["B_SIGNED"], "B_SIGNED") != 0)
            return f"{a} {'+' if ctype == '$add' else '-'} {b}", yw
        if ctype == "$neg":
            return f"-{B('A')}", W("Y_WIDTH")
        if ctype == "$mod":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            a = self._ext(B("A"), aw, yw, False)
            b = self._ext(B("B"), bw, yw, False)
            return f"{a}.umod {b}", yw
        if ctype in ("$shift", "$shiftx"):
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            signed_a = parse_bin(p.get("A_SIGNED", "0"), "A_SIGNED") != 0
            return self._shift_term(B("A"), B("B"), aw, yw, signed_a), yw
        if ctype in ("$and", "$or"):
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            a = self._ext(B("A"), aw, yw, False)
            b = self._ext(B("B"), bw, yw, False)
            return f"{a} {'&&&' if ctype == '$and' else '|||'} {b}", yw
        if ctype == "$not":
            aw, yw = W("A_WIDTH"), W("Y_WIDTH")
            return f"~~~{self._ext(B('A'), aw, yw, False)}", yw
        if ctype == "$logic_not":
            yw = W("Y_WIDTH")
            return f"(if {B('A')} = 0 then (1 : BitVec {yw}) else 0)", yw
        if ctype == "$logic_and":
            yw = W("Y_WIDTH")
            return (
                f"(if ({B('A')} != 0) && ({B('B')} != 0) "
                f"then (1 : BitVec {yw}) else 0)",
                yw,
            )
        if ctype == "$eq":
            aw, bw, yw = W("A_WIDTH"), W("B_WIDTH"), W("Y_WIDTH")
            ww = max(aw, bw)
            a = self._ext(B("A"), aw, ww, parse_bin(p["A_SIGNED"], "A_SIGNED") != 0)
            b = self._ext(B("B"), bw, ww, parse_bin(p["B_SIGNED"], "B_SIGNED") != 0)
            return f"(if {a} = {b} then (1 : BitVec {yw}) else 0)", yw
        if ctype == "$mux":
            w = W("WIDTH")
            return f"(if {B('S')}.getLsbD 0 then {B('B')} else {B('A')})", w
        fail(f"unsupported cell type {ctype!r} at cell {name!r}")

    def _state_cones(self) -> tuple[str, str]:
        ptr_d = grant_d = None
        for name, cell in self.cells.items():
            if cell.get("type") != "$adff":
                continue
            width = bit_width(cell.get("parameters", {}), "WIDTH")
            expr = self._word_expr(cell["connections"]["D"])
            if width == 2:
                ptr_d = expr
            elif width == 4:
                grant_d = expr
        if ptr_d is None or grant_d is None:
            fail("missing ptr or grant $adff D cone")
        return ptr_d, grant_d

    # -- emission ----------------------------------------------------------

    def text(self) -> str:
        inventory: dict[str, int] = {}
        for cell in self.cells.values():
            inventory[cell["type"]] = inventory.get(cell["type"], 0) + 1
        inv = ", ".join(f"{t} {inventory[t]}" for t in sorted(inventory))
        lines = [
            "-- Generated by scripts/yosys_to_lean.py from a Yosys JSON netlist.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- source: {rel(self.path)}",
            f"-- json sha256: {self.sha256}",
            f"-- yosys: {YOSYS_VERSION}",
            f"-- pipeline: {ARB_PIPELINE}",
            f"-- module: {self.module_name}  parameters: N_REQ = 4 (monomorphic, bit-level cells)",
            f"-- cells: {len(self.cells)} ({inv})",
            f"-- accepted cells: {' '.join(ARB_ACCEPTED_CELLS)}",
            "-- the $shiftx amount is the 32-bit (ptr + m) umod 4; the link's",
            "-- shiftx_in_range proves the x-fill/negative branch is unreachable.",
            "-- no bv_decide, no native_decide, no custom axiom: the link file",
            "-- closes the 1,024-case table with `decide`.",
            "",
            "import Mathlib",
            "",
            "set_option autoImplicit false",
            "",
            "namespace SilicaMine.Spec.Gen.ArbiterN4",
            "",
            "/-- Generated state of `rr_arbiter` at `N_REQ = 4`: the two-bit rotating",
            "priority pointer and the four-bit registered grant word (64 states). -/",
            "structure GArbState where",
            "  /-- `ptr_q`: the rotating priority pointer. -/",
            "  ptr : BitVec 2",
            "  /-- `grant`: the registered grant word. -/",
            "  grant : BitVec 4",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- Netlist-derived clock-edge transition.  Every `$adff` contributes one",
            "state field; its asynchronous active-low reset is applied per register",
            "(`ARST_POLARITY = 0`, `ARST_VALUE = 0`). -/",
            "def step (s : GArbState) (rst_n : Bool) (i : BitVec 4) : GArbState :=",
        ]
        for name in self.order:
            if self.cells[name].get("type") == "$adff":
                continue
            expr, width = self._cell_expr(name)
            self.words[name] = (self._lname(name), width)
            lines.append(f"  let {self._lname(name)} : BitVec {width} := {expr}")
        self.ptr_d, self.grant_d = self._state_cones()
        lines += [
            f"  {{ ptr := (if rst_n then {self.ptr_d} else 0),",
            f"    grant := (if rst_n then {self.grant_d} else 0) }}",
            "",
            "/-- Netlist-derived combinational output: the four-bit registered `grant`",
            "port (a Moore output; the `ArbOutput` interface decode lives in the link). -/",
            "def out (s : GArbState) : BitVec 4 := s.grant",
            "",
            "/-- Post-reset state: the record of every `$adff` `ARST_VALUE` (zero). -/",
            "def init : GArbState := { ptr := 0, grant := 0 }",
            "",
            "end SilicaMine.Spec.Gen.ArbiterN4",
            "",
        ]
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# External-RTL mode: OpenTitan `prim_fifo_sync` at Depth = 2, Width = 8
# (task `opentitan-fifo`, issue #46).
#
# The existing monomorphic/family/arbiter/depth paths stay byte-frozen.  This
# mode consumes the checked-in Yosys 0.71 JSON of the *adapted* OpenTitan
# source (`external/opentitan/`, pinned commit) and emits the four structured
# definitions of `contract.json`: `GState`, `step`, `out`, `init`.
#
# Unlike the other modes, the 16-bit `storage` register is a single `$dff`
# whose write cone is a masked shift/or, and the read is a `$shiftx`.  The
# emitter therefore *evaluates* every cell under each concrete control
# assignment (wptr, rptr, under_rst, wvalid, rready, with clr_i tied to 0) and
# keeps the payload/memory leaves symbolic.  Under a concrete control the
# remaining cone is selective (each bit is a constant, one `wdata_i` bit or
# one `storage` bit); P3-P8 are then checked exhaustively over the 4 * 4 * 2 *
# 2 * 2 = 128 control assignments.  A non-selective payload dependency, an
# unsupported cell, a changed port, a census or SHA-256 mismatch exits 2 with
# no output file.
# ---------------------------------------------------------------------------

PRIM_JSON = ROOT / "research" / "tasks" / "opentitan-fifo" / "data" / "prim_fifo_d2_w8.json"
PRIM_OUT = ROOT / "SilicaMine" / "Spec" / "Gen" / "PrimFifoD2.lean"
PRIM_MODULE = "prim_fifo_sync"
PRIM_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
PRIM_YOSYS_VERSION = (
    "0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8), "
    "oss-cad-suite 2026-12-01"
)
PRIM_PIPELINE = (
    "read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv "
    "upstream/prim_fifo_sync_cnt.sv prim_fifo_sync.sv; "
    "chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 "
    "-set Secure 0 -set NeverClears 0 prim_fifo_sync; "
    "hierarchy -top prim_fifo_sync; proc; opt_clean; flatten; "
    "delete t:$scopeinfo; opt_clean; write_json "
    "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
)
PRIM_PARAMS = {
    "Depth": 2,
    "Width": 8,
    "Pass": 0,
    "OutputZeroIfEmpty": 1,
    "Secure": 0,
    "NeverClears": 0,
}
PRIM_CELL_CENSUS = {
    "$add": 5, "$adff": 3, "$and": 7, "$dff": 1, "$eq": 3, "$mul": 2,
    "$mux": 11, "$neg": 2, "$not": 9, "$or": 1, "$shift": 2, "$shiftx": 1,
    "$sub": 2,
}
PRIM_ACCEPTED_CELLS = tuple(sorted(PRIM_CELL_CENSUS))
PRIM_PORTS = {
    "clk_i": ("input", 1),
    "rst_ni": ("input", 1),
    "clr_i": ("input", 1),
    "wvalid_i": ("input", 1),
    "wready_o": ("output", 1),
    "wdata_i": ("input", 8),
    "rvalid_o": ("output", 1),
    "rready_i": ("input", 1),
    "rdata_o": ("output", 8),
    "full_o": ("output", 1),
    "depth_o": ("output", 2),
    "err_o": ("output", 1),
}
PRIM_WPTR_NET = "genblk1.gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q"
PRIM_RPTR_NET = "genblk1.gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q"
PRIM_UNDER_NET = "genblk1.gen_normal_fifo.under_rst"
PRIM_STORAGE_NET = "genblk1.gen_normal_fifo.storage"


class PrimFifoD2Image:
    """The checked-in adapted OpenTitan `prim_fifo_sync` image (Depth 2, Width 8).

    `_analyze` derives the state, checks the asynchronous-reset values and the
    port map (P1-P2, P8-P9), then `_check_cones` exhaustively evaluates the
    netlist over the concrete control space and compares every D cone and
    output cone with the frozen laws (P3-P8).  The emitted text is
    deterministic and never blackboxes.
    """

    def __init__(self, json_path: Path) -> None:
        self.path = Path(json_path)
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{self.path}: cannot read the prim_fifo_sync image: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        if self.sha256 != PRIM_SHA256:
            fail(f"P9: image sha256 is {self.sha256}, the contract pins {PRIM_SHA256}")
        try:
            payload = json.loads(raw.decode("utf-8"))
            modules = payload["modules"]
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
            fail(f"{self.path}: not a Yosys JSON with modules: {exc}")
        if set(modules) != {PRIM_MODULE}:
            fail(f"P1: the image has modules {sorted(modules)}, "
                 f"expected exactly {[PRIM_MODULE]}")
        self.module = modules[PRIM_MODULE]
        self.cells = self.module["cells"]
        self.ports = self.module["ports"]
        self.netnames = self.module["netnames"]
        self._check_parameters()
        self._check_ports()
        self._check_census()
        self._scan_producers()
        self._identify_state()
        self._check_reset()
        self._check_clr()
        self._check_cones()

    # -- P1 / P9 -------------------------------------------------------------

    def _check_parameters(self) -> None:
        defaults = self.module.get("parameter_default_values", {})
        got = {k: parse_bin(v, f"P1: parameter {k}") for k, v in defaults.items()}
        if got != PRIM_PARAMS:
            fail(f"P1: elaborated parameters are {got}, the contract pins {PRIM_PARAMS}")

    def _check_ports(self) -> None:
        if set(self.ports) != set(PRIM_PORTS):
            fail(f"P1: ports {sorted(self.ports)}, the frozen map is {sorted(PRIM_PORTS)}")
        for name, (direction, width) in sorted(PRIM_PORTS.items()):
            entry = self.ports[name]
            if entry.get("direction") != direction:
                fail(f"P1: port {name!r} is {entry.get('direction')}, not {direction}")
            if len(entry["bits"]) != width:
                fail(f"P1: port {name!r} has {len(entry['bits'])} bits, "
                     f"the frozen map says {width}")
        err = self.ports["err_o"]["bits"]
        if not (len(err) == 1 and err == ["0"]):
            fail(f"P8: err_o is {err}, not the constant 0")

    def _check_census(self) -> None:
        census: dict[str, int] = {}
        for cell in self.cells.values():
            census[cell["type"]] = census.get(cell["type"], 0) + 1
        if census != PRIM_CELL_CENSUS:
            fail(f"P9: cell census {census}, the contract pins {PRIM_CELL_CENSUS}")
        if len(self.cells) != sum(PRIM_CELL_CENSUS.values()):
            fail(f"P9: {len(self.cells)} cells, the census sums to "
                 f"{sum(PRIM_CELL_CENSUS.values())}")

    def _scan_producers(self) -> None:
        self.producers: dict = {}
        for name, entry in self.ports.items():
            if entry.get("direction") != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                if isinstance(bit, str):
                    continue
                self.producers.setdefault(bit, ("port", name, idx))
        for name, cell in self.cells.items():
            for port in ("Y", "Q"):
                for idx, bit in enumerate(cell["connections"].get(port, [])):
                    if isinstance(bit, str):
                        continue
                    if bit in self.producers:
                        fail(f"P1: net bit {bit} is driven twice "
                             f"(second driver {name}.{port})")
                    self.producers[bit] = ("cell", name, idx)

    # -- P2 / P8 -------------------------------------------------------------

    def _state_cell(self, net: str, ctype: str, width: int) -> str:
        if net not in self.netnames:
            fail(f"P2: the netname {net!r} is missing")
        bits = self.netnames[net]["bits"]
        if len(bits) != width:
            fail(f"P2: {net!r} has {len(bits)} bits, expected {width}")
        hits = [n for n, c in self.cells.items()
                if c["type"] == ctype and c["connections"].get("Q") == bits]
        if len(hits) != 1:
            fail(f"P2: {len(hits)} {ctype} cells drive the Q bits of {net!r}")
        return hits[0]

    def _identify_state(self) -> None:
        depth = PRIM_PARAMS["Depth"]
        width = PRIM_PARAMS["Width"]
        self.depth = depth
        self.word_width = width
        self.wptr_cell = self._state_cell(PRIM_WPTR_NET, "$adff", 2)
        self.rptr_cell = self._state_cell(PRIM_RPTR_NET, "$adff", 2)
        self.under_cell = self._state_cell(PRIM_UNDER_NET, "$adff", 1)
        self.storage_cell = self._state_cell(PRIM_STORAGE_NET, "$dff", depth * width)
        self.wptr_bits = list(self.cells[self.wptr_cell]["connections"]["Q"])
        self.rptr_bits = list(self.cells[self.rptr_cell]["connections"]["Q"])
        self.under_bits = list(self.cells[self.under_cell]["connections"]["Q"])
        self.storage_bits = list(self.cells[self.storage_cell]["connections"]["Q"])
        adffs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        dffs = [n for n, c in self.cells.items() if c["type"] == "$dff"]
        if len(adffs) != 3 or len(dffs) != 1:
            fail(f"P2: expected three $adff and one $dff, got {len(adffs)} and {len(dffs)}")
        for cell in (self.wptr_cell, self.rptr_cell, self.under_cell):
            conns = self.cells[cell]["connections"]
            if conns["CLK"] != self.ports["clk_i"]["bits"]:
                fail(f"P2: {cell!r} is not on clk_i")
            if conns["ARST"] != self.ports["rst_ni"]["bits"]:
                fail(f"P2: {cell!r} is not on rst_ni")
        conns = self.cells[self.storage_cell]["connections"]
        if conns["CLK"] != self.ports["clk_i"]["bits"]:
            fail(f"P2: {self.storage_cell!r} is not on clk_i")

    def _check_reset(self) -> None:
        expectations = [
            (self.wptr_cell, 2, 0),
            (self.rptr_cell, 2, 0),
            (self.under_cell, 1, 1),
        ]
        for cell, width, value in expectations:
            params = self.cells[cell]["parameters"]
            if parse_bin(params["WIDTH"], f"P2: {cell}.WIDTH") != width:
                fail(f"P2: {cell!r} WIDTH is not {width}")
            if parse_bin(params["CLK_POLARITY"], f"P2: {cell}.CLK_POLARITY") != 1:
                fail(f"P2: {cell!r} is not rising-edge")
            if parse_bin(params["ARST_POLARITY"], f"P2: {cell}.ARST_POLARITY") != 0:
                fail(f"P2: {cell!r} is not active-low reset")
            got = parse_bin(params["ARST_VALUE"], f"P2: {cell}.ARST_VALUE")
            if got != value:
                fail(f"P2: {cell!r} ARST_VALUE is {got}, expected {value}")
        params = self.cells[self.storage_cell]["parameters"]
        if parse_bin(params["CLK_POLARITY"], "P2: $dff.CLK_POLARITY") != 1:
            fail("P2: the storage $dff is not rising-edge")
        if "ARST" in self.cells[self.storage_cell]["connections"]:
            fail("P2: the storage $dff has a reset; the contract says it has none")

    def _check_clr(self) -> None:
        """P8: `clr_i` is tied 0 in the model, so it may only drive the two
        counter-clear `$mux` selects (the `Secure = 0` clear path)."""
        clr = self.ports["clr_i"]["bits"]
        consumers = []
        for name, cell in self.cells.items():
            for port, bits in cell["connections"].items():
                if port in ("Y", "Q"):
                    continue
                if set(bits) & set(clr):
                    consumers.append((name, cell["type"], port))
        for name, ctype, port in consumers:
            if ctype != "$mux" or port != "S":
                fail(f"P8: clr_i reaches {name} ({ctype}.{port}); the model ties it 0")
        if len(consumers) != 2:
            fail(f"P8: clr_i drives {len(consumers)} select(s), expected the two "
                 f"counter-clear muxes")

    # -- exhaustive control evaluation --------------------------------------

    def _bit(self, bit):
        if isinstance(bit, str):
            if bit == "0":
                return ("c", 0)
            if bit == "1":
                return ("c", 1)
            fail(f"P1: x/z net constant {bit!r} in the image")
        if bit in self._ctrl:
            return ("c", self._ctrl[bit])
        if bit in self._pay:
            return self._pay[bit]
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"P1: net bit {bit} is undriven")
        kind, name, idx = prod
        if kind == "port":
            fail(f"P1: input port {name!r} bit {idx} was not assigned")
        return self._cell_word(name)[idx]

    def _word(self, bits):
        return tuple(self._bit(b) for b in bits)

    @staticmethod
    def _extend(word, width: int, signed: bool):
        if len(word) >= width:
            return word[:width]
        if signed:
            top = word[-1]
            if top[0] != "c":
                fail("P1: sign extension of a symbolic payload word")
            fill = top
        else:
            fill = ("c", 0)
        return tuple(word) + tuple(fill for _ in range(width - len(word)))

    @staticmethod
    def _as_int(word, what: str) -> int:
        value = 0
        for idx, bit in enumerate(word):
            if bit[0] != "c":
                fail(f"P1: {what} is not constant under this control assignment")
            value |= bit[1] << idx
        return value

    @staticmethod
    def _const_word(value: int, width: int):
        return tuple(("c", (value >> i) & 1) for i in range(width))

    def _signed(self, params, port: str) -> bool:
        key = f"{port}_SIGNED"
        return parse_bin(params.get(key, "0"), f"P1: {key}") != 0

    def _cell_word(self, name: str):
        if name in self._cmemo:
            return self._cmemo[name]
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        params = cell.get("parameters", {})
        if ctype in ("$adff", "$dff"):
            fail(f"P1: the register {name!r} was read as a combinational cell")
        Y = conns["Y"]
        width = len(Y)

        def operand(port: str):
            return self._extend(self._word(conns[port]), width,
                                self._signed(params, port))

        if ctype == "$not":
            a = operand("A")
            out = []
            for v in a:
                if v[0] != "c":
                    fail(f"P1: payload inversion in {name!r}")
                out.append(("c", 1 - v[1]))
        elif ctype in ("$and", "$or"):
            a, b = operand("A"), operand("B")
            out = []
            for va, vb in zip(a, b):
                if va[0] == "c" and vb[0] == "c":
                    out.append(("c", va[1] & vb[1] if ctype == "$and" else va[1] | vb[1]))
                elif ctype == "$and":
                    if va[0] == "c" and va[1] == 0:
                        out.append(("c", 0))
                    elif vb[0] == "c" and vb[1] == 0:
                        out.append(("c", 0))
                    elif va[0] == "c" and va[1] == 1:
                        out.append(vb)
                    elif vb[0] == "c" and vb[1] == 1:
                        out.append(va)
                    else:
                        fail(f"P1: payload $and of two non-constant bits in {name!r}")
                else:
                    if va[0] == "c" and va[1] == 1:
                        out.append(("c", 1))
                    elif vb[0] == "c" and vb[1] == 1:
                        out.append(("c", 1))
                    elif va[0] == "c" and va[1] == 0:
                        out.append(vb)
                    elif vb[0] == "c" and vb[1] == 0:
                        out.append(va)
                    else:
                        fail(f"P1: payload $or of two non-constant bits in {name!r}")
        elif ctype == "$mux":
            s = self._bit(conns["S"][0])
            if s[0] != "c":
                fail(f"P1: a payload bit selects the $mux {name!r}")
            out = tuple(operand("B") if s[1] else operand("A"))
        elif ctype == "$eq":
            width = max(len(conns["A"]), len(conns["B"]))
            a = self._extend(self._word(conns["A"]), width, self._signed(params, "A"))
            b = self._extend(self._word(conns["B"]), width, self._signed(params, "B"))
            value = 1 if a == b else 0
            for bit in a + b:
                if bit[0] != "c":
                    fail(f"P1: the payload is compared at {name!r}")
            out = [("c", value)]
        elif ctype in ("$add", "$sub", "$mul"):
            yw = parse_bin(params["Y_WIDTH"], f"P1: {name}.Y_WIDTH")
            aw = parse_bin(params["A_WIDTH"], f"P1: {name}.A_WIDTH")
            bw = parse_bin(params["B_WIDTH"], f"P1: {name}.B_WIDTH")
            a = self._extend(self._word(conns["A"]), aw, self._signed(params, "A"))
            b = self._extend(self._word(conns["B"]), bw, self._signed(params, "B"))
            av = self._as_int(a, name)
            bv = self._as_int(b, name)
            raw = av + bv if ctype == "$add" else av - bv if ctype == "$sub" else av * bv
            out = list(self._const_word(raw & ((1 << yw) - 1), width))
        elif ctype == "$neg":
            aw = parse_bin(params["A_WIDTH"], f"P1: {name}.A_WIDTH")
            a = self._extend(self._word(conns["A"]), aw, self._signed(params, "A"))
            av = self._as_int(a, name)
            out = list(self._const_word((-av) & ((1 << width) - 1), width))
        elif ctype in ("$shift", "$shiftx"):
            aw = parse_bin(params["A_WIDTH"], f"P1: {name}.A_WIDTH")
            bw = parse_bin(params["B_WIDTH"], f"P1: {name}.B_WIDTH")
            alen = max(aw, width)
            a = self._extend(self._word(conns["A"]), alen, self._signed(params, "A"))
            b = self._extend(self._word(conns["B"]), bw, self._signed(params, "B"))
            amount = self._as_int(b, f"{name}.B")
            if self._signed(params, "B") and amount >= (1 << (bw - 1)):
                amount -= 1 << bw
            # Yosys $shift: positive B shifts right, negative B shifts left.
            fill = ("c", 0) if ctype == "$shift" else ("x",)
            out = []
            for i in range(width):
                src = i + amount
                if 0 <= src < alen:
                    out.append(a[src])
                else:
                    if fill[0] == "x":
                        fail(f"P1: $shiftx {name!r} fills an x into an observed bit")
                    out.append(fill)
        else:
            fail(f"P1: no evaluation rule for {ctype!r} at {name!r}")
        result = tuple(out)
        self._cmemo[name] = result
        return result

    @staticmethod
    def _want(word, values) -> bool:
        return word == tuple(("c", v) for v in values)

    def _check_assignment(self, wp: int, rp: int, ur: int, wv: int, rr: int) -> None:
        depth = self.depth
        width = self.word_width
        self._ctrl = {
            self.ports["clk_i"]["bits"][0]: 0,
            self.ports["rst_ni"]["bits"][0]: 1,
            self.ports["clr_i"]["bits"][0]: 0,
            self.ports["wvalid_i"]["bits"][0]: wv,
            self.ports["rready_i"]["bits"][0]: rr,
        }
        for idx, bit in enumerate(self.wptr_bits):
            self._ctrl[bit] = (wp >> idx) & 1
        for idx, bit in enumerate(self.rptr_bits):
            self._ctrl[bit] = (rp >> idx) & 1
        self._ctrl[self.under_bits[0]] = ur
        self._pay = {}
        for idx, bit in enumerate(self.ports["wdata_i"]["bits"]):
            self._pay[bit] = ("l", "in", idx)
        for idx, bit in enumerate(self.storage_bits):
            self._pay[bit] = ("l", "mem", idx)
        self._cmemo = {}

        full = wp == (rp + 2) % (1 << len(self.wptr_bits))
        empty = wp == rp
        push = bool(wv and not full and not ur)
        pop = bool(rr and not empty and not ur)
        what = f"wptr={wp} rptr={rp} under_rst={ur} wvalid={wv} rready={rr}"

        # P3/P4: the two wrap pointers advance by +1 (mod 4) on push/pop and
        # are cleared by the active-low reset (checked separately, P2).
        want_wptr = ((wp + 1) % (1 << len(self.wptr_bits))) if push else wp
        want_rptr = ((rp + 1) % (1 << len(self.rptr_bits))) if pop else rp
        got_wptr = self._word(self.cells[self.wptr_cell]["connections"]["D"])
        got_rptr = self._word(self.cells[self.rptr_cell]["connections"]["D"])
        if not self._want(got_wptr, [(want_wptr >> i) & 1 for i in range(len(got_wptr))]):
            fail(f"P3: wptr' is not {want_wptr} for {what}")
        if not self._want(got_rptr, [(want_rptr >> i) & 1 for i in range(len(got_rptr))]):
            fail(f"P3: rptr' is not {want_rptr} for {what}")
        got_under = self._word(self.cells[self.under_cell]["connections"]["D"])
        if not self._want(got_under, [0] * len(got_under)):
            fail(f"P4: under_rst' is not 0 after reset is deasserted for {what}")

        # P5: the 16-bit storage D cone is hold-or-update at wptr % 2.
        got_mem = self._word(self.cells[self.storage_cell]["connections"]["D"])
        want_mem = []
        for i in range(depth * width):
            if push and i // width == wp % depth:
                want_mem.append(("l", "in", i % width))
            else:
                want_mem.append(("l", "mem", i))
        if got_mem != tuple(want_mem):
            fail(f"P5: the storage D cone is not the canonical write for {what}")

        # P6: rdata_o is `empty ? 0 : mem (rptr % 2)`; the empty 0 is required.
        got_read = self._word(self.ports["rdata_o"]["bits"])
        want_read = []
        for i in range(width):
            if empty:
                want_read.append(("c", 0))
            else:
                want_read.append(("l", "mem", (rp % depth) * width + i))
        if got_read != tuple(want_read):
            fail(f"P6: rdata_o is not the empty-zero / indexed read for {what}")

        # P7 (outValid on invariant states) and P8 (the other outputs).
        got_wready = self._bit(self.ports["wready_o"]["bits"][0])
        if got_wready != ("c", int(not full and not ur)):
            fail(f"P7: wready_o is not !full && !under_rst for {what}")
        got_rvalid = self._bit(self.ports["rvalid_o"]["bits"][0])
        if got_rvalid != ("c", int(not empty)):
            fail(f"P7: rvalid_o is not !empty for {what}")
        # The emitted `outValid` is `!empty && !underRst` (contract P7).  The
        # netlist's Pass = 0 `rvalid_o` is `!empty`; the two agree on every
        # state with `underRst = false`, i.e. on `primFifoInv`, and differ only
        # on the unreachable `underRst = true && !empty` states.
        if ur == 0 and got_rvalid != ("c", int((not empty) and (not ur))):
            fail(f"P7: outValid disagrees with rvalid_o on an invariant state for {what}")
        got_full = self._bit(self.ports["full_o"]["bits"][0])
        if got_full != ("c", int(full)):
            fail(f"P3: full_o is not wptr == rptr + 2 for {what}")
        got_depth = self._word(self.ports["depth_o"]["bits"])
        want_depth = self._expected_depth(wp, rp)
        if not self._want(got_depth, [(want_depth >> i) & 1 for i in range(len(got_depth))]):
            fail(f"P8: depth_o is not the prim_fifo_sync_cnt decode for {what}")
        self.checks += 1

    def _expected_depth(self, wp: int, rp: int) -> int:
        depth = self.depth
        full = wp == (rp + 2) % (1 << len(self.wptr_bits))
        wmsb, rmsb = (wp >> 1) & 1, (rp >> 1) & 1
        wlo, rlo = wp & 1, rp & 1
        if full:
            return depth
        if wmsb == rmsb:
            return (wlo - rlo) % 4
        return (depth - rlo + wlo) % 4

    def _check_cones(self) -> None:
        self.checks = 0
        for wp in range(1 << len(self.wptr_bits)):
            for rp in range(1 << len(self.rptr_bits)):
                for ur in (0, 1):
                    for wv in (0, 1):
                        for rr in (0, 1):
                            self._check_assignment(wp, rp, ur, wv, rr)
        if self.checks != 128:
            fail(f"P9: checked {self.checks} control assignments, expected 128")

    # -- emission ------------------------------------------------------------

    def body(self) -> str:
        d = self.depth
        w = self.word_width
        return (
            f"def step (s : GState) (rst_n : Bool) (i : FifoInput (BitVec {w})) : GState :=\n"
            f"  if !rst_n then\n"
            f"    {{ wptr := 0, rptr := 0, underRst := true, mem := s.mem }}\n"
            f"  else\n"
            f"    let push := i.inValid && (!(s.wptr == s.rptr + {d})) && (!s.underRst)\n"
            f"    let pop := i.outReady && (!(s.wptr == s.rptr)) && (!s.underRst)\n"
            f"    {{ wptr := if push then s.wptr + 1 else s.wptr\n"
            f"      rptr := if pop then s.rptr + 1 else s.rptr\n"
            f"      underRst := false\n"
            f"      mem := if push then\n"
            f"          Function.update s.mem ⟨s.wptr.toNat % {d}, Nat.mod_lt _ (by decide)⟩ i.inData\n"
            f"        else s.mem }}\n"
            f"\n"
            f"def out (s : GState) : FifoOutput (BitVec {w}) :=\n"
            f"  {{ outValid := (!(s.wptr == s.rptr)) && (!s.underRst)\n"
            f"    outData := if (!(s.wptr == s.rptr)) && (!s.underRst) then\n"
            f"        some (s.mem ⟨s.rptr.toNat % {d}, Nat.mod_lt _ (by decide)⟩)\n"
            f"      else none\n"
            f"    inReady := (!(s.wptr == s.rptr + {d})) && (!s.underRst) }}\n"
            f"\n"
            f"def init : GState :=\n"
            f"  {{ wptr := 0, rptr := 0, underRst := true, mem := fun _ => 0 }}"
        )

    def text(self) -> str:
        census = ", ".join(f"{t} {PRIM_CELL_CENSUS[t]}" for t in sorted(PRIM_CELL_CENSUS))
        d = self.depth
        w = self.word_width
        lines = [
            "-- Generated by scripts/yosys_to_lean.py --prim-fifo-d2; DO NOT EDIT.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            "-- task: opentitan-fifo (issue #46), external OpenTitan prim_fifo_sync",
            "-- source: lowRISC/opentitan commit d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e",
            "--   adapted by external/opentitan/patches/prim_fifo_sync.patch",
            "--   (flat 16-bit storage) and external/opentitan/shim/prim_util_pkg.sv",
            "--   (vbits assignment form); the claim is about the adapted netlist.",
            f"-- image: {rel(self.path)}",
            f"-- image sha256: {self.sha256}",
            f"-- module: {PRIM_MODULE}  instance: Depth = {d}, Width = {w}, "
            f"Pass = 0, OutputZeroIfEmpty = 1,",
            f"--   Secure = 0, NeverClears = 0 (monomorphic)",
            f"-- yosys: {PRIM_YOSYS_VERSION}",
            f"-- pipeline: {PRIM_PIPELINE}",
            f"-- cells: {len(self.cells)} ({census})",
            "-- accepted cells: " + " ".join(PRIM_ACCEPTED_CELLS),
            "-- state: wptr_wrap_cnt_q (2-bit $adff, ARST 0), rptr_wrap_cnt_q "
            "(2-bit $adff, ARST 0),",
            "--   under_rst (1-bit $adff, ARST 1), storage (16-bit $dff, no reset,",
            f"--   split into {d} words of {w} bits).",
            "-- checked: every one of 4 x 4 x 2 x 2 x 2 = 128 concrete control",
            "--   assignments (wptr, rptr, under_rst, wvalid, rready; clr_i tied 0)",
            "--   is evaluated against P3-P8, with wdata_i and storage symbolic;",
            "--   the storage D cone is hold-or-update at wptr % 2, the read cone is",
            "--   empty ? 0 : mem (rptr % 2).",
            "-- convention: the storage register has no reset, so the generated step",
            "--   holds `mem` when rst_n is low; the write cone is checked on the",
            "--   reset-deasserted branch only.  rvalid_o is `!empty` (Pass = 0), so",
            "--   the model's extra `!underRst` in `outValid` is equivalent on every",
            "--   state with underRst = false (primFifoInv); the two differ only on",
            "--   the unreachable `underRst = true && !empty` states.",
            "-- no bv_decide, no native_decide, no custom axiom.",
            "",
            "import SilicaMine.Spec.RtlSyncFifo",
            "",
            "set_option autoImplicit false",
            "",
            "namespace SilicaMine.Spec.Gen.PrimFifoD2",
            "",
            "open SilicaMine.Spec SilicaMine.Protocol",
            "",
            f"/-- Generated state of the adapted OpenTitan `prim_fifo_sync` at",
            f"`Depth = {d}`, `Width = {w}`: the two 2-bit wrap pointers of",
            "`prim_fifo_sync_cnt`, the one-cycle `under_rst` flag and the flat",
            f"{d * w}-bit `storage` register split into {d} {w}-bit words.  The",
            "`$dff` storage carries no reset; `init` is the raw `$adff` ARST state. -/",
            "structure GState where",
            "  /-- `wptr_wrap_cnt_q`, the wrap write pointer. -/",
            f"  wptr : BitVec {len(self.wptr_bits)}",
            "  /-- `rptr_wrap_cnt_q`, the wrap read pointer. -/",
            f"  rptr : BitVec {len(self.rptr_bits)}",
            "  /-- `under_rst`, high for one cycle after reset. -/",
            "  underRst : Bool",
            f"  /-- `storage`, folded into {d} words of {w} bits. -/",
            f"  mem : Fin {d} → BitVec {w}",
            "",
            "/-- Netlist-derived clock-edge transition: the `$adff` cones with the",
            "active-low reset (`ARST_VALUE` 0/0/1) and the `$dff` storage with the",
            "checked canonical write (hold on reset).  `clr_i` is tied to `false`;",
            "`push`/`pop` use the checked `full`/`empty` decode. -/",
            self.body(),
            "",
            "end SilicaMine.Spec.Gen.PrimFifoD2",
            "",
        ]
        return "\n".join(lines)

    def report(self) -> dict:
        return {
            "cells": len(self.cells),
            "sha256": self.sha256,
            "checks": self.checks,
            "depth": self.depth,
            "width": self.word_width,
        }


# ---------------------------------------------------------------------------
# Stateful external block mode (issue #50, task `prim-arbiter-curiosity`)
#
# The pre-existing paths above stay byte-frozen.  This additive mode consumes
# the checked-in 18-cell JSON of the adapted OpenTitan `prim_arbiter_ppc` at
# N=4, DW=32, EnDataPort=0 (Yosys 0.71, shimA/ layout).  It refuses any change
# in SHA, census, ports, parameters, cell type, register reset or net name.
# Every cell is simulated bit-accurately under all 16 masks x 16 requests x
# 2 ready values; the closed forms emitted below are accepted only when they
# agree with the cell simulation (and with the named nets) on all 512 points.
# No blackbox, no x/z, no hand-edited Lean.
# ---------------------------------------------------------------------------

PPC_JSON = (ROOT / "research" / "tasks" / "prim-arbiter-curiosity" / "data" /
            "prim_arbiter_ppc_n4_edp0.json")
PPC_OUT = ROOT / "SilicaMine" / "Spec" / "Gen" / "PrimArbiterPpcN4.lean"
PPC_EXPECTED_JSON_SHA256 = (
    "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
)
PPC_YOSYS = "0.71+164 (git sha1 9e75a4385)"
PPC_PIPELINE = (
    "read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv "
    "shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; "
    "chparam -set N 4 -set EnDataPort 0 prim_arbiter_ppc; "
    "hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; "
    "delete t:$scopeinfo; opt_clean; write_json <out>"
)
PPC_ACCEPTED_CELLS = (
    "$adff", "$and", "$logic_and", "$logic_not", "$mux", "$or",
    "$reduce_or", "$xor",
)
PPC_CENSUS = {
    "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
    "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1,
}
PPC_PORTS = {
    "clk_i": ("input", 1), "rst_ni": ("input", 1), "req_chk_i": ("input", 1),
    "req_i": ("input", 4), "data_i": ("input", 32), "ready_i": ("input", 1),
    "gnt_o": ("output", 4), "idx_o": ("output", 2), "valid_o": ("output", 1),
    "data_o": ("output", 32),
}
PPC_NETS = (
    "gen_normal_case.mask", "gen_normal_case.mask_next",
    "gen_normal_case.masked_req", "gen_normal_case.arb_req",
    "gen_normal_case.ppc_out", "gen_normal_case.winner",
    "gnt_o", "idx_o", "valid_o", "data_o",
)


def ppc_word(bits: list[int] | int) -> int:
    """A Yosys bit list (LSB first) as an integer, or a constant 0/1."""
    if isinstance(bits, int):
        return bits
    return sum(int(b) << i for i, b in enumerate(bits))


class PpcN4Image:
    """Bit-accurate reader for the pinned `prim_arbiter_ppc` image."""

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{path}: cannot read the pinned JSON: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        if self.sha256 != PPC_EXPECTED_JSON_SHA256:
            fail(f"{rel(path)}: sha256 {self.sha256} != {PPC_EXPECTED_JSON_SHA256}")
        try:
            payload = json.loads(raw.decode("utf-8"))
            modules = payload["modules"]
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
            fail(f"{rel(path)}: not a Yosys JSON with modules: {exc}")
        module_name = "prim_arbiter_ppc"
        if module_name not in modules:
            fail(f"{rel(path)}: module {module_name!r} not found")
        self.module = modules[module_name]
        defaults = self.module.get("parameter_default_values", {})
        if set(defaults) != {"N", "DW", "EnDataPort"}:
            fail(f"parameter set {sorted(defaults)} is not N/DW/EnDataPort")
        for key, want in (("N", 4), ("DW", 32), ("EnDataPort", 0)):
            got = parse_bin(defaults[key], f"parameter {key!r}")
            if got != want:
                fail(f"parameter {key} = {got}, expected {want}")
        self.cells = self.module.get("cells", {})
        self.ports = self.module.get("ports", {})
        self.netnames = self.module.get("netnames", {})
        self._check_structure()
        self._scan_producers()
        self.ast_memo: dict[str, list[tuple]] = {}
        self.concrete_memo: dict[str, list[int]] = {}
        self.checks = 0
        self._verify()

    # -- pin checks ---------------------------------------------------------

    def _check_structure(self) -> None:
        census: dict[str, int] = {}
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype not in PPC_ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at {name!r}")
            census[ctype] = census.get(ctype, 0) + 1
        if census != PPC_CENSUS:
            fail(f"cell census {json.dumps(dict(sorted(census.items())))} != "
                 f"{json.dumps(dict(sorted(PPC_CENSUS.items())))}")
        if set(self.ports) != set(PPC_PORTS):
            fail(f"ports {sorted(self.ports)} != {sorted(PPC_PORTS)}")
        for port, (direction, width) in PPC_PORTS.items():
            entry = self.ports[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r} != {direction!r}")
            bits = entry.get("bits", [])
            if len(bits) != width:
                fail(f"port {port!r}: width {len(bits)} != {width}")
        for net in PPC_NETS:
            if net not in self.netnames:
                fail(f"missing pinned net name {net!r}")
        regs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        if len(regs) != 1:
            fail(f"expected exactly one $adff, found {len(regs)}")
        reg = self.cells[regs[0]]
        p = reg.get("parameters", {})
        if parse_bin(p["WIDTH"], "mask WIDTH") != 4:
            fail("the sole $adff is not 4 bits wide")
        if parse_bin(p["ARST_POLARITY"], "mask ARST_POLARITY") != 0:
            fail("mask reset is not active-low (ARST_POLARITY = 0)")
        if parse_bin(p["ARST_VALUE"], "mask ARST_VALUE") != 0:
            fail("mask ARST_VALUE is not zero")
        if parse_bin(p["CLK_POLARITY"], "mask CLK_POLARITY") != 1:
            fail("mask register is not rising-edge")
        if reg["connections"]["Q"] != self.netnames["gen_normal_case.mask"]["bits"]:
            fail("the $adff Q is not the pinned `gen_normal_case.mask` net")
        if reg["connections"]["ARST"] != self.ports["rst_ni"]["bits"]:
            fail("the $adff ARST is not rst_ni")
        if reg["connections"]["CLK"] != self.ports["clk_i"]["bits"]:
            fail("the $adff CLK is not clk_i")
        if self.netnames["data_o"]["bits"] != ["1"] * 32:
            fail("data_o is not the all-ones constant at EnDataPort = 0")
        self.reg_name = regs[0]

    def _scan_producers(self) -> None:
        producers: dict[object, tuple] = {}

        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: constant {bit!r} where a net bit was expected")
            if bit in producers:
                fail(f"net bit {bit} is multi-driven: {producers[bit]} and {producer}")
            producers[bit] = producer

        for port, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                add(bit, ("input", port, idx), f"port {port!r}")
        for name, cell in self.cells.items():
            if cell["type"] == "$adff":
                for idx, bit in enumerate(cell["connections"]["Q"]):
                    add(bit, ("reg", idx), f"$adff {name!r} Q")
            else:
                for idx, bit in enumerate(cell["connections"]["Y"]):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")
        self.producers = producers

    # -- symbolic and concrete bit evaluators ------------------------------

    def bit_ast(self, bit, stack: frozenset) -> tuple:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return ("const", int(bit))
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        if prod[0] == "reg":
            return ("mask", prod[1])
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return ("req", idx)
            if port == "ready_i":
                return ("ready",)
            fail(f"the control cone reads {port!r}; only req_i and ready_i are allowed")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.ast_memo:
            self.ast_memo[name] = self.cell_ast(name, frozenset(stack | {name}))
        return self.ast_memo[name][prod[2]]

    def cell_ast(self, name: str, stack: frozenset) -> list[tuple]:
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        p = cell.get("parameters", {})
        a = [self.bit_ast(b, stack) for b in conns.get("A", [])]
        b = [self.bit_ast(b, stack) for b in conns.get("B", [])]
        s = [self.bit_ast(x, stack) for x in conns.get("S", [])]
        if ctype in ("$and", "$or", "$xor"):
            if len(a) != len(b):
                fail(f"{name}: operand width mismatch")
            out = [(ctype[1:], x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            if len(s) != 1 or len(a) != len(b):
                fail(f"{name}: $mux select/word width mismatch")
            out = [("mux", s[0], x, y) for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [("orall", a)]
        elif ctype == "$logic_not":
            out = [("not", ("orall", a))]
        elif ctype == "$logic_and":
            if len(a) != 1 or len(b) != 1:
                fail(f"{name}: logic_and is only accepted on control bits")
            out = [("and", a[0], b[0])]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        y = conns.get("Y", [])
        if len(y) != len(out):
            fail(f"{name}: Y width {len(y)} != evaluated width {len(out)}")
        return out

    @staticmethod
    def eval_ast(expr: tuple, env: dict) -> bool:
        kind = expr[0]
        if kind == "const":
            return bool(expr[1])
        if kind == "req":
            return bool(env["req"][expr[1]])
        if kind == "mask":
            return bool(env["mask"][expr[1]])
        if kind == "ready":
            return bool(env["ready"])
        if kind == "and":
            return PpcN4Image.eval_ast(expr[1], env) and PpcN4Image.eval_ast(expr[2], env)
        if kind == "or":
            return PpcN4Image.eval_ast(expr[1], env) or PpcN4Image.eval_ast(expr[2], env)
        if kind == "xor":
            return PpcN4Image.eval_ast(expr[1], env) != PpcN4Image.eval_ast(expr[2], env)
        if kind == "not":
            return not PpcN4Image.eval_ast(expr[1], env)
        if kind == "orall":
            return any(PpcN4Image.eval_ast(x, env) for x in expr[1])
        if kind == "mux":
            # Y = S ? B : A (Yosys `$mux`: A is the false arm).
            return (PpcN4Image.eval_ast(expr[3], env) if PpcN4Image.eval_ast(expr[1], env)
                    else PpcN4Image.eval_ast(expr[2], env))
        fail(f"internal: unknown AST node {kind!r}")

    def concrete_bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return int(bit)
        prod = self.producers[bit]
        if prod[0] == "reg":
            return env["mask"][prod[1]]
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return env["req"][idx]
            if port == "ready_i":
                return int(env["ready"])
            fail(f"the control cone reads {port!r}")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.concrete_memo:
            self.concrete_memo[name] = self.concrete_cell(name, env,
                                                          frozenset(stack | {name}))
        return self.concrete_memo[name][prod[2]]

    def concrete_cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.cells[name]
        ctype = cell["type"]
        p = cell.get("parameters", {})
        c = cell["connections"]

        def bits(port: str) -> list[int]:
            return [self.concrete_bit(x, env, stack) for x in c.get(port, [])]

        a, b, s = bits("A"), bits("B"), bits("S")
        if ctype in ("$and", "$or", "$xor"):
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y}[ctype]
            out = [op(x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            out = [y if s[0] else x for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [int(any(a))]
        elif ctype == "$logic_not":
            out = [int(not any(a))]
        elif ctype == "$logic_and":
            out = [a[0] & b[0]]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        for port, key in (("A", "A_WIDTH"), ("B", "B_WIDTH"), ("Y", "Y_WIDTH")):
            if key in p and len(c.get(port, [])) != parse_bin(p[key], f"{name}.{key}"):
                fail(f"{name}: {port} width differs from its parameter")
        return out

    # -- exhaustive agreement check ----------------------------------------

    def _verify(self) -> None:
        d_bits = self.cells[self.reg_name]["connections"]["D"]
        ports_out = ("gnt_o", "idx_o", "valid_o", "data_o")
        for mask in range(1 << 4):
            for req in range(1 << 4):
                for ready in (False, True):
                    env = {"mask": [(mask >> i) & 1 for i in range(4)],
                           "req": [(req >> i) & 1 for i in range(4)],
                           "ready": ready}
                    self.concrete_memo = {}
                    self.ast_memo = {}
                    masked = mask & req
                    arb = masked if masked else req
                    # ppc_out[i] = OR_{j <= i} arb_req[j]
                    p = 0
                    for i in range(4):
                        if arb & ((1 << (i + 1)) - 1):
                            p |= 1 << i
                    winner = p ^ ((p << 1) & 0xF)
                    valid = req != 0
                    if valid and ready:
                        next_mask = (p << 1) & 0xF
                    elif valid and not ready:
                        next_mask = p
                    else:
                        next_mask = mask
                    gnt = winner if ready else 0
                    idx = (3 if winner & 8 else 2 if winner & 4
                           else 1 if winner & 2 else 0)
                    # 1. the emitted symbolic cone must equal the cell cone
                    for bit in d_bits:
                        want = self.concrete_bit(bit, env, frozenset())
                        got = int(self.eval_ast(self.bit_ast(bit, frozenset()), env))
                        if want != got:
                            fail(f"AST/cell mismatch on mask D at mask={mask} "
                                 f"req={req} ready={ready}")
                        self.checks += 1
                    for port in ports_out:
                        for i, bit in enumerate(self.ports[port]["bits"]):
                            want = self.concrete_bit(bit, env, frozenset())
                            got = int(self.eval_ast(self.bit_ast(bit, frozenset()), env))
                            if want != got:
                                fail(f"AST/cell mismatch on {port}[{i}] at "
                                     f"mask={mask} req={req} ready={ready}")
                            self.checks += 1
                    # 2. the named nets must be the closed forms we emit
                    named = {
                        "gen_normal_case.masked_req": (masked, 4),
                        "gen_normal_case.arb_req": (arb, 4),
                        "gen_normal_case.ppc_out": (p, 4),
                        "gen_normal_case.winner": (winner, 4),
                        "gen_normal_case.mask_next": ((p << 1) & 0xF, 4),
                        "gen_normal_case.mask": (mask, 4),
                        "gnt_o": (gnt, 4),
                        "idx_o": (idx, 2),
                        "valid_o": (int(valid), 1),
                        "data_o": (0xFFFFFFFF, 32),
                    }
                    for net, (want, width) in named.items():
                        bits = self.netnames[net]["bits"]
                        if len(bits) != width:
                            fail(f"net {net!r} has width {len(bits)}, expected {width}")
                        for i, bit in enumerate(bits):
                            got = self.concrete_bit(bit, env, frozenset())
                            if got != ((want >> i) & 1):
                                fail(f"net {net!r}[{i}] differs from the emitted "
                                     f"closed form at mask={mask} req={req} "
                                     f"ready={ready}")
                            self.checks += 1
                    # 3. the next-state word itself (before the async reset)
                    for i in range(4):
                        got = self.concrete_bit(d_bits[i], env, frozenset())
                        if got != ((next_mask >> i) & 1):
                            fail(f"mask D[{i}] differs from maskNext at mask={mask} "
                                 f"req={req} ready={ready}")
                        self.checks += 1

    # -- emission -----------------------------------------------------------

    def text(self) -> str:
        census = ", ".join(f"{t} {PPC_CENSUS[t]}" for t in sorted(PPC_CENSUS))
        trues = ", ".join(["true"] * 32)
        return "\n".join([
            "-- Generated by scripts/yosys_to_lean.py --prim-arbiter-ppc-n4.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- source: {rel(self.path)}",
            f"-- json sha256: {self.sha256}",
            f"-- yosys: {PPC_YOSYS}",
            f"-- pipeline: {PPC_PIPELINE}",
            "-- module: prim_arbiter_ppc  parameters: N = 4, DW = 32, EnDataPort = 0",
            f"-- cells: {len(self.cells)} ({census})",
            f"-- accepted cells: {' '.join(PPC_ACCEPTED_CELLS)}",
            f"-- all {len(self.cells)} cells were simulated for all 16 masks x 16 "
            f"requests x 2 ready values ({self.checks} bit checks); the emitted",
            "-- closed forms agree with the cell cone and every pinned net name.",
            "-- no bv_decide, no native_decide, no custom axiom: the link file",
            "-- closes the one-step theorems over the 16x16x2 state/input space.",
            "",
            "import Mathlib",
            "",
            "set_option autoImplicit false",
            "",
            "namespace SilicaMine.Spec.Gen.PrimArbiterPpcN4",
            "",
            "/-- Combinational observables of the adapted OpenTitan block. -/",
            "structure PpcOut where",
            "  /-- `gnt_o`, LE: `gnt.getLsbD i` grants requester `i`. -/",
            "  gnt : BitVec 4",
            "  /-- `idx_o`, the leading-one index. -/",
            "  idx : BitVec 2",
            "  /-- `valid_o`, `req_i != 0`. -/",
            "  valid : Bool",
            "  /-- `data_o`, the constant all-ones word at `EnDataPort = 0`. -/",
            "  data : BitVec 32",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- The sole `$adff`: the 4-bit rotating mask. -/",
            "structure GState where",
            "  mask : BitVec 4",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- `masked_req = mask & req`; a zero mask lets the raw request through. -/",
            "def arbReq (s : GState) (req : BitVec 4) : BitVec 4 :=",
            "  let masked := s.mask &&& req",
            "  if masked = 0 then req else masked",
            "",
            "/-- Prefix OR of `arbReq`: `ppc[i] = OR_{j<=i} arbReq[j]`. -/",
            "def ppcOut (s : GState) (req : BitVec 4) : BitVec 4 :=",
            "  let a := arbReq s req",
            "  BitVec.ofBoolListLE",
            "    [a.getLsbD 0,",
            "     a.getLsbD 0 || a.getLsbD 1,",
            "     a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2,",
            "     a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3]",
            "",
            "/-- `winner = ppc_out ^ {ppc_out[2:0], 0}`, one-hot-or-zero. -/",
            "def winner (s : GState) (req : BitVec 4) : BitVec 4 :=",
            "  (ppcOut s req) ^^^ ((ppcOut s req) <<< 1)",
            "",
            "/-- The leading-one index, priority 3 > 2 > 1 > 0. -/",
            "def index (s : GState) (req : BitVec 4) : BitVec 2 :=",
            "  let w := winner s req",
            "  if w.getLsbD 3 then 3 else if w.getLsbD 2 then 2",
            "  else if w.getLsbD 1 then 1 else 0",
            "",
            "/-- Mask update, before the asynchronous reset: on acceptance the",
            "-- prefix-OR word shifts left; under backpressure it is held whole. -/",
            "def maskNext (s : GState) (req : BitVec 4) (ready : Bool) : BitVec 4 :=",
            "  let p := ppcOut s req",
            "  let v := req != 0",
            "  if v && ready then BitVec.ofBoolListLE [false, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2]",
            "  else if v && !ready then p else s.mask",
            "",
            "/-- Netlist-derived clock-edge transition (active-low async reset). -/",
            "def step (s : GState) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState :=",
            "  { mask := if rst_n then maskNext s req ready else 0 }",
            "",
            "/-- Netlist-derived combinational output. -/",
            "def out (s : GState) (req : BitVec 4) (ready : Bool) : PpcOut :=",
            "  { gnt := if ready then winner s req else 0",
            "    idx := index s req",
            "    valid := req != 0",
            f"    data := BitVec.ofBoolListLE [{trues}] }}",
            "",
            "/-- The post-reset state: `ARST_VALUE = 0000`. -/",
            "def init : GState := { mask := 0 }",
            "",
            "end SilicaMine.Spec.Gen.PrimArbiterPpcN4",
            "",
        ]) + ""


# Async-FIFO mode (issue #58, task `cdc-fifo-async`)
# ---------------------------------------------------------------------------
# Additive only: every emitter path above (including all `--prim-*` paths) is
# byte-frozen.  This mode consumes the checked-in 59-cell JSON of the
# two-item-shim adapted OpenTitan `prim_fifo_async` at Depth=4, Width=8
# (Yosys 0.71, `shim/` + `upstream/` layout).  SHA, census, ports, parameters,
# cell types, register resets and pinned net names are all refused on change.
# Every cell is evaluated bit-accurately and the emitted closed forms are
# accepted only when they agree with the cell cone.  No blackbox, no x/z, no
# hand-edited Lean.
# ---------------------------------------------------------------------------

ASYNC_JSON = (ROOT / "research" / "tasks" / "cdc-fifo-async" / "data" /
              "prim_fifo_async_d4_w8.json")
ASYNC_OUT = ROOT / "SilicaMine" / "Spec" / "Gen" / "PrimFifoAsyncD4W8.lean"
ASYNC_EXPECTED_JSON_SHA256 = (
    "290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08"
)
ASYNC_YOSYS = "0.71+164 (git sha1 9e75a4385)"
ASYNC_PIPELINE = (
    "read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv "
    "shim/prim_flop_2sync.sv upstream/prim_fifo_async.sv; "
    "chparam -set Depth 4 -set Width 8 -set OutputZeroIfEmpty 0 "
    "-set OutputZeroIfInvalid 0 prim_fifo_async; "
    "hierarchy -top prim_fifo_async; proc; opt_clean; flatten; "
    "delete t:$scopeinfo; opt_clean; write_json <out>"
)
ASYNC_ACCEPTED_CELLS = (
    "$add", "$adff", "$and", "$eq", "$memrd", "$memwr_v2", "$mux",
    "$not", "$sub", "$xor",
)
ASYNC_CENSUS = {
    "$add": 4, "$adff": 9, "$and": 2, "$eq": 5, "$memrd": 1,
    "$memwr_v2": 1, "$mux": 17, "$not": 4, "$sub": 12, "$xor": 4,
}
ASYNC_PORTS = {
    "clk_wr_i": ("input", 1), "rst_wr_ni": ("input", 1),
    "wvalid_i": ("input", 1), "wready_o": ("output", 1),
    "wdata_i": ("input", 8), "wdepth_o": ("output", 3),
    "clk_rd_i": ("input", 1), "rst_rd_ni": ("input", 1),
    "rvalid_o": ("output", 1), "rready_i": ("input", 1),
    "rdata_o": ("output", 8), "rdepth_o": ("output", 3),
}
# $adff cell -> emitted field.  `rsync2`/`wsync2` are the FIRST stages (intq),
# `rsync1`/`wsync1` the second stages (the cross-domain q_o nets).
ASYNC_REG_FIELDS = {
    "$flatten\\sync_rptr.$procdff$282": "rsync1",
    "$flatten\\sync_rptr.$procdff$287": "rsync2",
    "$flatten\\sync_wptr.$procdff$282": "wsync1",
    "$flatten\\sync_wptr.$procdff$287": "wsync2",
    "$procdff$257": "rptrSync",
    "$procdff$262": "rgray",
    "$procdff$267": "rptr",
    "$procdff$272": "wgray",
    "$procdff$277": "wptr",
}
ASYNC_QNETS = {
    "wptr": "fifo_wptr_q", "wgray": "fifo_wptr_gray_q",
    "rptr": "fifo_rptr_q", "rgray": "fifo_rptr_gray_q",
    "wsync1": "fifo_wptr_gray_sync", "wsync2": "sync_wptr.intq",
    "rsync1": "fifo_rptr_gray_sync", "rsync2": "sync_rptr.intq",
    "rptrSync": "fifo_rptr_sync_q",
}
ASYNC_RESULT_NETS = (
    "g_full_gray_conversion.dec2gray$func$upstream/prim_fifo_async.sv:271$111.$result",
    "g_full_gray_conversion.dec2gray$func$upstream/prim_fifo_async.sv:272$112.$result",
)


def async_dec2gray(d: int) -> int:
    """Closed form of the pinned netlist `dec2gray` at PTR_WIDTH=3, Depth=4."""
    sub = (4 - (d & 3) - 1) & 7
    din = sub if d & 4 else d
    din &= 3
    return (din ^ (din >> 1)) | (d & 4)


def async_gray2dec(g: int) -> int:
    """Closed form of the pinned netlist `gray2dec` at PTR_WIDTH=3, Depth=4."""
    b1 = (g >> 1) & 1
    tmp = (b1 << 1) | (b1 ^ (g & 1))
    return (((3 - tmp) & 3) | 4) if (g & 4) else tmp


class AsyncD4W8Image:
    """Bit-accurate reader and verifier for the pinned async-FIFO image."""

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{path}: cannot read the pinned async JSON: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        if self.sha256 != ASYNC_EXPECTED_JSON_SHA256:
            fail(f"{rel(path)}: sha256 {self.sha256} != {ASYNC_EXPECTED_JSON_SHA256}")
        try:
            payload = json.loads(raw.decode("utf-8"))
            modules = payload["modules"]
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
            fail(f"{rel(path)}: not a Yosys JSON with modules: {exc}")
        if "prim_fifo_async" not in modules:
            fail(f"{rel(path)}: module 'prim_fifo_async' not found")
        self.module = modules["prim_fifo_async"]
        defaults = self.module.get("parameter_default_values", {})
        want_params = {"Depth": 4, "Width": 8, "OutputZeroIfEmpty": 0,
                       "OutputZeroIfInvalid": 0}
        if set(defaults) != set(want_params):
            fail(f"parameter set {sorted(defaults)} != {sorted(want_params)}")
        for key, want in want_params.items():
            got = parse_bin(defaults[key], f"parameter {key!r}")
            if got != want:
                fail(f"parameter {key} = {got}, expected {want}")
        self.cells = self.module.get("cells", {})
        self.ports = self.module.get("ports", {})
        self.netnames = self.module.get("netnames", {})
        self._check_structure()
        self._scan_producers()
        self.checks = 0
        self._verify()

    # -- pin checks ---------------------------------------------------------

    def _check_structure(self) -> None:
        census: dict[str, int] = {}
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype not in ASYNC_ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at {name!r}")
            census[ctype] = census.get(ctype, 0) + 1
        if census != ASYNC_CENSUS:
            fail(f"cell census {json.dumps(dict(sorted(census.items())))} != "
                 f"{json.dumps(dict(sorted(ASYNC_CENSUS.items())))}")
        if set(self.ports) != set(ASYNC_PORTS):
            fail(f"ports {sorted(self.ports)} != {sorted(ASYNC_PORTS)}")
        for port, (direction, width) in ASYNC_PORTS.items():
            entry = self.ports[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r} != {direction!r}")
            if len(entry.get("bits", [])) != width:
                fail(f"port {port!r}: width {len(entry.get('bits', []))} != {width}")
        for net in list(ASYNC_QNETS.values()) + list(ASYNC_RESULT_NETS):
            if net not in self.netnames:
                fail(f"missing pinned net name {net!r}")
            if len(self.netnames[net]["bits"]) != 3:
                fail(f"pinned net {net!r} is not 3 bits wide")
        regs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        if set(regs) != set(ASYNC_REG_FIELDS):
            fail(f"$adff cell set {sorted(regs)} != {sorted(ASYNC_REG_FIELDS)}")
        self.reg_bits: dict[str, list] = {}
        for cell_name, field in ASYNC_REG_FIELDS.items():
            cell = self.cells[cell_name]
            p = cell.get("parameters", {})
            if parse_bin(p["WIDTH"], f"{cell_name}.WIDTH") != 3:
                fail(f"{cell_name}: $adff is not 3 bits wide")
            if parse_bin(p["ARST_POLARITY"], f"{cell_name}.ARST_POLARITY") != 0:
                fail(f"{cell_name}: reset is not active-low")
            if parse_bin(p["ARST_VALUE"], f"{cell_name}.ARST_VALUE") != 0:
                fail(f"{cell_name}: ARST_VALUE is not 000")
            if parse_bin(p["CLK_POLARITY"], f"{cell_name}.CLK_POLARITY") != 1:
                fail(f"{cell_name}: not rising-edge")
            q = cell["connections"]["Q"]
            if q != self.netnames[ASYNC_QNETS[field]]["bits"]:
                fail(f"{cell_name}: Q is not the pinned net {ASYNC_QNETS[field]!r}")
            want_clk = "clk_wr_i" if field in (
                "rsync1", "rsync2", "rptrSync", "wgray", "wptr") else "clk_rd_i"
            want_rst = "rst_wr_ni" if want_clk == "clk_wr_i" else "rst_rd_ni"
            if cell["connections"]["CLK"] != self.ports[want_clk]["bits"]:
                fail(f"{cell_name}: CLK is not {want_clk}")
            if cell["connections"]["ARST"] != self.ports[want_rst]["bits"]:
                fail(f"{cell_name}: ARST is not {want_rst}")
            self.reg_bits[field] = q
        memrd = [n for n, c in self.cells.items() if c["type"] == "$memrd"]
        memwr = [n for n, c in self.cells.items() if c["type"] == "$memwr_v2"]
        if len(memrd) != 1 or len(memwr) != 1:
            fail("expected exactly one $memrd and one $memwr_v2")
        rd, wr = self.cells[memrd[0]], self.cells[memwr[0]]
        for cell in (rd, wr):
            p = cell["parameters"]
            if parse_bin(p["ABITS"], "memory ABITS") != 2:
                fail("storage is not a 4-word array")
            if parse_bin(p["WIDTH"], "memory WIDTH") != 8:
                fail("storage words are not 8 bits")
            if p["MEMID"] != "\\storage":
                fail("memory is not the pinned \\storage")
        if rd["connections"]["ADDR"] != self.netnames["fifo_rptr_q"]["bits"][:2]:
            fail("$memrd ADDR is not fifo_rptr_q[1:0]")
        if rd["connections"]["DATA"] != self.ports["rdata_o"]["bits"]:
            fail("$memrd DATA is not rdata_o")
        if wr["connections"]["CLK"] != self.ports["clk_wr_i"]["bits"]:
            fail("$memwr_v2 is not on clk_wr_i")
        for port in ("EN", "CLK"):
            if any(b != "x" for b in rd["connections"][port]):
                fail(f"$memrd {port} is not pinned to x")
        self.memrd_name, self.memwr_name = memrd[0], memwr[0]

    def _scan_producers(self) -> None:
        producers: dict[object, tuple] = {}

        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: constant {bit!r} where a net bit was expected")
            if bit in producers:
                fail(f"net bit {bit} is multi-driven: {producers[bit]} and {producer}")
            producers[bit] = producer

        for port, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                add(bit, ("input", port, idx), f"port {port!r}")
        for name, cell in self.cells.items():
            ctype = cell["type"]
            if ctype == "$adff":
                for idx, bit in enumerate(cell["connections"]["Q"]):
                    add(bit, ("reg", ASYNC_REG_FIELDS[name], idx), f"$adff {name!r} Q")
            elif ctype == "$memwr_v2":
                continue
            elif ctype == "$memrd":
                for idx, bit in enumerate(cell["connections"]["DATA"]):
                    add(bit, ("memrd", idx), f"$memrd {name!r} DATA")
            else:
                for idx, bit in enumerate(cell["connections"]["Y"]):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")
        self.producers = producers

    # -- concrete bit-level evaluation --------------------------------------

    def bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return int(bit)
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        kind = prod[0]
        if kind == "input":
            return env["in"][prod[1]][prod[2]]
        if kind == "reg":
            return env["reg"][prod[1]][prod[2]]
        if kind == "memrd":
            addr_bits = [self.bit(b, env, stack) for b in
                         self.cells[self.memrd_name]["connections"]["ADDR"]]
            addr = sum(v << i for i, v in enumerate(addr_bits))
            return (env["mem"][addr] >> prod[1]) & 1
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        key = (name, prod[2])
        if key not in env["memo"]:
            env["memo"][key] = self.cell(name, env, frozenset(stack | {name}))
        return env["memo"][key][prod[2]]

    def cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.cells[name]
        ctype = cell["type"]
        c = cell["connections"]
        p = cell.get("parameters", {})

        def bits(port: str) -> list[int]:
            return [self.bit(b, env, stack) for b in c.get(port, [])]

        a, b, s = bits("A"), bits("B"), bits("S")
        if ctype in ("$and", "$or", "$xor"):
            if len(a) != len(b):
                fail(f"{name}: operand width mismatch")
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y}[ctype]
            out = [op(x, y) for x, y in zip(a, b)]
        elif ctype == "$eq":
            if len(a) != len(b):
                fail(f"{name}: $eq operand width mismatch")
            av = sum(v << i for i, v in enumerate(a))
            bv = sum(v << i for i, v in enumerate(b))
            out = [int(av == bv)]
        elif ctype == "$mux":
            if len(s) != 1 or len(a) != len(b):
                fail(f"{name}: $mux select/word width mismatch")
            out = [y if s[0] else x for x, y in zip(a, b)]
        elif ctype == "$not":
            out = [1 - x for x in a]
        elif ctype in ("$add", "$sub"):
            av = sum(v << i for i, v in enumerate(a))
            bv = sum(v << i for i, v in enumerate(b))
            val = (av + bv) if ctype == "$add" else (av - bv)
            out = [(val >> i) & 1 for i in range(len(c["Y"]))]
            for port, key in (("A", "A_WIDTH"), ("B", "B_WIDTH"), ("Y", "Y_WIDTH")):
                if key in p and len(c[port]) != parse_bin(p[key], f"{name}.{key}"):
                    fail(f"{name}: {port} width differs from its parameter")
        else:
            fail(f"unsupported cell type {ctype!r} at {name!r}")
        if len(out) != len(c["Y"]):
            fail(f"{name}: evaluated Y width {len(out)} != {len(c['Y'])}")
        return out

    # -- closed-form verification -------------------------------------------

    def _env(self, fields: dict[str, int], inputs: dict[str, list[int]],
             mem: list[int]) -> dict:
        reg = {k: [(v >> i) & 1 for i in range(3)] for k, v in fields.items()}
        return {"in": inputs, "reg": reg, "mem": mem, "memo": {}}

    def _bitval(self, bit, env: dict) -> int:
        return self.bit(bit, env, frozenset())

    def _check_bits(self, bits: list, want: int, env: dict, what: str) -> None:
        got = sum(self._bitval(b, env) << i for i, b in enumerate(bits))
        if got != want:
            fail(f"{what}: netlist gives {got}, emitted closed form gives {want}")
        self.checks += 1

    def _one_assignment(self, wptr: int, rptr: int, rsync1: int, wsync1: int,
                        rsync2: int, wsync2: int, inc_w: bool, inc_r: bool,
                        mem: list[int]) -> None:
        fields = {
            "wptr": wptr, "wgray": async_dec2gray(wptr),
            "rptr": rptr, "rgray": async_dec2gray(rptr),
            "rsync1": rsync1, "rsync2": rsync2,
            "wsync1": wsync1, "wsync2": wsync2,
            "rptrSync": async_gray2dec(rsync1),
        }
        inputs = {"wvalid_i": [int(inc_w)], "rready_i": [int(inc_r)],
                  "wdata_i": [1, 0, 1, 1, 0, 0, 1, 0]}
        env = self._env(fields, inputs, mem)
        d = async_gray2dec(rsync1)
        wready = int(not (wptr == (d ^ 4)))
        empty = int(async_gray2dec(wsync1) == rptr)
        wp = ((wptr + 1) & 7) if (inc_w and wready) else wptr
        rp = ((rptr + 1) & 7) if (inc_r and not empty) else rptr
        want_d = {
            "wptr": wp, "wgray": async_dec2gray(wp),
            "rptr": rp, "rgray": async_dec2gray(rp),
            "rptrSync": d,
            "rsync1": rsync2, "rsync2": async_dec2gray(rptr),
            "wsync1": wsync2, "wsync2": async_dec2gray(wptr),
        }
        for name, field in ASYNC_REG_FIELDS.items():
            self._check_bits(self.cells[name]["connections"]["D"],
                             want_d[field], env, f"D[{field}]")
        full_w = int(wptr == (d ^ 4))
        dw = async_gray2dec(rsync1)
        dr = async_gray2dec(wsync1)
        full_r = int(dr == (rptr ^ 4))
        wd = (4 if full_w else
              ((wptr & 3) - (dw & 3)) & 7
              if (wptr >> 2) == (dw >> 2)
              else (4 - (dw & 3) + (wptr & 3)) & 7)
        rd = (4 if full_r else
              ((dr & 3) - (rptr & 3)) & 7
              if (dr >> 2) == (rptr >> 2)
              else (4 - (rptr & 3) + (dr & 3)) & 7)
        want_out = {
            "wready_o": (wready, 1), "rvalid_o": (1 - empty, 1),
            "wdepth_o": (wd, 3), "rdepth_o": (rd, 3),
            "rdata_o": (mem[rptr & 3], 8),
        }
        for port, (want, width) in want_out.items():
            bits = self.ports[port]["bits"]
            got = sum(self._bitval(b, env) << i for i, b in enumerate(bits))
            if got != want:
                fail(f"port {port!r} gives {got}, emitted closed form gives "
                     f"{want} at wptr={wptr} rptr={rptr}")
            self.checks += 1

    def _verify(self) -> None:
        mem = [((k * 37 + 11) & 0xFF) for k in range(4)]
        # 1. The two dec2gray result cones are the emitted closed form.
        for d in range(8):
            fields = {k: 0 for k in ASYNC_QNETS}
            fields["wptr"], fields["wgray"] = d, async_dec2gray(d)
            fields["rptr"], fields["rgray"] = d, async_dec2gray(d)
            env = self._env(fields, {"wvalid_i": [0], "rready_i": [0],
                                     "wdata_i": [0] * 8}, mem)
            for idx, net in enumerate(ASYNC_RESULT_NETS):
                # `$result` is dec2gray(ptr + 1) (the increment cone), not dec2gray(ptr).
                self._check_bits(self.netnames[net]["bits"],
                                 async_dec2gray((d + 1) & 7), env,
                                 f"dec2gray[{idx}] at d={d}")
        # 2. Every register D cone and every output port, all pointer pairs.
        for wptr in range(8):
            for rptr in range(8):
                g_w, g_r = async_dec2gray(wptr), async_dec2gray(rptr)
                for inc_w, inc_r in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    self._one_assignment(wptr, rptr, g_r, g_w, g_r, g_w,
                                         bool(inc_w), bool(inc_r), mem)
        # 3. Cover arbitrary Gray sync codes too (they can be metastable).
        for rsync1 in range(8):
            for wsync1 in range(8):
                for inc_w, inc_r in ((0, 0), (1, 1)):
                    self._one_assignment(3, 2, rsync1, wsync1, 0, 0,
                                         bool(inc_w), bool(inc_r), mem)

    # -- emission -----------------------------------------------------------

    def text(self) -> str:
        census = ", ".join(f"{t} {ASYNC_CENSUS[t]}" for t in sorted(ASYNC_CENSUS))
        return "\n".join([
            "-- Generated by scripts/yosys_to_lean.py --prim-fifo-async-d4-w8.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- source: {rel(self.path)}",
            f"-- json sha256: {self.sha256}",
            f"-- yosys: {ASYNC_YOSYS}",
            f"-- pipeline: {ASYNC_PIPELINE}",
            "-- module: prim_fifo_async  parameters: Depth = 4, Width = 8, "
            "OutputZeroIfEmpty = 0, OutputZeroIfInvalid = 0",
            f"-- cells: {len(self.cells)} ({census})",
            f"-- accepted cells: {' '.join(ASYNC_ACCEPTED_CELLS)}",
            f"-- all {self.checks} bit checks agree with the emitted closed forms;",
            "-- the conversion nets, all nine $adff D cones and all six output",
            "-- ports were evaluated bit-accurately for all pointer pairs and",
            "-- a covering set of Gray sync codes on both clocks.",
            "-- no bv_decide, no native_decide, no custom axiom: the protocol link",
            "-- is in Spec.CdcFifoAsync.",
            "",
            "import Mathlib",
            "",
            "set_option autoImplicit false",
            "",
            "namespace SilicaMine.Spec.Gen.PrimFifoAsyncD4W8",
            "",
            "/-- Netlist-derived two-clock state.  `wptr`/`wgray` and `rptr`/`rgray`",
            "-- are the binary and Gray pointer registers of the two domains;",
            "-- `rsync2`/`rsync1` are sync_rptr stage 1/2 (write clock) and",
            "-- `wsync2`/`wsync1` are sync_wptr stage 1/2 (read clock); `rptrSync`",
            "-- is the registered synced read pointer used by the full test.",
            "-- All nine $adff reset to 000. -/",
            "structure GState where",
            "  wptr : BitVec 3",
            "  wgray : BitVec 3",
            "  rptr : BitVec 3",
            "  rgray : BitVec 3",
            "  rsync1 : BitVec 3",
            "  rsync2 : BitVec 3",
            "  wsync1 : BitVec 3",
            "  wsync2 : BitVec 3",
            "  rptrSync : BitVec 3",
            "  mem : Fin 4 → BitVec 8",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- The netlist's `dec2gray` closed form at Depth=4, PTR_WIDTH=3:",
            "-- `4 - {0, d[1:0]} - 1` for the upper half, reflected Gray, MSB = d[2]. -/",
            "def dec2gray (d : BitVec 3) : BitVec 3 :=",
            "  let s : BitVec 3 := 3 - (d &&& 7)",
            "  let v : BitVec 3 := if d.getLsbD 2 then s else d",
            "  ((v &&& 3) ^^^ ((v &&& 3) >>> 1)) ||| (d &&& 4)",
            "",
            "/-- The netlist's `gray2dec` closed form at PTR_WIDTH=3. -/",
            "def gray2dec (g : BitVec 3) : BitVec 3 :=",
            "  let b1 := g.getLsbD 1",
            "  let b0 := g.getLsbD 0",
            "  let t : BitVec 3 := (if b1 then 2 else 0) ||| (if b1 != b0 then 1 else 0)",
            "  if g.getLsbD 2 then (3 - t) ||| 4 else t",
            "",
            "/-- Netlist `full_wclk`: `wptr == (gray2dec rsync1) ^ 4`. -/",
            "def fullW (s : GState) : Bool := s.wptr == (gray2dec s.rsync1 ^^^ 4)",
            "",
            "/-- Netlist `full_rclk` / `empty_rclk` in the read clock domain. -/",
            "def fullR (s : GState) : Bool := gray2dec s.wsync1 == (s.rptr ^^^ 4)",
            "def emptyR (s : GState) : Bool := gray2dec s.wsync1 == s.rptr",
            "",
            "/-- Netlist-derived writer clock edge (after reset; `init` is reset). -/",
            "def step_w (s : GState) (wvalid : Bool) (wdata : BitVec 8) : GState :=",
            "  let inc := wvalid && !fullW s",
            "  let wptr := if inc then s.wptr + 1 else s.wptr",
            "  let wgray := if inc then dec2gray wptr else s.wgray",
            "  { s with",
            "    wptr := wptr,",
            "    wgray := wgray,",
            "    rsync1 := s.rsync2,",
            "    rsync2 := s.rgray,",
            "    rptrSync := gray2dec s.rsync2,",
            "    mem := if inc then Function.update s.mem ⟨s.wptr.toNat % 4, Nat.mod_lt _ (by omega)⟩ wdata",
            "      else s.mem }",
            "",
            "/-- Netlist-derived reader clock edge. -/",
            "def step_r (s : GState) (rready : Bool) : GState :=",
            "  let inc := rready && !emptyR s",
            "  let rptr := if inc then s.rptr + 1 else s.rptr",
            "  let rgray := if inc then dec2gray rptr else s.rgray",
            "  { s with",
            "    rptr := rptr,",
            "    rgray := rgray,",
            "    wsync1 := s.wsync2,",
            "    wsync2 := s.wgray }",
            "",
            "/-- Writer-domain outputs: (`wready_o`, `wdepth_o`). -/",
            "def out_w (s : GState) : Bool × BitVec 3 :=",
            "  let d := gray2dec s.rsync1",
            "  let dep := if fullW s then 4",
            "    else if s.wptr.getLsbD 2 = d.getLsbD 2 then (s.wptr &&& 3) - (d &&& 3)",
            "    else 4 - (d &&& 3) + (s.wptr &&& 3)",
            "  (!fullW s, dep)",
            "",
            "/-- Reader-domain outputs: (`rvalid_o`, `rdata_o`, `rdepth_o`). -/",
            "def out_r (s : GState) : Bool × BitVec 8 × BitVec 3 :=",
            "  let d := gray2dec s.wsync1",
            "  let dep := if fullR s then 4",
            "    else if d.getLsbD 2 = s.rptr.getLsbD 2 then (d &&& 3) - (s.rptr &&& 3)",
            "    else 4 - (s.rptr &&& 3) + (d &&& 3)",
            "  (!emptyR s, s.mem ⟨s.rptr.toNat % 4, Nat.mod_lt _ (by omega)⟩, dep)",
            "",
            "/-- The post-reset state: all nine `$adff` ARST_VALUE = 000. -/",
            "def init : GState :=",
            "  { wptr := 0, wgray := 0, rptr := 0, rgray := 0,",
            "    rsync1 := 0, rsync2 := 0, wsync1 := 0, wsync2 := 0,",
            "    rptrSync := 0, mem := fun _ => 0 }",
            "",
            "end SilicaMine.Spec.Gen.PrimFifoAsyncD4W8",
            "",
        ]) + ""



# ---------------------------------------------------------------------------
# Larger-parameter modes (issue #52, task `model-reduce-bench`)
#
# Additive only: the N=4/EnDataPort=0 path above and every pre-existing emitter
# path are byte-frozen.  Two new images use the SAME shimA/Yosys 0.71 pin as
# issue #50 (only chparam changes): N=4/EnDataPort=1/DW=8 (22 cells) and
# N=8/EnDataPort=0/DW=32 (26 cells).  The 34-cell both-on image is out of scope.
# Every cell is evaluated bit-accurately under ALL control assignments (mask x
# request x ready), and for the EDP=1 image under multiple data patterns; any
# SHA/census/port/name/closed-form mismatch refuses before writing any file.
# No blackbox, no x/z, no hand-edited Lean and no ASIClib code.
# ---------------------------------------------------------------------------

MRB_DATA = ROOT / "research" / "tasks" / "model-reduce-bench" / "data"
MRB_YOSYS = "0.71+164 (git sha1 9e75a4385)"
MRB_ACCEPTED_CELLS = PPC_ACCEPTED_CELLS
MRB_IMAGES = {
    "n4_edp1_dw8": {
        "flag": "--prim-arbiter-ppc-n4-edp1-dw8",
        "json": MRB_DATA / "prim_arbiter_ppc_n4_edp1_dw8.json",
        "out": ROOT / "SilicaMine" / "Spec" / "Gen" /
               "PrimArbiterPpcN4Edp1Dw8.lean",
        "sha256": "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7",
        "n": 4, "dw": 8, "edp": 1, "idw": 2,
        "census": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                   "$mux": 11, "$or": 3, "$reduce_or": 2, "$xor": 1},
        "namespace": "SilicaMine.Spec.Gen.PrimArbiterPpcN4Edp1Dw8",
        "pipeline": (
            "read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv "
            "shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; "
            "chparam -set N 4 -set EnDataPort 1 -set DW 8 prim_arbiter_ppc; "
            "hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; "
            "delete t:$scopeinfo; opt_clean; write_json <out>"
        ),
    },
    "n8_edp0_dw32": {
        "flag": "--prim-arbiter-ppc-n8-edp0",
        "json": MRB_DATA / "prim_arbiter_ppc_n8_edp0_dw32.json",
        "out": ROOT / "SilicaMine" / "Spec" / "Gen" /
               "PrimArbiterPpcN8Edp0.lean",
        "sha256": "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa",
        "n": 8, "dw": 32, "edp": 0, "idw": 3,
        "census": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                   "$mux": 11, "$or": 7, "$reduce_or": 2, "$xor": 1},
        "namespace": "SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0",
        "pipeline": (
            "read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv "
            "shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; "
            "chparam -set N 8 -set EnDataPort 0 prim_arbiter_ppc; "
            "hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; "
            "delete t:$scopeinfo; opt_clean; write_json <out>"
        ),
    },
}


class PpcLargeImage:
    """Bit-accurate reader/emitter for the two pinned larger prim_arbiter_ppc
    images.  The closed forms are accepted only after all cells have been
    evaluated on the whole control space (and, at EDP=1, on several data
    patterns that distinguish every lane of the mux chain)."""

    def __init__(self, key: str) -> None:
        if key not in MRB_IMAGES:
            fail(f"unknown model-reduce-bench image {key!r}")
        self.key = key
        cfg = MRB_IMAGES[key]
        self.cfg = cfg
        self.n: int = cfg["n"]
        self.dw: int = cfg["dw"]
        self.edp: int = cfg["edp"]
        self.path = Path(cfg["json"])
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{path}: cannot read the pinned JSON: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        if self.sha256 != cfg["sha256"]:
            fail(f"{rel(self.path)}: sha256 {self.sha256} != {cfg['sha256']}")
        try:
            payload = json.loads(raw.decode("utf-8"))
            modules = payload["modules"]
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
            fail(f"{rel(self.path)}: not a Yosys JSON with modules: {exc}")
        if "prim_arbiter_ppc" not in modules:
            fail(f"{rel(self.path)}: module prim_arbiter_ppc not found")
        self.module = modules["prim_arbiter_ppc"]
        defaults = self.module.get("parameter_default_values", {})
        if set(defaults) != {"N", "DW", "EnDataPort"}:
            fail(f"parameter set {sorted(defaults)} is not N/DW/EnDataPort")
        expect = {"N": self.n, "DW": self.dw, "EnDataPort": self.edp}
        for k, want in expect.items():
            got = parse_bin(defaults[k], f"parameter {k!r}")
            if got != want:
                fail(f"parameter {k} = {got}, expected {want}")
        self.cells = self.module.get("cells", {})
        self.ports = self.module.get("ports", {})
        self.netnames = self.module.get("netnames", {})
        self._check_structure()
        self._scan_producers()
        self.ast_memo: dict[str, list[tuple]] = {}
        self.concrete_memo: dict[str, list[int]] = {}
        self.checks = 0
        self.assignments = 0
        self.data_patterns = 0
        self._verify()

    # -- pin checks ---------------------------------------------------------

    def _check_structure(self) -> None:
        census: dict[str, int] = {}
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype not in MRB_ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at {name!r}")
            census[ctype] = census.get(ctype, 0) + 1
        if census != self.cfg["census"]:
            fail(f"cell census {json.dumps(dict(sorted(census.items())))} != "
                 f"{json.dumps(dict(sorted(self.cfg['census'].items())))}")
        expected_ports = {
            "clk_i": ("input", 1), "rst_ni": ("input", 1),
            "req_chk_i": ("input", 1), "req_i": ("input", self.n),
            "data_i": ("input", self.dw), "ready_i": ("input", 1),
            "gnt_o": ("output", self.n), "idx_o": ("output", self.cfg["idw"]),
            "valid_o": ("output", 1), "data_o": ("output", self.dw),
        }
        if set(self.ports) != set(expected_ports):
            fail(f"ports {sorted(self.ports)} != {sorted(expected_ports)}")
        for port, (direction, width) in expected_ports.items():
            entry = self.ports[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r} != {direction!r}")
            if len(entry.get("bits", [])) != width:
                fail(f"port {port!r}: width {len(entry.get('bits', []))} != {width}")
        pinned_nets = (
            "gen_normal_case.mask", "gen_normal_case.mask_next",
            "gen_normal_case.masked_req", "gen_normal_case.arb_req",
            "gen_normal_case.ppc_out", "gen_normal_case.winner",
            "gnt_o", "idx_o", "valid_o", "data_o",
        )
        for net in pinned_nets:
            if net not in self.netnames:
                fail(f"missing pinned net name {net!r}")
        regs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        if len(regs) != 1:
            fail(f"expected exactly one $adff, found {len(regs)}")
        reg = self.cells[regs[0]]
        p = reg.get("parameters", {})
        checks = (("WIDTH", self.n), ("ARST_POLARITY", 0), ("ARST_VALUE", 0),
                  ("CLK_POLARITY", 1))
        for key, want in checks:
            got = parse_bin(p[key], f"mask {key}")
            if got != want:
                fail(f"mask {key} = {got}, expected {want}")
        if reg["connections"]["Q"] != self.netnames["gen_normal_case.mask"]["bits"]:
            fail("the $adff Q is not the pinned `gen_normal_case.mask` net")
        if reg["connections"]["ARST"] != self.ports["rst_ni"]["bits"]:
            fail("the $adff ARST is not rst_ni")
        if reg["connections"]["CLK"] != self.ports["clk_i"]["bits"]:
            fail("the $adff CLK is not clk_i")
        if self.edp == 0 and self.netnames["data_o"]["bits"] != ["1"] * self.dw:
            fail("data_o is not the all-ones constant at EnDataPort = 0")
        if self.edp == 1 and self.netnames["data_o"]["bits"] == ["1"] * self.dw:
            fail("data_o is still the all-ones constant at EnDataPort = 1")
        self.reg_name = regs[0]

    def _scan_producers(self) -> None:
        producers: dict[object, tuple] = {}

        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: constant {bit!r} where a net bit was expected")
            if bit in producers:
                fail(f"net bit {bit} is multi-driven: {producers[bit]} and {producer}")
            producers[bit] = producer

        for port, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                add(bit, ("input", port, idx), f"port {port!r}")
        for name, cell in self.cells.items():
            if cell["type"] == "$adff":
                for idx, bit in enumerate(cell["connections"]["Q"]):
                    add(bit, ("reg", idx), f"$adff {name!r} Q")
            else:
                for idx, bit in enumerate(cell["connections"]["Y"]):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")
        self.producers = producers

    # -- symbolic / concrete cell evaluation --------------------------------

    def bit_ast(self, bit, stack: frozenset) -> tuple:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return ("const", int(bit))
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        if prod[0] == "reg":
            return ("mask", prod[1])
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return ("req", idx)
            if port == "ready_i":
                return ("ready",)
            if port == "data_i" and self.edp == 1:
                return ("data", idx)
            fail(f"the control cone reads {port!r}; only req_i/ready_i"
                 f"{'/data_i at EDP=1' if self.edp else ''} are allowed")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.ast_memo:
            self.ast_memo[name] = self.cell_ast(name, frozenset(stack | {name}))
        return self.ast_memo[name][prod[2]]

    def cell_ast(self, name: str, stack: frozenset) -> list[tuple]:
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        a = [self.bit_ast(b, stack) for b in conns.get("A", [])]
        b = [self.bit_ast(b, stack) for b in conns.get("B", [])]
        s = [self.bit_ast(x, stack) for x in conns.get("S", [])]
        if ctype in ("$and", "$or", "$xor"):
            if len(a) != len(b):
                fail(f"{name}: operand width mismatch")
            out = [(ctype[1:], x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            if len(s) != 1 or len(a) != len(b):
                fail(f"{name}: $mux select/word width mismatch")
            out = [("mux", s[0], x, y) for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [("orall", a)]
        elif ctype == "$logic_not":
            out = [("not", ("orall", a))]
        elif ctype == "$logic_and":
            if len(a) != 1 or len(b) != 1:
                fail(f"{name}: logic_and is only accepted on control bits")
            out = [("and", a[0], b[0])]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        y = conns.get("Y", [])
        if len(y) != len(out):
            fail(f"{name}: Y width {len(y)} != evaluated width {len(out)}")
        return out

    @staticmethod
    def eval_ast(expr: tuple, env: dict) -> bool:
        kind = expr[0]
        if kind == "const":
            return bool(expr[1])
        if kind == "req":
            return bool(env["req"][expr[1]])
        if kind == "mask":
            return bool(env["mask"][expr[1]])
        if kind == "ready":
            return bool(env["ready"])
        if kind == "data":
            return bool(env["data"][expr[1]])
        if kind == "and":
            return PpcLargeImage.eval_ast(expr[1], env) and PpcLargeImage.eval_ast(expr[2], env)
        if kind == "or":
            return PpcLargeImage.eval_ast(expr[1], env) or PpcLargeImage.eval_ast(expr[2], env)
        if kind == "xor":
            return PpcLargeImage.eval_ast(expr[1], env) != PpcLargeImage.eval_ast(expr[2], env)
        if kind == "not":
            return not PpcLargeImage.eval_ast(expr[1], env)
        if kind == "orall":
            return any(PpcLargeImage.eval_ast(x, env) for x in expr[1])
        if kind == "mux":
            # Y = S ? B : A (Yosys `$mux`: A is the false arm).
            return (PpcLargeImage.eval_ast(expr[3], env)
                    if PpcLargeImage.eval_ast(expr[1], env)
                    else PpcLargeImage.eval_ast(expr[2], env))
        fail(f"internal: unknown AST node {kind!r}")

    def concrete_bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return int(bit)
        prod = self.producers[bit]
        if prod[0] == "reg":
            return env["mask"][prod[1]]
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return env["req"][idx]
            if port == "ready_i":
                return int(env["ready"])
            if port == "data_i" and self.edp == 1:
                return env["data"][idx]
            fail(f"the control cone reads {port!r}")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.concrete_memo:
            self.concrete_memo[name] = self.concrete_cell(
                name, env, frozenset(stack | {name}))
        return self.concrete_memo[name][prod[2]]

    def concrete_cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.cells[name]
        ctype = cell["type"]
        p = cell.get("parameters", {})
        c = cell["connections"]

        def bits(port: str) -> list[int]:
            return [self.concrete_bit(x, env, stack) for x in c.get(port, [])]

        a, b, s = bits("A"), bits("B"), bits("S")
        if ctype in ("$and", "$or", "$xor"):
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y}[ctype]
            out = [op(x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            out = [y if s[0] else x for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [int(any(a))]
        elif ctype == "$logic_not":
            out = [int(not any(a))]
        elif ctype == "$logic_and":
            out = [a[0] & b[0]]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        for port, key in (("A", "A_WIDTH"), ("B", "B_WIDTH"), ("Y", "Y_WIDTH")):
            if key in p and len(c.get(port, [])) != parse_bin(p[key], f"{name}.{key}"):
                fail(f"{name}: {port} width differs from its parameter")
        return out

    # -- exhaustive agreement check ----------------------------------------

    def _patterns(self) -> list[list[int]]:
        # The pinned #50 shim declares `data_i` as a single [DW-1:0] word, so
        # `data_i[i]` is ONE bit (zero-extended into data_o).  Each lane word is
        # therefore restricted to a zero-extended bit; these patterns separate
        # every select of the mux chain and the no-request case.
        if self.edp == 0:
            return [[1] * self.dw]
        patterns = [[0] * self.n]
        for lane in range(self.n):
            patterns.append([1 if i == lane else 0 for i in range(self.n)])
        patterns.append([1] * self.n)
        return patterns

    def _verify(self) -> None:
        n = self.n
        allmask = (1 << n) - 1
        d_bits = self.cells[self.reg_name]["connections"]["D"]
        ports_out = ("gnt_o", "idx_o", "valid_o", "data_o")
        patterns = self._patterns()
        self.data_patterns = len(patterns)
        for mask in range(1 << n):
            for req in range(1 << n):
                for ready in (False, True):
                    for data in patterns:
                        env = {
                            "mask": [(mask >> i) & 1 for i in range(n)],
                            "req": [(req >> i) & 1 for i in range(n)],
                            "ready": ready,
                            # `data_i` is ONE [DW-1:0] word; lane i is bit i.
                            "data": [(data[i] & 1) if i < len(data) else 0
                                     for i in range(self.dw)],
                        }
                        self.concrete_memo = {}
                        self.ast_memo = {}
                        masked = mask & req
                        arb = masked if masked else req
                        p = 0
                        for i in range(n):
                            if arb & ((1 << (i + 1)) - 1):
                                p |= 1 << i
                        # The emitted bitwise prefix OR must equal the cell cone.
                        bit_ppc = 0
                        for k in range(n):
                            bit_ppc |= (arb << k) & allmask
                        if bit_ppc != p:
                            fail(f"emitted bitwise ppc {bit_ppc} != cell ppc {p} "
                                 f"at mask={mask} req={req}")
                        winner = p ^ ((p << 1) & allmask)
                        valid = req != 0
                        if valid and ready:
                            next_mask = (p << 1) & allmask
                        elif valid and not ready:
                            next_mask = p
                        else:
                            next_mask = mask
                        gnt = winner if ready else 0
                        idx = next(i for i in range(n - 1, -1, -1)
                                   if winner & (1 << i)) if winner else 0
                        data_o = ((1 << self.dw) - 1) if self.edp == 0 else (
                            0 if req == 0 else data[idx])
                        for bit in d_bits:
                            want = self.concrete_bit(bit, env, frozenset())
                            got = int(self.eval_ast(self.bit_ast(bit, frozenset()), env))
                            if want != got:
                                fail(f"AST/cell mismatch on mask D at mask={mask} "
                                     f"req={req} ready={ready}")
                            self.checks += 1
                        for port in ports_out:
                            for i, bit in enumerate(self.ports[port]["bits"]):
                                want = self.concrete_bit(bit, env, frozenset())
                                got = int(self.eval_ast(self.bit_ast(bit, frozenset()), env))
                                if want != got:
                                    fail(f"AST/cell mismatch on {port}[{i}] at "
                                         f"mask={mask} req={req} ready={ready}")
                                self.checks += 1
                        named = {
                            "gen_normal_case.masked_req": (masked, n),
                            "gen_normal_case.arb_req": (arb, n),
                            "gen_normal_case.ppc_out": (p, n),
                            "gen_normal_case.winner": (winner, n),
                            "gen_normal_case.mask_next": ((p << 1) & allmask, n),
                            "gen_normal_case.mask": (mask, n),
                            "gnt_o": (gnt, n),
                            "idx_o": (idx, self.cfg["idw"]),
                            "valid_o": (int(valid), 1),
                            "data_o": (data_o, self.dw),
                        }
                        for net, (want, width) in named.items():
                            bits = self.netnames[net]["bits"]
                            if len(bits) != width:
                                fail(f"net {net!r} has width {len(bits)}, "
                                     f"expected {width}")
                            for i, bit in enumerate(bits):
                                got = self.concrete_bit(bit, env, frozenset())
                                if got != ((want >> i) & 1):
                                    fail(f"net {net!r}[{i}] differs from the emitted "
                                         f"closed form at mask={mask} req={req} "
                                         f"ready={ready}")
                                self.checks += 1
                        for i in range(n):
                            got = self.concrete_bit(d_bits[i], env, frozenset())
                            if got != ((next_mask >> i) & 1):
                                fail(f"mask D[{i}] differs from maskNext at "
                                     f"mask={mask} req={req} ready={ready}")
                            self.checks += 1
                        self.assignments += 1

    # -- emission -----------------------------------------------------------

    def text(self) -> str:
        cfg = self.cfg
        n, dw, idw = self.n, self.dw, self.cfg["idw"]
        census = ", ".join(f"{t} {cfg['census'][t]}" for t in sorted(cfg["census"]))
        # Bitwise prefix OR: bit i is set iff any arbReq[j] with j<=i is set.
        # This is cell-equivalent to ofBoolListLE and is reflectable by
        # bv_decide (a kernel-checked terminal), unlike ofBoolListLE.
        ppc_expr = " ||| ".join([f"a <<< {k}" for k in range(n)])
        idx_ifs = " else ".join(
            f"if w.getLsbD {i} then {i}" for i in range(n - 1, 0, -1)) + " else 0"
        trues = ", ".join(["true"] * dw)
        mask_bits = "false, " + ", ".join(f"p.getLsbD {i}" for i in range(n - 1))
        if self.edp == 1:
            # The shim's `data_i` is a single [DW-1:0] word and `data_i[idx]`
            # is one bit, so the faithful closed form zero-extends that bit;
            # `data i` supplies bit i of the shim word in its LSB.
            data_law = "    data := if req = 0 then 0 else data ⟨(index s req).toNat, by omega⟩ &&& 1 }"
            out_sig = "def out (s : GState) (req : BitVec 4) (data : Fin 4 → BitVec 8) (ready : Bool) : PpcOut :="
            data_doc = "  /-- `data_o`, zero-extended `data_i[idx]` (one shim bit) under a non-zero request. -/"
            ops = [
                f"-- Generated by scripts/yosys_to_lean.py {cfg['flag']}.",
                "-- DO NOT EDIT: re-run the emitter instead.",
                "--",
                f"-- source: {rel(self.path)}",
                f"-- json sha256: {self.sha256}",
                f"-- yosys: {MRB_YOSYS}",
                f"-- pipeline: {cfg['pipeline']}",
                f"-- module: prim_arbiter_ppc  parameters: N = {n}, DW = {dw}, EnDataPort = {self.edp}",
                f"-- cells: {len(self.cells)} ({census})",
                f"-- accepted cells: {' '.join(MRB_ACCEPTED_CELLS)}",
                f"-- all {len(self.cells)} cells were evaluated under all {1 << n} masks x "
                f"{1 << n} requests x 2 ready values x {self.data_patterns} data patterns",
                f"-- ({self.checks} bit checks); the emitted closed forms agree with the",
                "-- cell cone and every pinned net name. No bv_decide, no native_decide,",
                "-- no custom axiom: the link file closes the regression laws.",
            ]
        else:
            data_law = f"    data := BitVec.ofBoolListLE [{trues}] }}"
            out_sig = f"def out (s : GState) (req : BitVec {n}) (ready : Bool) : PpcOut :="
            data_doc = "  /-- `data_o`, the constant all-ones word at `EnDataPort = 0`. -/"
            ops = [
                f"-- Generated by scripts/yosys_to_lean.py {cfg['flag']}.",
                "-- DO NOT EDIT: re-run the emitter instead.",
                "--",
                f"-- source: {rel(self.path)}",
                f"-- json sha256: {self.sha256}",
                f"-- yosys: {MRB_YOSYS}",
                f"-- pipeline: {cfg['pipeline']}",
                f"-- module: prim_arbiter_ppc  parameters: N = {n}, DW = {dw}, EnDataPort = {self.edp}",
                f"-- cells: {len(self.cells)} ({census})",
                f"-- accepted cells: {' '.join(MRB_ACCEPTED_CELLS)}",
                f"-- all {len(self.cells)} cells were evaluated under all {1 << n} masks x "
                f"{1 << n} requests x 2 ready values ({self.checks} bit checks);",
                "-- the emitted closed forms agree with the cell cone and every pinned",
                "-- net name. No bv_decide, no native_decide, no custom axiom.",
            ]
        lines = ops + [
            "",
            "import Mathlib",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace {cfg['namespace']}",
            "",
            "/-- Combinational observables of the adapted OpenTitan block. -/",
            "structure PpcOut where",
            f"  /-- `gnt_o`, LE: `gnt.getLsbD i` grants requester `i`. -/",
            f"  gnt : BitVec {n}",
            "  /-- `idx_o`, the leading-one index. -/",
            f"  idx : BitVec {idw}",
            "  /-- `valid_o`, `req_i != 0`. -/",
            "  valid : Bool",
            data_doc,
            f"  data : BitVec {dw}",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            f"/-- The sole `$adff`: the {n}-bit rotating mask. -/",
            "structure GState where",
            f"  mask : BitVec {n}",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- `masked_req = mask & req`; a zero mask lets the raw request through. -/",
            f"def arbReq (s : GState) (req : BitVec {n}) : BitVec {n} :=",
            "  let masked := s.mask &&& req",
            "  if masked = 0 then req else masked",
            "",
            f"/-- Prefix OR of `arbReq`: `ppc[i] = OR_{{j<=i}} arbReq[j]`. -/",
            f"def ppcOut (s : GState) (req : BitVec {n}) : BitVec {n} :=",
            "  let a := arbReq s req",
            f"  {ppc_expr}",
        ] + [
            "",
            "/-- `winner = ppc_out ^ {ppc_out[2:0], 0}`, one-hot-or-zero. -/",
            f"def winner (s : GState) (req : BitVec {n}) : BitVec {n} :=",
            f"  (ppcOut s req) ^^^ ((ppcOut s req) <<< 1)",
            "",
            f"/-- The leading-one index, priority {n-1} > ... > 0. -/",
            f"def index (s : GState) (req : BitVec {n}) : BitVec {idw} :=",
            "  let w := winner s req",
            f"  {idx_ifs}",
            "",
            "/-- Mask update before the asynchronous reset: on acceptance the",
            "-- prefix-OR word shifts left; under backpressure it is held whole. -/",
            f"def maskNext (s : GState) (req : BitVec {n}) (ready : Bool) : BitVec {n} :=",
            "  let p := ppcOut s req",
            "  let v := req != 0",
            "  if v && ready then p <<< 1",
            "  else if v && !ready then p else s.mask",
            "",
            "/-- Netlist-derived clock-edge transition (active-low async reset). -/",
            f"def step (s : GState) (rst_n : Bool) (req : BitVec {n}) (ready : Bool) : GState :=",
            "  { mask := if rst_n then maskNext s req ready else 0 }",
            "",
            "/-- Netlist-derived combinational output. -/",
            out_sig,
            "  { gnt := if ready then winner s req else 0",
            "    idx := index s req",
            "    valid := req != 0",
            data_law,
            "",
            "/-- The post-reset state: `ARST_VALUE = 0`. -/",
            "def init : GState := { mask := 0 }",
            "",
            f"end {cfg['namespace']}",
            "",
        ]
        return "\n".join(lines) + ""


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument(
        "--prim-arbiter-ppc-n4-edp1-dw8", action="store_true",
        help="emit the adapted prim_arbiter_ppc at N=4, EnDataPort=1, DW=8 "
             "(model-reduce-bench; 22-cell Yosys 0.71 image)",
    )
    ap.add_argument(
        "--prim-arbiter-ppc-n8-edp0", action="store_true",
        help="emit the adapted prim_arbiter_ppc at N=8, EnDataPort=0, DW=32 "
             "(model-reduce-bench; 26-cell Yosys 0.71 image)",
    )
    ap.add_argument("--json", type=Path, default=DEFAULT_JSON, help="Yosys JSON input")
    ap.add_argument(
        "--out",
        type=Path,
        default=None,
        help=f"Lean output file (default: {rel(DEFAULT_OUT)} monomorphic, "
        f"{rel(SYM_OUT)} with --width-symbol)",
    )
    ap.add_argument("--module", default=None,
                    help=f"top module name (default {DEFAULT_MODULE}); in the "
                    f"width-symbolic mode a block alias such as `fifo` is accepted")
    ap.add_argument(
        "--param",
        action="append",
        default=[],
        metavar="NAME=VALUE",
        help="required parameter (default DATA_W=1)",
    )
    ap.add_argument(
        "--check",
        action="store_true",
        help="re-emit and diff against --out; write nothing",
    )
    ap.add_argument(
        "--family",
        type=Path,
        default=None,
        metavar="MANIFEST",
        help="family manifest for the width-symbolic mode",
    )
    ap.add_argument(
        "--width-symbol",
        action="store_true",
        help="emit one template at {W : Nat} from --family (width law, L1-L7)",
    )
    ap.add_argument(
        "--check-family",
        type=Path,
        default=None,
        metavar="MANIFEST",
        help="fit the law over the family, re-emit from every member, require "
        "identical text and refuse the DATA_W = 0 witness",
    )
    ap.add_argument(
        "--depth",
        type=int,
        default=None,
        metavar="D",
        help="emit one monomorphic sync_fifo model at DEPTH = D in {2,3,4} "
        "(DATA_W = 1, task fifo-depth-harness); refused for other depths",
    )
    ap.add_argument(
        "--arbiter",
        action="store_true",
        help="emit the frozen rr_arbiter model at N_REQ = 4 (task yosys-arbiter)",
    )
    ap.add_argument(
        "--prim-fifo-d2",
        action="store_true",
        help="emit the adapted OpenTitan prim_fifo_sync model at Depth = 2, "
        "Width = 8 (task opentitan-fifo; Yosys 0.71 image)",
    )
    ap.add_argument(
        "--prim-arbiter-ppc-n4",
        action="store_true",
        help="emit the adapted OpenTitan prim_arbiter_ppc model at N = 4, "
        "EnDataPort = 0 (task prim-arbiter-curiosity; 18-cell Yosys 0.71 image)",
    )
    ap.add_argument(
        "--prim-fifo-async-d4-w8",
        action="store_true",
        help="emit the adapted OpenTitan prim_fifo_async model at Depth = 4, "
        "Width = 8 (task cdc-fifo-async; 59-cell Yosys 0.71 image)",
    )
    args = ap.parse_args(argv)

    # -- async-FIFO mode (task `cdc-fifo-async`, #58) -----------------------
    if args.prim_fifo_async_d4_w8:
        json_path = args.json if args.json != DEFAULT_JSON else ASYNC_JSON
        out = args.out or ASYNC_OUT
        try:
            image = AsyncD4W8Image(json_path)
            text = image.text()
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        summary = (f"prim_fifo_async Depth = 4, Width = 8: "
                   f"{len(image.cells)} cells, json sha256 {image.sha256}, "
                   f"{image.checks} bit checks over all pointer pairs and "
                   f"a covering set of sync codes")
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(summary)
                print("check OK: byte-identical to a fresh prim_fifo_async emission")
                return 0
            sys.stderr.writelines(difflib.unified_diff(
                existing.splitlines(keepends=True), text.splitlines(keepends=True),
                fromfile=str(out), tofile="fresh prim_fifo_async emission"))
            print("check failed: differs from a fresh prim_fifo_async emission",
                  file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(summary)
        print(f"wrote {out} ({len(text.splitlines())} lines)")
        return 0

    # -- larger-parameter images (task `model-reduce-bench`, #52) ----------
    if args.prim_arbiter_ppc_n4_edp1_dw8 or args.prim_arbiter_ppc_n8_edp0:
        if args.prim_arbiter_ppc_n4_edp1_dw8 and args.prim_arbiter_ppc_n8_edp0:
            print("refused: choose exactly one larger-parameter mode", file=sys.stderr)
            return 2
        key = ("n4_edp1_dw8" if args.prim_arbiter_ppc_n4_edp1_dw8
               else "n8_edp0_dw32")
        cfg = MRB_IMAGES[key]
        json_path = args.json if args.json != DEFAULT_JSON else cfg["json"]
        out = args.out or cfg["out"]
        try:
            image = PpcLargeImage(key)
            text = image.text()
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        summary = (f"prim_arbiter_ppc N = {cfg['n']}, EnDataPort = {cfg['edp']}, "
                   f"DW = {cfg['dw']}: {len(image.cells)} cells, json sha256 "
                   f"{image.sha256}, {image.checks} bit checks over "
                   f"{image.assignments} control/data assignments")
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(summary)
                print(f"check OK: {out} is byte-identical to a fresh "
                      f"prim_arbiter_ppc emission")
                return 0
            sys.stderr.writelines(difflib.unified_diff(
                existing.splitlines(keepends=True), text.splitlines(keepends=True),
                fromfile=str(out), tofile="fresh prim_arbiter_ppc emission"))
            print(f"check failed: {out} differs from a fresh prim_arbiter_ppc "
                  f"emission", file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(summary)
        print(f"wrote {out} ({len(text.splitlines())} lines)")
        return 0

    # -- stateful external-RTL mode (task `prim-arbiter-curiosity`, #50) ----
    if args.prim_arbiter_ppc_n4:
        json_path = args.json if args.json != DEFAULT_JSON else PPC_JSON
        out = args.out or PPC_OUT
        try:
            image = PpcN4Image(json_path)
            text = image.text()
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        summary = (f"prim_arbiter_ppc N = {4}, EnDataPort = 0: "
                   f"{len(image.cells)} cells, json sha256 {image.sha256}, "
                   f"{image.checks} bit checks over 512 mask/request/ready points")
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(summary)
                print(f"check OK: {out} is byte-identical to a fresh "
                      f"prim_arbiter_ppc emission")
                return 0
            diff = difflib.unified_diff(
                existing.splitlines(keepends=True),
                text.splitlines(keepends=True),
                fromfile=str(out),
                tofile="fresh prim_arbiter_ppc emission",
            )
            sys.stderr.writelines(diff)
            print(f"check failed: {out} differs from a fresh prim_arbiter_ppc "
                  f"emission", file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(summary)
        print(f"wrote {out} ({len(text.splitlines())} lines)")
        return 0

    # -- external-RTL mode (task `opentitan-fifo`, issue #46) ---------------
    if args.prim_fifo_d2:
        json_path = args.json if args.json != DEFAULT_JSON else PRIM_JSON
        out = args.out or PRIM_OUT
        try:
            image = PrimFifoD2Image(json_path)
            text = image.text()
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        report = image.report()
        summary = (f"prim_fifo_sync Depth = {report['depth']}, Width = "
                   f"{report['width']}: {report['cells']} cells, json sha256 "
                   f"{report['sha256']}, {report['checks']} control assignments "
                   f"checked")
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(summary)
                print(f"check OK: {out} is byte-identical to a fresh emission")
                return 0
            diff = difflib.unified_diff(
                existing.splitlines(keepends=True),
                text.splitlines(keepends=True),
                fromfile=str(out),
                tofile="fresh prim_fifo_sync emission",
            )
            sys.stderr.writelines(diff)
            print(f"check failed: {out} differs from a fresh prim_fifo_sync "
                  f"emission", file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(summary)
        print(f"wrote {out} ({len(text.splitlines())} lines)")
        return 0

    # -- bit-level control-block mode (task `yosys-arbiter`) ----------------
    arbiter_mode = args.arbiter or (
        args.module == ARB_MODULE
        and args.depth is None
        and args.check_family is None
        and not args.width_symbol
    )
    if arbiter_mode:
        json_path = args.json if args.json != DEFAULT_JSON else ARB_JSON
        module_name = args.module or ARB_MODULE
        out = args.out or ARB_OUT
        try:
            image = ArbiterImage(json_path, module_name)
            text = image.text()
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        summary = (f"arbiter {module_name}: {len(image.cells)} cells, "
                   f"N_REQ = 4, json sha256 {image.sha256}")
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(summary)
                print(f"check OK: {out} is byte-identical to a fresh emission")
                return 0
            diff = difflib.unified_diff(
                existing.splitlines(keepends=True),
                text.splitlines(keepends=True),
                fromfile=str(out),
                tofile="fresh arbiter emission",
            )
            sys.stderr.writelines(diff)
            print(f"check failed: {out} differs from a fresh arbiter emission",
                  file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(summary)
        print(f"wrote {out} ({len(text.splitlines())} lines)")
        return 0

    # -- sampled-DEPTH monomorphic mode (task `fifo-depth-harness`) ---------
    if args.depth is not None:
        if args.json == DEFAULT_JSON:
            print("error: --depth requires --json PATH (the checked-in depth image)",
                  file=sys.stderr)
            return 2
        try:
            image = DepthImage(args.json, args.depth, args.module or "sync_fifo")
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        text = image.text()
        out = args.out or depth_out_path(args.depth)
        report = image.report()
        summary = (f"depth {report['depth']}: {report['cells']} cells, "
                   f"PTR_W {report['ptr_w']}, COUNT_W {report['count_w']}, "
                   f"array words {report['array_words']}, read S_WIDTH "
                   f"{report['read_s_width']}, pointer_space_is_covered "
                   f"{report['pointer_space_is_covered']}")
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(f"{summary}")
                print(f"check OK: {out} is byte-identical to a fresh --depth "
                      f"{args.depth} emission (image sha256 {image.sha256})")
                return 0
            diff = difflib.unified_diff(
                existing.splitlines(keepends=True),
                text.splitlines(keepends=True),
                fromfile=str(out),
                tofile=f"fresh --depth {args.depth} emission",
            )
            sys.stderr.writelines(diff)
            print(f"check failed: {out} differs from a fresh --depth "
                  f"{args.depth} emission", file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(f"{summary}")
        print(f"wrote {out} ({len(text.splitlines())} lines, image sha256 "
              f"{image.sha256})")
        return 0

    # -- width-symbolic family checks (task `yosys-param`) ------------------
    if args.check_family is not None:
        try:
            report = Family(args.check_family).family_report()
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        for line in report["lines"]:
            print(line)
        if not report["ok"]:
            print("check-family FAILED", file=sys.stderr)
            return 1
        print("check-family OK")
        return 0

    if args.width_symbol:
        if args.family is None:
            print("error: --width-symbol requires --family MANIFEST", file=sys.stderr)
            return 2
        try:
            family = Family(args.family)
            resolve_block(args.module, family.module_name)
            out = args.out or (FIFO_SYM_OUT if family.block["key"] == "fifo" else SYM_OUT)
            report = family.family_report()
            if not report["ok"]:
                for line in report["lines"]:
                    print(line)
                fail("the family failed the width-law checks")
            text = report["text"]
        except Refusal as exc:
            print(f"refused: {exc}", file=sys.stderr)
            print("no output file written", file=sys.stderr)
            return 2
        if args.check:
            if not out.exists():
                print(f"check failed: {out} does not exist", file=sys.stderr)
                return 1
            existing = out.read_text(encoding="utf-8")
            if existing == text:
                print(f"check OK: {out} is byte-identical to a fresh symbolic "
                      f"emission ({report['template_length']} chars)")
                return 0
            diff = difflib.unified_diff(
                existing.splitlines(keepends=True),
                text.splitlines(keepends=True),
                fromfile=str(out),
                tofile="fresh symbolic emission",
            )
            sys.stderr.writelines(diff)
            print(f"check failed: {out} differs from a fresh symbolic emission",
                  file=sys.stderr)
            return 1
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        print(f"wrote {out} ({len(text.splitlines())} lines, symbolic at "
              f"{{W : Nat}}, census {report['census']})")
        return 0

    out = args.out or DEFAULT_OUT
    params = dict(DEFAULT_PARAM)
    for item in args.param:
        if "=" not in item:
            print(f"error: --param {item!r} is not NAME=VALUE", file=sys.stderr)
            return 2
        name, value = item.split("=", 1)
        try:
            params[name] = int(value, 0)
        except ValueError:
            print(f"error: --param {item!r} is not an integer", file=sys.stderr)
            return 2

    try:
        text, sha = translate(args.json, args.module or DEFAULT_MODULE, params)
    except Refusal as exc:
        print(f"refused: {exc}", file=sys.stderr)
        print("no output file written", file=sys.stderr)
        return 2

    if args.check:
        if not out.exists():
            print(f"check failed: {out} does not exist", file=sys.stderr)
            return 1
        existing = out.read_text(encoding="utf-8")
        if existing == text:
            print(f"check OK: {out} is byte-identical to a fresh emission (sha256 {sha})")
            return 0
        diff = difflib.unified_diff(
            existing.splitlines(keepends=True),
            text.splitlines(keepends=True),
            fromfile=str(out),
            tofile="fresh emission",
        )
        sys.stderr.writelines(diff)
        print(f"check failed: {out} differs from a fresh emission", file=sys.stderr)
        return 1

    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    print(f"wrote {out} ({len(text.splitlines())} lines, json sha256 {sha})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
