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
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_JSON = ROOT / "research" / "tasks" / "yosys-translator" / "data" / "skid_dw1.json"
DEFAULT_OUT = ROOT / "SilicaMine" / "Spec" / "Gen" / "SkidDw1.lean"
DEFAULT_MODULE = "skid_buffer"
DEFAULT_PARAM = {"DATA_W": 1}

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
FAMILY_MANIFEST = ROOT / "research" / "tasks" / "yosys-param" / "data" / "manifest.json"
EXPECTED_CENSUS = {"ctrl_1": 63, "ctrl_2": 17, "ctrl_3": 5, "data_1": 27, "data_3": 1}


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
        self.pipeline = manifest.get("pipeline_template", "")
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
            if set(defaults) != {self.wparam}:
                fail(
                    f"member {width}: parameter set {sorted(defaults)} is not "
                    f"exactly {{{self.wparam!r}}}"
                )
            got = parse_bin(defaults[self.wparam], f"member {width}: {self.wparam}")
            if got != width:
                fail(f"member {width}: {self.wparam} = {got} does not match the file key")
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
        sources += [("Y", n) for n, c in sorted(base["cells"].items()) if c["type"] != "$adff"]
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
        else:  # $not, $logic_not
            table = {"A": self.wlaw[(cell, "A_WIDTH")], "Y": self.wlaw[(cell, "Y_WIDTH")]}
        if port not in table:
            fail(f"L3: cell {cell!r} ({ctype}) has no width rule for port {port!r}")
        return table[port]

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
                elif ctype == "$mux":
                    expect = {"A": p("WIDTH"), "B": p("WIDTH"), "Y": p("WIDTH"), "S": 1}
                elif ctype == "$pmux":
                    expect = {"A": p("WIDTH"), "Y": p("WIDTH"),
                              "B": p("S_WIDTH") * p("WIDTH"), "S": p("S_WIDTH")}
                elif ctype == "$eq":
                    expect = {"A": p("A_WIDTH"), "B": p("B_WIDTH"), "Y": 1}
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

    # -- emission (L4, L6, L7) ----------------------------------------------

    def _render_body(self, width: int) -> str:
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
            f"-- source: rtl/skid_buffer.sv",
            f"-- yosys: {YOSYS_VERSION}",
            f"-- pipeline: {self.pipeline}",
            f"-- module: {self.module_name}  parameter: {self.wparam} = W (symbolic)",
            f"-- cells: {len(module['cells'])} ({inv})",
            f"-- accepted cells: {' '.join(ACCEPTED_CELLS)}",
            f"-- width law: every cell width parameter ({', '.join(WIDTH_KEYS)}) and",
            f"-- every word source (an input port, an $adff Q, a cell Y) is either",
            f"-- c for all family members or k*DATA_W, 1 <= k <= {DATA_K_MAX}; the law",
            "-- is fitted over the family, not typed by hand from one instance.",
            f"-- connection census (identical at every member): {census}",
            "-- the only port wider than one word is $pmux$19.B = S_WIDTH*WIDTH =",
            "-- 3*DATA_W; it is sliced into three W arms at emission time, never",
            "-- materialised as BitVec (3*W). DATA_W = 0 is refused by the law.",
            "-- no bv_decide, no native_decide, no custom axiom: the link file",
            "-- closes the 16 control cases with `simp` at an arbitrary W.",
            "",
            "import SilicaMine.Spec.RtlSkid",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace {SYM_NAMESPACE}",
            "",
            "open SilicaMine.Spec SilicaMine.Protocol",
            "",
            "/-- Netlist-derived clock-edge transition at a symbolic data width.",
            "Every `$adff` contributes one state field; its asynchronous reset is",
            "applied per register from `ARST_POLARITY`/`ARST_VALUE` (`rst_n` is the",
            "frozen async-reset port). -/",
        ]
        lines.append(self._render_body(width))
        lines += ["", f"end {SYM_NAMESPACE}", ""]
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
                observed = len(module["ports"][name]["bits"])
            else:
                observed = len(module["cells"][name]["connections"][kind])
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
        refused, why = self.refusal_witness()
        ok = (same and census_ok and refused and census == EXPECTED_CENSUS)
        lines = [
            f"family widths: {self.widths}",
            f"members: {len(self.widths)} (sha256 verified against the manifest)",
            f"width law: {len(self.wlaw)} cell width parameters and "
            f"{len(self.wordlaw)} word sources fitted (c or k*DATA_W, 1 <= k <= {DATA_K_MAX})",
            f"connection census: {json.dumps(dict(sorted(census.items())))}",
            f"template: {len(base)} chars, identical across the family: {same}",
            f"DATA_W = 0 refusal witness: {'refused' if refused else 'NOT refused'} ({why})",
        ]
        if not census_ok:
            lines.append(f"census differs across the family: {counts}")
        if census != EXPECTED_CENSUS:
            lines.append(f"census {json.dumps(dict(sorted(census.items())))} "
                         f"!= contract {json.dumps(dict(sorted(EXPECTED_CENSUS.items())))}")
        return {"ok": ok, "lines": lines, "text": base, "census": census,
                "template_length": len(base), "identical": same, "refused": refused}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--json", type=Path, default=DEFAULT_JSON, help="Yosys JSON input")
    ap.add_argument(
        "--out",
        type=Path,
        default=None,
        help=f"Lean output file (default: {rel(DEFAULT_OUT)} monomorphic, "
        f"{rel(SYM_OUT)} with --width-symbol)",
    )
    ap.add_argument("--module", default=DEFAULT_MODULE, help="top module name")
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
    args = ap.parse_args(argv)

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
        out = args.out or SYM_OUT
        try:
            report = Family(args.family).family_report()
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
        text, sha = translate(args.json, args.module, params)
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
