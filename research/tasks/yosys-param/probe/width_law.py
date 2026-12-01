#!/usr/bin/env python3
"""G0 probe (NOT the frozen tool): fit the width law over the skid_buffer JSON
family and render the width-symbolic template from each member.

The frozen tool of task `yosys-param` is `scripts/yosys_to_lean.py`; this file
only substantiates the G0 claims that (a) the law is identifiable on the family,
(b) every data-class connection decomposes into whole words, (c) the rendered
template is byte-identical at all six widths, and (d) DATA_W = 0 is refused.

    python3 research/tasks/yosys-param/probe/width_law.py            # run
    python3 research/tasks/yosys-param/probe/width_law.py --print    # + template

Exit 0 iff every check passes.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
TASK = ROOT / "research" / "tasks" / "yosys-param"
MANIFEST = TASK / "data" / "manifest.json"

WIDTH_KEYS = ("WIDTH", "A_WIDTH", "B_WIDTH", "Y_WIDTH", "S_WIDTH")
STATE_MAP = {
    "main_valid_q": ("mainValid", "ctrl"),
    "main_data_q": ("mainData", "data"),
    "skid_valid_q": ("skidValid", "ctrl"),
    "skid_data_q": ("skidData", "data"),
}
INPUT_MAP = {
    "in_valid": ("inValid", "ctrl"),
    "in_data": ("inData", "data"),
    "out_ready": ("outReady", "ctrl"),
}
STATE_ORDER = ["mainValid", "mainData", "skidValid", "skidData"]
OUTPUT_PORTS = ["out_valid", "in_ready", "out_data"]
PAYLOAD_ARITHMETIC = (
    "$eq", "$ne", "$lt", "$le", "$gt", "$ge", "$add", "$sub", "$mul", "$div",
    "$mod", "$and", "$or", "$xor", "$xnor", "$shl", "$shr", "$sshl", "$sshr",
    "$shift", "$shiftx", "$reduce_bool", "$logic_and", "$logic_or",
)


class Refusal(Exception):
    """The netlist family is outside the contracted subset."""


def pbin(v) -> int:
    return int(v, 2) if isinstance(v, str) else v


def fit(values: list[int], widths: list[int]):
    """('ctrl', c) | ('data', k) | 'ambiguous' | None"""
    if len(set(values)) == 1:
        ctrl = ("ctrl", values[0])
    else:
        ctrl = None
    data = None
    for k in range(1, 17):
        if all(v == k * w for v, w in zip(values, widths)):
            data = ("data", k)
            break
    if ctrl and data:
        return "ambiguous"
    return ctrl or data


class Family:
    def __init__(self, manifest: Path):
        m = json.loads(manifest.read_text(encoding="utf-8"))
        self.wparam = m["width_parameter"]
        self.members: dict[int, dict] = {}
        for key, entry in m["members"].items():
            path = ROOT / entry["path"]
            raw = path.read_bytes()
            import hashlib
            got = hashlib.sha256(raw).hexdigest()
            if got != entry["sha256"]:
                raise Refusal(f"{path}: sha256 {got} != {entry['sha256']}")
            self.members[int(key)] = json.loads(raw)["modules"]["skid_buffer"]
        self.widths = sorted(self.members)
        if len(set(self.widths)) < 2:
            raise Refusal("fewer than two distinct widths: the law is not identifiable")
        for w, mod in self.members.items():
            if pbin(mod["parameter_default_values"][self.wparam]) != w:
                raise Refusal(f"member {w}: {self.wparam} does not match the file key")
        self.wlaw = self._width_law()
        self.wordlaw = self._word_law()
        self._check_uniformity()
        self._check_derived_lengths()
        self._check_payload_arithmetic()

    # L1
    def _check_uniformity(self) -> None:
        base = self.members[self.widths[0]]
        names = set(base["cells"])
        pnames = {n: set(base["cells"][n]["connections"]) for n in names}
        knames = {n: set(base["cells"][n].get("parameters", {})) for n in names}
        for w, mod in self.members.items():
            if set(mod["cells"]) != names:
                raise Refusal(f"member {w}: cell-name set differs")
            for n in names:
                if mod["cells"][n]["type"] != base["cells"][n]["type"]:
                    raise Refusal(f"member {w}: cell {n} type differs")
                if set(mod["cells"][n]["connections"]) != pnames[n]:
                    raise Refusal(f"member {w}: cell {n} port set differs")
                if set(mod["cells"][n].get("parameters", {})) != knames[n]:
                    raise Refusal(f"member {w}: cell {n} parameter set differs")

    # L2
    def _width_law(self) -> dict:
        law = {}
        base = self.members[self.widths[0]]
        for cell, c0 in base["cells"].items():
            for key in c0.get("parameters", {}):
                if key not in WIDTH_KEYS:
                    continue
                vals = [pbin(self.members[w]["cells"][cell]["parameters"][key])
                        for w in self.widths]
                got = fit(vals, self.widths)
                if got in (None, "ambiguous"):
                    raise Refusal(f"L2: {cell}.{key} lengths {vals} => {got}")
                law[(cell, key)] = got
        return law

    # L2 on word sources
    def _word_law(self) -> dict:
        law = {}
        base = self.members[self.widths[0]]
        sources = [("port", p) for p, e in base["ports"].items()
                   if e["direction"] == "input"]
        sources += [("Q", n) for n, c in base["cells"].items() if c["type"] == "$adff"]
        sources += [("Y", n) for n, c in base["cells"].items() if c["type"] != "$adff"]
        for kind, name in sources:
            vals = []
            for w in self.widths:
                mod = self.members[w]
                if kind == "port":
                    vals.append(len(mod["ports"][name]["bits"]))
                else:
                    vals.append(len(mod["cells"][name]["connections"][kind]))
            got = fit(vals, self.widths)
            if got in (None, "ambiguous"):
                raise Refusal(f"L2: word {kind}:{name} lengths {vals} => {got}")
            law[(kind, name)] = got
        return law

    def cell_class(self, cell: str):
        for key in ("WIDTH", "Y_WIDTH"):
            if (cell, key) in self.wlaw:
                return self.wlaw[(cell, key)]
        raise Refusal(f"L3: cell {cell!r} has no width parameter")

    # L3
    def _check_derived_lengths(self) -> None:
        for w in self.widths:
            mod = self.members[w]
            for cell, c in mod["cells"].items():
                p = c.get("parameters", {})
                conn = c["connections"]
                t = c["type"]
                expect = {}
                if t == "$adff":
                    expect = {"D": p["WIDTH"], "Q": p["WIDTH"], "ARST": 1, "CLK": 1}
                elif t == "$mux":
                    expect = {"A": p["WIDTH"], "B": p["WIDTH"], "Y": p["WIDTH"],
                              "S": 1}
                elif t == "$pmux":
                    expect = {"A": p["WIDTH"], "Y": p["WIDTH"],
                              "B": pbin(p["S_WIDTH"]) * pbin(p["WIDTH"]),
                              "S": p["S_WIDTH"]}
                elif t == "$eq":
                    expect = {"A": p["A_WIDTH"], "B": p["B_WIDTH"], "Y": 1}
                elif t == "$not":
                    expect = {"A": p["A_WIDTH"], "Y": p["Y_WIDTH"]}
                elif t == "$logic_not":
                    expect = {"A": p["A_WIDTH"], "Y": p["Y_WIDTH"]}
                for port, want in expect.items():
                    if port not in conn:
                        raise Refusal(f"L3: {cell}.{port} missing at W={w}")
                    if len(conn[port]) != pbin(want):
                        raise Refusal(
                            f"L3: {cell}.{port} has {len(conn[port])} bits, "
                            f"law says {pbin(want)} at W={w}")
                for port in conn:
                    if port not in expect:
                        raise Refusal(f"L3: {cell}.{port} has no width rule")

    # L5
    def _check_payload_arithmetic(self) -> None:
        for (cell, key), cls in self.wlaw.items():
            if cls[0] == "data" and self.members[self.widths[0]]["cells"][cell]["type"] in PAYLOAD_ARITHMETIC:
                raise Refusal(f"L5: data-class {key} on {cell} ({self.members[self.widths[0]]['cells'][cell]['type']})")

    # L4 + emission
    def render(self, w: int) -> str:
        mod = self.members[w]
        words: dict[tuple, tuple[str, str]] = {}
        prod: dict[object, tuple] = {}
        for name, e in mod["ports"].items():
            if e["direction"] == "input":
                words[tuple(e["bits"])] = ("port", name)
                for i, b in enumerate(e["bits"]):
                    prod[b] = ("input", name, i)
        for name, c in mod["cells"].items():
            key = "Q" if c["type"] == "$adff" else "Y"
            words[tuple(c["connections"][key])] = (key, name)
            for i, b in enumerate(c["connections"][key]):
                prod[b] = ("Q" if c["type"] == "$adff" else "Y", name, i)

        memo: dict[tuple, str] = {}

        def wclass(kind: str, name: str):
            return self.wordlaw.get((kind, name))

        def bit(b, stack) -> str:
            if isinstance(b, str):
                if b == "0":
                    return "false"
                if b == "1":
                    return "true"
                raise Refusal(f"L4: x/z constant {b!r}")
            if b not in prod:
                raise Refusal(f"L4: undriven bit {b}")
            kind, name, idx = prod[b]
            if kind == "input":
                field, cls = INPUT_MAP[name]
                if cls != "ctrl":
                    raise Refusal(f"L4: control bit from data port {name!r}")
                return f"i.{field}"
            if kind == "Q":
                for net, entry in mod["netnames"].items():
                    if net in STATE_MAP and entry["bits"] == [b]:
                        cls = STATE_MAP[net][1]
                        if cls != "ctrl":
                            raise Refusal(f"L4: control bit from data register {net!r}")
                        return f"s.{STATE_MAP[net][0]}"
                raise Refusal(f"L4: register bit {b} has no frozen name")
            if kind == "Y":
                if self.cell_class(name)[0] != "ctrl":
                    raise Refusal(f"L4: control bit from data cell {name!r}")
                if name in stack:
                    raise Refusal(f"L4: cycle at {name!r}")
                if (name, idx) not in memo:
                    memo[(name, idx)] = ccell(name, stack | {name})
                return memo[(name, idx)]
            raise Refusal(f"L4: producer {kind!r}")

        def cword(bits, stack) -> str:
            if len(bits) == 1:
                return bit(bits[0], stack)
            return "(" + " && ".join(bit(b, stack) for b in bits) + ")"

        def ccell(name, stack) -> str:
            c = mod["cells"][name]
            t, conn = c["type"], c["connections"]
            p = c.get("parameters", {})
            if t == "$mux":
                return (f"(if {bit(conn['S'][0], stack)} then "
                        f"{cword(conn['B'], stack)} else {cword(conn['A'], stack)})")
            if t == "$pmux":
                sw = pbin(p["S_WIDTH"])
                acc = cword(conn["A"], stack)
                for i in reversed(range(sw)):
                    acc = (f"(if {bit(conn['S'][i], stack)} then "
                           f"{cword([conn['B'][i]], stack)} else {acc})")
                return acc
            if t == "$eq":
                return "(" + " && ".join(
                    f"({bit(a, stack)} == {bit(b, stack)})"
                    for a, b in zip(conn["A"], conn["B"])) + ")"
            if t == "$not":
                return f"(!{bit(conn['A'][0], stack)})"
            if t == "$logic_not":
                return "(!(" + " || ".join(bit(a, stack) for a in conn["A"]) + "))"
            raise Refusal(f"L5: control cell {t!r} at {name!r}")

        def chunks(bits, k, stack, what):
            if len(bits) % k:
                raise Refusal(f"L4: {what}: {len(bits)} bits not divisible into {k} words")
            n = len(bits) // k
            out = []
            for i in range(k):
                blk = tuple(bits[i * n:(i + 1) * n])
                if all(isinstance(b, str) for b in blk):
                    if any(b != "0" for b in blk):
                        raise Refusal(f"L6: {what}: non-zero constant payload word")
                    out.append("BitVec.ofNat W 0")
                    continue
                hit = words.get(blk)
                if hit is None:
                    raise Refusal(f"L4: {what}: block {i} is not a whole word")
                kind, name = hit
                if kind == "port":
                    field, cls = INPUT_MAP[name]
                    if cls != "data":
                        raise Refusal(f"L4: {what}: control port {name!r}")
                    out.append(f"i.{field}")
                elif kind == "Q":
                    for net, entry in mod["netnames"].items():
                        if net in STATE_MAP and entry["bits"] == mod["cells"][name]["connections"]["Q"]:
                            if STATE_MAP[net][1] != "data":
                                raise Refusal(f"L4: {what}: control register {net!r}")
                            out.append(f"s.{STATE_MAP[net][0]}")
                            break
                    else:
                        raise Refusal(f"L4: {what}: register {name!r} has no frozen name")
                else:
                    if self.cell_class(name)[0] != "data":
                        raise Refusal(f"L4: {what}: control cell {name!r}")
                    if name in stack:
                        raise Refusal(f"L4: cycle at {name!r}")
                    if (name, i) not in memo:
                        memo[(name, i)] = dcell(name, stack | {name})
                    out.append(memo[(name, i)])
            return out

        def dcell(name, stack) -> str:
            c = mod["cells"][name]
            t, conn = c["type"], c["connections"]
            if t in PAYLOAD_ARITHMETIC:
                raise Refusal(f"L5: data-class {t!r} at {name!r}")
            k = self.cell_class(name)[1]
            if t == "$mux":
                a = chunks(conn["A"], k, stack, name + ".A")[0]
                b = chunks(conn["B"], k, stack, name + ".B")[0]
                return f"(if {bit(conn['S'][0], stack)} then {b} else {a})"
            if t == "$pmux":
                sw = pbin(c["parameters"]["S_WIDTH"])
                acc = chunks(conn["A"], k, stack, name + ".A")[0]
                arms = chunks(conn["B"], sw * k, stack, name + ".B")
                for i in reversed(range(sw)):
                    acc = (f"(if {bit(conn['S'][i], stack)} then "
                           f"{arms[i]} else {acc})")
                return acc
            raise Refusal(f"L5: data cell {t!r} at {name!r}")

        def field_cell(field: str) -> dict:
            for name, c in mod["cells"].items():
                if c["type"] != "$adff":
                    continue
                for net, entry in mod["netnames"].items():
                    if (net in STATE_MAP and STATE_MAP[net][0] == field
                            and entry["bits"] == c["connections"]["Q"]):
                        return c
            raise Refusal(f"no $adff for {field!r}")

        def state_class(field: str) -> str:
            for net, (f, cls) in STATE_MAP.items():
                if f == field:
                    return cls
            raise KeyError(field)

        def step_expr(field: str) -> str:
            c = field_cell(field)
            p = c["parameters"]
            pol = pbin(p["ARST_POLARITY"])
            arst = p["ARST_VALUE"]
            if state_class(field) == "ctrl":
                d = bit(c["connections"]["D"][0], frozenset())
                v = "true" if arst[-1] == "1" else "false"
            else:
                name = next(n for n, cc in mod["cells"].items() if cc is c)
                k = self.cell_class(name)[1]
                d = chunks(c["connections"]["D"], k, frozenset(), name + ".D")[0]
                if any(ch != "0" for ch in arst):
                    raise Refusal(f"L7: $adff {name}: non-zero ARST_VALUE")
                v = "BitVec.ofNat W 0"
            return (f"(if rst_n then {d} else {v})" if pol == 0
                    else f"(if rst_n then {v} else {d})")

        body = ",\n    ".join(f"{f} := {step_expr(f)}" for f in STATE_ORDER)
        ov = bit(mod["ports"]["out_valid"]["bits"][0], frozenset())
        od = chunks(mod["ports"]["out_data"]["bits"], 1, frozenset(), "out_data")[0]
        ir = bit(mod["ports"]["in_ready"]["bits"][0], frozenset())
        init = ",\n    ".join(
            f"{f} := {'false' if state_class(f) == 'ctrl' else 'BitVec.ofNat W 0'}"
            for f in STATE_ORDER)
        return (
            f"def step (s : RtlSkidState (BitVec W)) (rst_n : Bool)\n"
            f"    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=\n"
            f"  {{ {body} }}\n\n"
            f"def out (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=\n"
            f"  {{ outValid := {ov}\n"
            f"    outData := if {ov} then some ({od}) else none\n"
            f"    inReady := {ir} }}\n\n"
            f"def init : RtlSkidState (BitVec W) :=\n"
            f"  {{ {init} }}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--print", action="store_true", help="print the template")
    args = ap.parse_args()
    try:
        fam = Family(MANIFEST)
    except Refusal as exc:
        print(f"REFUSED: {exc}")
        return 2

    texts = {w: fam.render(w) for w in fam.widths}
    base = texts[fam.widths[0]]
    same = all(t == base for t in texts.values())

    def port_class(cell: str, port: str) -> str:
        """L3: the class of a cell port, from its width parameter's class."""
        c = fam.members[fam.widths[0]]["cells"][cell]
        t, p = c["type"], c.get("parameters", {})

        def cls(key):
            return fam.wlaw.get((cell, key))

        if t == "$adff":
            return {"D": cls("WIDTH"), "Q": cls("WIDTH"),
                    "ARST": ("ctrl", 1), "CLK": ("ctrl", 1)}[port]
        if t == "$mux":
            return {"A": cls("WIDTH"), "B": cls("WIDTH"), "Y": cls("WIDTH"),
                    "S": ("ctrl", 1)}[port]
        if t == "$pmux":
            w = cls("WIDTH")
            sw = pbin(p["S_WIDTH"])
            if port == "B" and w[0] == "data":
                return ("data", w[1] * sw)
            return {"A": w, "Y": w, "B": ("ctrl", sw * w[1]),
                    "S": ("ctrl", sw)}[port]
        if t == "$eq":
            return {"A": cls("A_WIDTH"), "B": cls("B_WIDTH"),
                    "Y": ("ctrl", 1)}[port]
        return {"A": cls("A_WIDTH"), "Y": cls("Y_WIDTH")}[port]

    census: dict[str, int] = {}
    base_mod = fam.members[fam.widths[0]]
    for cell, c in base_mod["cells"].items():
        for port in c["connections"]:
            got = port_class(cell, port)
            key = f"{got[0]}_{got[1]}" if got[0] == "data" else f"ctrl_{got[1]}"
            census[key] = census.get(key, 0) + 1

    print(f"family widths: {fam.widths}")
    print(f"template length: {len(base)} chars, identical across family: {same}")
    print(f"connection census at W={fam.widths[0]}: {dict(sorted(census.items()))}")

    # the refusal witness: the fitted law predicts k*0 = 0 for in_data, the file has 2
    mod0 = json.loads((TASK / "data" / "skid_w0_refused.json").read_text())["modules"]["skid_buffer"]
    k = fam.wordlaw[("port", "in_data")][1]
    observed0 = len(mod0["ports"]["in_data"]["bits"])
    refused0 = observed0 != k * 0
    print(f"DATA_W = 0 refusal witness: in_data width {observed0}, "
          f"law predicts k*0 = {k * 0} -> {'refused' if refused0 else 'NOT refused'}")
    ok = same and refused0 and census == {
        "ctrl_1": 63, "ctrl_2": 17, "ctrl_3": 5, "data_1": 27, "data_3": 1}
    if not ok:
        print(f"census mismatch or template drift: {census}")
    if args.print:
        print()
        print(base)

    print("PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
