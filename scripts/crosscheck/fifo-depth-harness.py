#!/usr/bin/env python3
"""Independent cross-check for `fifo-depth-harness` (F3b, issue #34).

Standard-library Python only, no Lean import.  Three independent sources are
compared:

1. the checked-in Yosys 0.33 JSONs, interpreted **directly** as a bit-level
   netlist (every `$mux`/`$pmux`/`$eq`/`$lt`/`$add`/`$sub`/`$and`/`$not`/
   `$logic_not`/`$reduce_bool` cell is evaluated; `$adff`/`$dff` words are the
   state; an `x` default is an error, not a default);
2. a from-scratch SystemVerilog transition written from the contract text
   (`rtl/sync_fifo.sv`, not from the emitter): comparison-wrap pointers, the
   unique-case occupancy counter, the `$dff` memory held on reset, the read
   `mem[head]`;
3. the emitted Lean text `SilicaMine/Spec/Gen/FifoD{2,3,4}.lean` (which must
   contain the `% DEPTH` read/write totalisations, the netlist-derived width
   literals and the reset-hold of the memory).

It walks the **whole** state and input space at each depth (512 / 4096 / 16384
state-input pairs), with `rst_n` true and false, gated by `rtlFifoInv` at
`DEPTH = 3` only, checks that the one-hot read covers the pointer space exactly
at `DEPTH = 2^PTR_W`, and runs sabotage models that must be caught (read
`head + 1`, write `tail + 1`, `push` ignoring `count < DEPTH`, a one-bit
occupancy counter, and dropping the invariant at `DEPTH = 3`).

Prints one JSON report on the last line; exit 0 iff every check passes.
"""

from __future__ import annotations

import json
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent.parent
TASK = ROOT / "research" / "tasks" / "fifo-depth-harness"
DEPTHS = (2, 3, 4)

# Read-only anchors from contract.json (frozen_hashes).  Pin failures are
# report-only: they feed the existing pass/fail report, never a gate decision.
JSON_SHA = {
    2: "f04ec8f6bd3f31ce1a1cc3bc5e634402f6e8c79f9b1352e101dfd4cfa56de02b",
    3: "7a0fc14e4e4a68c05399fe2b52b66430aa4fc133a1a929703740af2d0044e3d4",
    4: "7c0cd8941e6a73a79fa33559bbda13fdc3f490ba668a1b1bf78f8b781d790f60",
}
GEN_LEAN_SHA = {
    2: "6c9f4c2056c3fc4556bda53818a6d308a63d24fef36b65baa4be21170a1d824f",
    3: "6f9b2da3ab1135c2f5948451114b0d8042a5c2bf2114bc6725b3d501eb1a610e",
    4: "23c9b67ca9d97b42bc29dea2b3620ddcf2e5ab22e858f12e61bd5dfadba3c069",
}
NETLIST_CENSUS = {
    2: {"$add": 3, "$adff": 3, "$and": 2, "$dff": 2, "$eq": 2, "$lt": 1,
        "$mux": 10, "$not": 1, "$pmux": 2, "$reduce_bool": 1, "$sub": 1},
    3: {"$add": 3, "$adff": 3, "$and": 2, "$dff": 3, "$eq": 8,
        "$logic_not": 2, "$lt": 1, "$mux": 13, "$pmux": 2,
        "$reduce_bool": 1, "$sub": 1},
    4: {"$add": 3, "$adff": 3, "$and": 2, "$dff": 4, "$eq": 10,
        "$logic_not": 2, "$lt": 1, "$mux": 16, "$pmux": 2,
        "$reduce_bool": 1, "$sub": 1},
}
DISCREPANCY_CLASS = ["Too weak"]


def verify_frozen_pins(c: Checker) -> None:
    """Report-only pins: 3 netlist JSONs (SHA+census) + 3 generated Lean (SHA).

    The generated-Lean SHA pins complement (never replace) the substring check
    in ``check_emitted``; that check is explicitly a *generated-artifact* check,
    not a frozen-input check and not a semantic re-implementation.
    """
    for depth in DEPTHS:
        c.verify_pin(TASK / "data" / f"fifo_d{depth}_w1.json",
                     sha256=JSON_SHA[depth], census=NETLIST_CENSUS[depth],
                     module="sync_fifo")
        c.verify_pin(ROOT / "SilicaMine" / "Spec" / "Gen" / f"FifoD{depth}.lean",
                     sha256=GEN_LEAN_SHA[depth], module=None)


class Undefined(Exception):
    """An `x` value was reached (the RTL's undefined domain)."""


# ---------------------------------------------------------------------------
# 1. The Yosys JSON as a bit-level netlist
# ---------------------------------------------------------------------------


class Netlist:
    def __init__(self, depth: int) -> None:
        path = TASK / "data" / f"fifo_d{depth}_w1.json"
        self.path = path
        module = json.loads(path.read_text(encoding="utf-8"))["modules"]["sync_fifo"]
        self.module = module
        self.cells = module["cells"]
        self.ports = module["ports"]
        self.netnames = module["netnames"]
        self.depth = depth
        self.prod: dict = {}
        for name, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for i, bit in enumerate(entry["bits"]):
                self.prod[bit] = ("port", name, i)
        for name, cell in self.cells.items():
            if cell["type"] in ("$adff", "$dff"):
                bits = cell["connections"]["Q"]
                kind = "reg"
            else:
                bits = cell["connections"]["Y"]
                kind = "cell"
            for i, bit in enumerate(bits):
                self.prod[bit] = (kind, name, i)
        # state words and the memory array
        self.state_words: dict[str, list] = {}
        self.mem_cells: list[tuple[int, str]] = []
        for name, cell in sorted(self.cells.items()):
            if cell["type"] != "$adff":
                continue
            q = cell["connections"]["Q"]
            hits = [n for n in self.netnames if self.netnames[n].get("bits") == q]
            field = next(n[:-2] for n in hits if n.endswith("_q"))
            self.state_words[field] = q
        for name, cell in sorted(self.cells.items()):
            if cell["type"] != "$dff":
                continue
            q = cell["connections"]["Q"]
            hits = [n for n in self.netnames
                    if n.startswith("mem[") and n.endswith("]")
                    and self.netnames[n].get("bits") == q]
            index = int(hits[0][4:-1])
            self.mem_cells.append((index, name))
        self.mem_cells.sort()
        self.push_bit, self.pop_bit = self._gates()

    # -- gates -----------------------------------------------------------

    def _gates(self):
        def and_of(x, y):
            hits = [n for n, c in self.cells.items()
                    if c["type"] == "$and"
                    and {tuple(c["connections"]["A"]), tuple(c["connections"]["B"])}
                    == {tuple(x), tuple(y)}]
            return self.cells[hits[0]]["connections"]["Y"][0]
        return (and_of(self.ports["in_valid"]["bits"], self.ports["in_ready"]["bits"]),
                and_of(self.ports["out_ready"]["bits"], self.ports["out_valid"]["bits"]))

    # -- evaluation ------------------------------------------------------

    @staticmethod
    def _word_value(bits: list, nl, ctx) -> int:
        value = 0
        for i, bit in enumerate(bits):
            value |= nl.bit(bit, ctx) << i
        return value

    def bit(self, bit, ctx) -> int:
        if isinstance(bit, str):
            if bit in "01":
                return int(bit)
            raise Undefined(bit)
        if bit in ctx["values"]:
            return ctx["values"][bit]
        prod = self.prod.get(bit)
        if prod is None:
            raise AssertionError(f"undriven bit {bit}")
        kind, name, index = prod
        if kind == "port":
            return ctx["inputs"][name][index]
        if kind == "reg":
            cell = self.cells[name]
            field = [f for f, q in self.state_words.items()
                     if q == cell["connections"]["Q"]]
            if field:
                return (ctx["state"][field[0]] >> index) & 1
            index_map = {i: k for i, (k, _n) in enumerate(self.mem_cells)}
            mem_index = [k for k, n in self.mem_cells if n == name][0]
            return (ctx["state"]["mem"][mem_index] >> index) & 1
        return self.cell_word(name, ctx)[index]

    def cell_word(self, name, ctx) -> list:
        memo = ctx["memo"]
        if name in memo:
            return memo[name]
        if name in ctx["stack"]:
            raise AssertionError(f"combinational cycle through {name}")
        ctx["stack"].add(name)
        cell = self.cells[name]
        ctype = cell["type"]
        con = cell["connections"]
        params = cell.get("parameters", {})

        def val(bits):
            return self._word_value(bits, self, ctx)

        if ctype == "$mux":
            s = self.bit(con["S"][0], ctx)
            arm = list(con["B"] if s else con["A"])
            word = [self.bit(b, ctx) for b in arm]
        elif ctype == "$pmux":
            s_width = int(params["S_WIDTH"], 2)
            width = int(params["WIDTH"], 2)
            word = None
            for i in range(s_width):
                if self.bit(con["S"][i], ctx):
                    word = list(con["B"][i * width:(i + 1) * width])
                    break
            if word is None:
                if any(isinstance(b, str) and b not in "01" for b in con["A"]):
                    raise Undefined("read default")
                word = [self.bit(b, ctx) for b in con["A"]]
            else:
                word = [self.bit(b, ctx) for b in word]
        elif ctype == "$eq":
            word = [int(val(con["A"]) == val(con["B"]))]
        elif ctype == "$lt":
            word = [int(val(con["A"]) < val(con["B"]))]
        elif ctype in ("$add", "$sub"):
            y_width = int(params["Y_WIDTH"], 2)
            a, b = val(con["A"]), val(con["B"])
            value = (a + b) if ctype == "$add" else (a - b)
            word = [(value % (2 ** y_width)) >> i & 1 for i in range(y_width)]
        elif ctype == "$and":
            word = [self.bit(con["A"][0], ctx) & self.bit(con["B"][0], ctx)]
        elif ctype == "$not":
            word = [1 - self.bit(con["A"][0], ctx)]
        elif ctype == "$logic_not":
            word = [int(val(con["A"]) == 0)]
        elif ctype == "$reduce_bool":
            word = [int(val(con["A"]) != 0)]
        else:
            raise AssertionError(f"unexpected cell type {ctype}")
        ctx["stack"].remove(name)
        memo[name] = word
        return word

    def word(self, bits: list, ctx) -> int:
        return self._word_value(bits, self, ctx)

    # -- one transition --------------------------------------------------

    def step(self, state: dict, iv: int, d: int, ory: int, rst: int) -> dict:
        inputs = {"in_valid": [iv], "in_data": [d], "out_ready": [ory],
                  "rst_n": [rst], "clk": [0]}
        ctx = {"state": state, "inputs": inputs, "values": {}, "memo": {},
               "stack": set()}
        # Q bits as values (old state)
        for field, q in self.state_words.items():
            for i, bit in enumerate(q):
                ctx["values"][bit] = (state[field] >> i) & 1
        for mem_index, name in self.mem_cells:
            q = self.cells[name]["connections"]["Q"]
            for i, bit in enumerate(q):
                ctx["values"][bit] = (state["mem"][mem_index] >> i) & 1
        nxt = {}
        for field, q in self.state_words.items():
            name = [n for n, c in self.cells.items()
                    if c["type"] == "$adff" and c["connections"]["Q"] == q][0]
            params = self.cells[name].get("parameters", {})
            polarity = int(params["ARST_POLARITY"], 2)
            asserted = (rst == 0) if polarity == 0 else (rst == 1)
            if asserted:
                nxt[field] = int(params["ARST_VALUE"], 2)
            else:
                d_bits = self.cells[name]["connections"]["D"]
                nxt[field] = self.word(d_bits, ctx)
        mem = []
        for mem_index, name in self.mem_cells:
            d_bits = self.cells[name]["connections"]["D"]
            mem.append(self.word(d_bits, ctx))
        nxt["mem"] = tuple(mem)
        return nxt

    def out(self, state: dict, iv: int, d: int, ory: int) -> tuple:
        inputs = {"in_valid": [iv], "in_data": [d], "out_ready": [ory],
                  "rst_n": [1], "clk": [0]}
        ctx = {"state": state, "inputs": inputs, "values": {}, "memo": {},
               "stack": set()}
        for field, q in self.state_words.items():
            for i, bit in enumerate(q):
                ctx["values"][bit] = (state[field] >> i) & 1
        for mem_index, name in self.mem_cells:
            q = self.cells[name]["connections"]["Q"]
            for i, bit in enumerate(q):
                ctx["values"][bit] = (state["mem"][mem_index] >> i) & 1
        valid = self.word(self.ports["out_valid"]["bits"], ctx)
        ready = self.word(self.ports["in_ready"]["bits"], ctx)
        data_bits = self.ports["out_data"]["bits"]
        data = self.word(data_bits, ctx)
        return valid, data, ready

    def read_defined(self, head: int) -> bool:
        """Whether the read `$pmux` decodes `head` (no `x` default)."""
        # the read is the cell driving out_data
        targets = self.ports["out_data"]["bits"]
        name = [n for n, c in self.cells.items()
                if c["connections"].get("Y") == targets][0]
        cell = self.cells[name]
        if cell["type"] != "$pmux":
            raise AssertionError("the read is not a $pmux")
        state = {"head": head, "tail": 0, "count": 0,
                 "mem": tuple(0 for _ in self.mem_cells)}
        inputs = {"in_valid": [0], "in_data": [0], "out_ready": [0],
                  "rst_n": [1], "clk": [0]}
        ctx = {"state": state, "inputs": inputs, "values": {}, "memo": {},
               "stack": set()}
        for field, q in self.state_words.items():
            for i, bit in enumerate(q):
                ctx["values"][bit] = (state[field] >> i) & 1
        for mem_index, name_q in self.mem_cells:
            q = self.cells[name_q]["connections"]["Q"]
            for i, bit in enumerate(q):
                ctx["values"][bit] = 0
        for i, s_bit in enumerate(cell["connections"]["S"]):
            if self.bit(s_bit, ctx):
                return True
        return False


# ---------------------------------------------------------------------------
# 2. The SystemVerilog model, from the contract text
# ---------------------------------------------------------------------------


def sv_out(depth: int, state, iv: int, ory: int, saboteur: str | None = None):
    head, _tail, count, mem = state
    valid = int(count > 0)
    index = (head + 1) % depth if saboteur == "read_plus_one" else head
    data = mem[index] if valid else None
    ready = int(count < depth)
    return valid, data, ready


def sv_step(depth: int, state, iv: int, d: int, ory: int, rst: int,
            saboteur: str | None = None):
    head, tail, count, mem = state
    push = int(bool(iv) and count < depth)
    pop = int(bool(ory) and count > 0)
    if saboteur == "push_ignores_full":
        push = int(bool(iv))
    if not rst:
        return 0, 0, 0, tuple(mem)
    head2 = (0 if head == depth - 1 else head + 1) if pop else head
    tail2 = (0 if tail == depth - 1 else tail + 1) if push else tail
    if saboteur == "count_down_one_bit":
        if push and not pop:
            count2 = (count + 1) % 2
        elif pop and not push:
            count2 = (count - 1) % 2
        else:
            count2 = count
    else:
        if push and not pop:
            count2 = count + 1
        elif pop and not push:
            count2 = count - 1
        else:
            count2 = count
    mem2 = list(mem)
    if push:
        index = (tail + 1) % depth if saboteur == "write_plus_one" else tail % depth
        mem2[index] = d
    return head2, tail2, count2, tuple(mem2)


def inv(depth: int, state) -> bool:
    head, tail, count, _mem = state
    return (head < depth and tail < depth and count <= depth
            and tail == (head + count) % depth)


# ---------------------------------------------------------------------------
# 3. The comparison
# ---------------------------------------------------------------------------


def state_space(nl: Netlist, depth: int):
    ptr_w = len(nl.state_words["head"])
    cnt_w = len(nl.state_words["count"])
    for head in range(2 ** ptr_w):
        for tail in range(2 ** ptr_w):
            for count in range(2 ** cnt_w):
                for mem in product((0, 1), repeat=depth):
                    yield {"head": head, "tail": tail, "count": count,
                           "mem": tuple(mem)}


def compare(depth: int, gate_inv: bool, saboteur: str | None,
            check_out: bool = True, stop_after: int | None = None) -> dict:
    nl = Netlist(depth)
    checks = 0
    failures = []
    undefined = 0
    for state in state_space(nl, depth):
        s = (state["head"], state["tail"], state["count"], state["mem"])
        if gate_inv and not inv(depth, s):
            continue
        for iv, d, ory in product((0, 1), repeat=3):
            for rst in (1, 0):
                want = sv_step(depth, s, iv, d, ory, rst, saboteur)
                try:
                    got = nl.step(state, iv, d, ory, rst)
                except Undefined:
                    undefined += 1
                    failures.append({"state": s, "iv": iv, "d": d, "ory": ory,
                                     "rst": rst, "why": "x in the step"})
                    continue
                got_t = (got["head"], got["tail"], got["count"], got["mem"])
                checks += 1
                if got_t != want:
                    failures.append({"state": s, "iv": iv, "d": d, "ory": ory,
                                     "rst": rst, "json": got_t, "sv": want})
                    if stop_after and len(failures) >= stop_after:
                        return {"depth": depth, "gate_inv": gate_inv,
                                "saboteur": saboteur, "checks": checks,
                                "undefined": undefined, "failures": failures,
                                "failure_count": len(failures)}
            if check_out:
                want_out = sv_out(depth, s, iv, ory, saboteur)
                try:
                    got_valid, got_data, got_ready = nl.out(state, iv, d, ory)
                    got_out = (got_valid, got_data if got_valid else None, got_ready)
                except Undefined:
                    undefined += 1
                    failures.append({"state": s, "iv": iv, "ory": ory,
                                     "why": "x in out_data"})
                    continue
                checks += 1
                if got_out != want_out:
                    failures.append({"state": s, "iv": iv, "ory": ory,
                                     "json": got_out, "sv": want_out})
                    if stop_after and len(failures) >= stop_after:
                        return {"depth": depth, "gate_inv": gate_inv,
                                "saboteur": saboteur, "checks": checks,
                                "undefined": undefined, "failures": failures,
                                "failure_count": len(failures)}
    return {"depth": depth, "gate_inv": gate_inv, "saboteur": saboteur,
            "checks": checks, "undefined": undefined,
            "failures": failures[:5], "failure_count": len(failures)}


def cover(depth: int) -> bool:
    nl = Netlist(depth)
    ptr_w = len(nl.state_words["head"])
    return all(nl.read_defined(head) for head in range(2 ** ptr_w))


def check_emitted(depth: int) -> list[str]:
    """GENERATED-ARTIFACT check (not a frozen-input check).

    A substring check over an emitted Lean file; it is deliberately weaker
    than semantic equivalence.  The independent frozen-input anchor for this
    artifact is its SHA-256 pin in ``verify_frozen_pins`` (FifoD{depth}.lean).
    """
    path = ROOT / "SilicaMine" / "Spec" / "Gen" / f"FifoD{depth}.lean"
    text = path.read_text(encoding="utf-8")
    code = "\n".join(line for line in text.splitlines()
                    if not line.lstrip().startswith("--"))
    nl = Netlist(depth)
    ptr_w = len(nl.state_words["head"])
    cnt_w = len(nl.state_words["count"])
    n = depth - 1
    errors = []
    required = {
        f"namespace SilicaMine.Spec.FifoD{depth}": "namespace",
        f"head : BitVec {ptr_w}": "head width",
        f"count : BitVec {cnt_w}": "count width",
        f"s.head.toNat % fifoDepth {n}": "read totalisation",
        f"s.tail.toNat % fifoDepth {n}": "write index",
        "Function.update s.mem": "memory fold",
        "else s.mem": "reset hold",
        "else 0": "control reset",
    }
    for needle, what in required.items():
        if needle not in text:
            errors.append(f"GENERATED-ARTIFACT CHECK (not a frozen-input pin) "
                          f"DEPTH {depth}: emitted text lacks {what} ({needle!r})")
    for forbidden in ("sorry", "admit", "native_decide", "bv_decide", "axiom "):
        if forbidden in code:
            errors.append(f"GENERATED-ARTIFACT CHECK (not a frozen-input pin) "
                          f"DEPTH {depth}: emitted text contains {forbidden!r}")
    return errors


def main() -> int:
    failures: list[str] = []
    report = {"task": "fifo-depth-harness", "depths": {}, "saboteurs": {},
              "checks": 0, "failures": failures}
    # Report-only pins + classification.  The detailed diagnostic report shape
    # is preserved; these results are merged into it additively below.
    c = Checker("fifo-depth-harness", discrepancy_classes=DISCREPANCY_CLASS)
    verify_frozen_pins(c)

    # (1) whole-space equality with the from-scratch SV model.
    for depth in DEPTHS:
        row = compare(depth, gate_inv=(depth == 3), saboteur=None)
        report["depths"][str(depth)] = {
            "checks": row["checks"], "failure_count": row["failure_count"],
            "undefined": row["undefined"], "inv_relative": depth == 3,
        }
        report["checks"] += row["checks"]
        if row["failure_count"]:
            failures.append(f"DEPTH {depth}: {row['failure_count']} mismatches "
                            f"(first {row['failures'][0]})")

    # (2) the read decode covers the pointer space iff DEPTH = 2^PTR_W.
    covers = {depth: cover(depth) for depth in DEPTHS}
    report["pointer_space_covered"] = covers
    if covers != {2: True, 3: False, 4: True}:
        failures.append(f"read cover {covers} != {{2: True, 3: False, 4: True}}")
    if {d for d in DEPTHS if covers[d]} != {2, 4}:
        failures.append(f"covered depths {sorted(d for d in DEPTHS if covers[d])} "
                        f"!= [2, 4]")

    # (3) the emitted text carries the contracted totalisations and widths.
    for depth in DEPTHS:
        errs = check_emitted(depth)
        report.setdefault("emitted", {})[str(depth)] = {"ok": not errs,
                                                        "errors": errs}
        failures.extend(errs)

    # (4) saboteurs must be caught.
    saboteurs = {
        "read_plus_one": (2, 3, 4),
        "write_plus_one": (2, 3, 4),
        "push_ignores_full": (2, 3, 4),
        "count_down_one_bit": (2, 3, 4),
        "inv_dropped_d3": (3,),
    }
    for name, depths in saboteurs.items():
        caught = True
        for depth in depths:
            if name == "inv_dropped_d3":
                # without `rtlFifoInv` the step wrap differs at head = 3 and the
                # read hits the `x` default, so the equality must fail.
                row = compare(depth, gate_inv=False, saboteur=None, stop_after=1)
                caught = caught and row["failure_count"] > 0
            else:
                row = compare(depth, gate_inv=(depth == 3), saboteur=name,
                              stop_after=1)
                caught = caught and row["failure_count"] > 0
            report["saboteurs"].setdefault(name, {})[str(depth)] = {
                "failure_count": row["failure_count"],
            }
        if not caught:
            failures.append(f"saboteur {name!r} was not caught")
        else:
            report["checks"] += 1

    # Merge the report-only pin results.  `failures` is the same list object as
    # report["failures"], so extending it updates the report in place.
    failures.extend(c.failures)
    report["checks"] += c.checks
    report["pin_checks"] = c.checks
    report["discrepancy_class"] = c.discrepancy_classes
    report["discrepancy_class_note"] = (
        "report-only; not consumed by the crosscheck_ok gate")
    report["generated_artifact_checks"] = (
        "check_emitted() is a generated-Lean substring check, complemented by "
        "an independent SHA pin on the same generated file")
    report["pass"] = not failures
    print(json.dumps(report))
    if failures:
        for f in failures[:10]:
            print(f"FAIL: {f}", file=sys.stderr)
        return 1
    print(f"PASS: {report['checks']} independent checks "
          f"(whole state/input space at DEPTH {list(DEPTHS)}, "
          f"{sum(report['depths'][str(d)]['checks'] for d in DEPTHS)} "
          f"step/output comparisons)", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
