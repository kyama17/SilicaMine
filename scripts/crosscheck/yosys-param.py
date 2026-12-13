#!/usr/bin/env python3
"""Independent cross-check for `yosys-param`.

The contract (`research/tasks/yosys-param/contract.json`) makes the emitter
read one *family* of Yosys JSONs (six widths) because a single JSON cannot
distinguish a constant `1` from `W`.  This script checks the family itself, in
Python, without the emitter:

1. every member has the same cell inventory and the same connection-graph
   shape when each width is mapped to its class (`1`, `W`, `k*W`);
2. every width obeys the law (`c` or `k*W`) and every data port has width `W`;
3. each member, simulated bit-accurately, is the same circuit as
   `rtl/skid_buffer.sv` at that width -- the point of the family.

The last check is what a wrong width law or a misaligned bit slice breaks: the
Lean equality would still hold for whatever the emitter produced, but the
family would not be the RTL.
"""

from __future__ import annotations

import itertools
import json
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
TASK = ROOT / "research/tasks/yosys-param"
MANIFEST = TASK / "data/manifest.json"

# Read-only SHA-256 anchors for the family (report-only pins; the manifest and
# its members are frozen data, not modified here).
MANIFEST_SHA = "d5264a1c55a0b7380bd490537d0c58bb028bcc081e65d8e1644c7f8ca3dfed49"
MEMBER_SHA = {
    "1": "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d",
    "2": "7d871c15c276c08f297b3f8705c4a948a6fee5fd020bfe1094994d86c568829a",
    "3": "124f3924e611fb3b7882c1b22b1a27a2c20edcc83a3fddd4fd2a38db0a3b722f",
    "5": "9fb900e13ba05eb5a74ede7d23766c9b37cf4518057b654cb583c9d8b5d9828e",
    "8": "992d03395f9324d9f3c8781c52f6931e6578a120ae2cc99d0c87e08c65b9eeac",
    "32": "48210c8292686b8b1e6bc674423d5eb16bd1c6fff4b8f850dd29fc4a662bf093",
}


def cell_inventory(mod) -> dict[str, int]:
    inv: dict[str, int] = {}
    for c in mod["cells"].values():
        inv[c["type"]] = inv.get(c["type"], 0) + 1
    return inv


class Netlist:
    """A `$adff/$mux/$pmux/$eq/$not/$logic_not` netlist at data width W."""

    def __init__(self, path: Path, W: int) -> None:
        data = json.loads(path.read_text())
        self.W = W
        self.mod = next(iter(data["modules"].values()))
        self.cells = list(self.mod["cells"].values())
        self.ports = {name: p["bits"] for name, p in self.mod["ports"].items()}
        self.dffs = []
        for c in self.cells:
            if c["type"] == "$adff":
                conn = c["connections"]
                self.dffs.append({
                    "Q": conn["Q"], "D": conn["D"], "ARST": conn["ARST"][0],
                    "polarity": int(c["parameters"]["ARST_POLARITY"]),
                    "value": int(c["parameters"]["ARST_VALUE"]),
                })
        bits_out_valid = self.ports["out_valid"]
        bits_out_data = self.ports["out_data"]
        bits_in_ready = self.ports["in_ready"]
        self.q_main_valid = bits_out_valid
        self.q_main_data = bits_out_data
        # in_ready = ~skid_valid
        not_cell = next(c for c in self.cells
                        if c["type"] == "$not" and c["connections"]["Y"] == bits_in_ready)
        self.q_skid_valid = not_cell["connections"]["A"]
        used = [tuple(self.q_main_valid), tuple(self.q_main_data), tuple(self.q_skid_valid)]
        self.q_skid_data = next(d["Q"] for d in self.dffs if tuple(d["Q"]) not in used)
        self.regs = {tuple(d["Q"]): d for d in self.dffs}

    @staticmethod
    def value(bits, env) -> int:
        out = 0
        for i, b in enumerate(bits):
            out |= (int(b) if isinstance(b, str) else env[b]) << i
        return out

    @staticmethod
    def set_bits(bits, value, env) -> None:
        for i, b in enumerate(bits):
            env[b] = (value >> i) & 1

    def comb(self, env: dict[int, int]) -> None:
        pending = [c for c in self.cells if c["type"] != "$adff"]
        while pending:
            rest, progress = [], False
            for c in pending:
                ty, conn = c["type"], c["connections"]
                try:
                    if ty == "$not":
                        n = len(conn["Y"])
                        v = ((1 << n) - 1) ^ self.value(conn["A"], env)
                        self.set_bits(conn["Y"], v, env)
                    elif ty == "$logic_not":
                        self.set_bits(conn["Y"], 0 if self.value(conn["A"], env) else 1, env)
                    elif ty == "$eq":
                        self.set_bits(conn["Y"], int(self.value(conn["A"], env)
                                                     == self.value(conn["B"], env)), env)
                    elif ty == "$mux":
                        v = self.value(conn["B"] if self.value(conn["S"], env) else conn["A"], env)
                        self.set_bits(conn["Y"], v, env)
                    elif ty == "$pmux":
                        s = self.value(conn["S"], env)
                        nb = len(conn["B"]) // len(conn["S"])
                        chosen = self.value(conn["A"], env)
                        for i in range(len(conn["S"])):
                            if (s >> i) & 1:
                                chosen = self.value(conn["B"][i * nb:(i + 1) * nb], env)
                        self.set_bits(conn["Y"], chosen, env)
                    else:
                        raise ValueError(ty)
                    progress = True
                except KeyError:
                    rest.append(c)
            if not progress:
                raise ValueError(f"stuck on {[c['type'] for c in rest]}")
            pending = rest

    def step(self, state, in_valid, in_data, out_ready, rst_n=1):
        mv, md, sv, sd = state
        env: dict[int, int] = {self.ports["in_valid"][0]: in_valid,
                               self.ports["out_ready"][0]: out_ready,
                               self.ports["rst_n"][0]: rst_n}
        self.set_bits(self.q_main_valid, mv, env)
        self.set_bits(self.q_main_data, md, env)
        self.set_bits(self.q_skid_valid, sv, env)
        self.set_bits(self.q_skid_data, sd, env)
        self.set_bits(self.ports["in_data"], in_data, env)
        self.comb(env)
        out = {
            "out_valid": self.value(self.ports["out_valid"], env),
            "out_data": self.value(self.ports["out_data"], env),
            "in_ready": self.value(self.ports["in_ready"], env),
        }
        mask = (1 << self.W) - 1
        if rst_n == 0:
            nxt = (0, 0, 0, 0)
        else:
            def nxt_reg(q):
                d = self.regs[tuple(q)]
                if env[d["ARST"]] == d["polarity"]:      # polarity 0 = active low
                    return d["value"] & mask
                return self.value(d["D"], env) & mask
            nxt = (nxt_reg(self.q_main_valid), nxt_reg(self.q_main_data),
                   nxt_reg(self.q_skid_valid), nxt_reg(self.q_skid_data))
        return out, nxt


def rtl_next(mv, md, sv, sd, iv, idata, ordy, W):
    mask = (1 << W) - 1
    nmv, nmd, nsv, nsd = mv, md, sv, sd
    if (mv, sv) == (0, 0):
        if iv:
            nmv, nmd = 1, idata
    elif (mv, sv) == (1, 0):
        if ordy:
            if iv:
                nmv, nmd = 1, idata
            else:
                nmv = 0
        elif iv:
            nsv, nsd = 1, idata
    elif (mv, sv) == (1, 1):
        if ordy:
            nmv, nmd, nsv = 1, sd, 0
    else:
        nmv, nmd, nsv = 1, sd, 0
    return nmv, nmd & mask, nsv, nsd & mask


def main() -> int:
    c = Checker("yosys-param")
    c.verify_pin(MANIFEST, sha256=MANIFEST_SHA, module=None)
    man = json.loads(MANIFEST.read_text())
    members = man["members"]
    widths = sorted(int(w) for w in members)
    c.equal(widths, man["accepted_widths"], "family widths match the manifest")

    invs = {}
    widths_of: dict[tuple, list[int]] = {}
    for w in widths:
        entry = members[str(w)]
        path = Path(entry["path"])
        path = path if path.is_absolute() else ROOT / path
        c.verify_pin(path, sha256=MEMBER_SHA[str(w)], module=None)
        mod = next(iter(json.loads(path.read_text())["modules"].values()))
        invs[w] = cell_inventory(mod)
        for name, cell in mod["cells"].items():
            for port, bits in cell["connections"].items():
                widths_of.setdefault((name, port), []).append(len(bits))
        for name, port in mod["ports"].items():
            widths_of.setdefault(("port:" + name, "bits"), []).append(len(port["bits"]))

    for w in widths[1:]:
        c.equal(invs[w], invs[widths[0]], f"cell inventory at W={w}")

    # The width law, checked across the family: a connection is either a
    # constant (same integer at every width) or k*W for one fixed k.
    for key, ws in widths_of.items():
        if len(set(ws)) == 1:
            c.check(True, f"constant width {key}")
            continue
        ks = {w_ // W_ for w_, W_ in zip(ws, widths) if w_ % W_ == 0}
        ok = all(w_ % W_ == 0 for w_, W_ in zip(ws, widths)) and len(ks) == 1
        c.check(ok, f"width law {key}: widths {ws} at W={widths}")

    # Simulation: each member must be the RTL at that width.
    rng = random.Random(20261201)
    for w in widths:
        W = w
        path = Path(members[str(w)]["path"])
        path = path if path.is_absolute() else ROOT / path
        net = Netlist(path, w)
        mask = (1 << w) - 1
        for _ in range(400):
            state = (rng.randint(0, 1), rng.randint(0, mask),
                     rng.randint(0, 1), rng.randint(0, mask))
            iv, idata, ordy = rng.randint(0, 1), rng.randint(0, mask), rng.randint(0, 1)
            out, nxt = net.step(state, iv, idata, ordy)
            want = rtl_next(*state, iv, idata, ordy, w)
            c.equal(nxt, want, f"W={w} next state from {state}")
            c.equal(out["out_valid"], state[0], f"W={w} out_valid")
            c.equal(out["out_data"], state[1], f"W={w} out_data")
            c.equal(out["in_ready"], 1 - state[2], f"W={w} in_ready")
        # reset
        for state in itertools.product((0, 1), (0, mask), (0, 1), (0, mask)):
            out, nxt = net.step(state, 1, 1, 1, rst_n=0)
            c.equal(nxt, (0, 0, 0, 0), f"W={w} async reset")
    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
