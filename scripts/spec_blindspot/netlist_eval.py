#!/usr/bin/env python3
"""Bit-accurate Yosys-JSON evaluator that accepts *mutated* netlists.

`scripts/crosscheck/opentitan-fifo.py:Netlist` is deliberately pinned: it
refuses a JSON whose SHA-256 or cell census differs from the frozen image.
That is the right gate for the G4 cross-check and the wrong gate for a mutant
generator.  This module is the same cell semantics with those two gates
removed, so a mutated netlist can still be stepped bit for bit.

The evaluator is intentionally small and total over the 13 cell types of the
49-cell OpenTitan image.  It is part of the trusted base of the curiosity loop;
the Lean kernel checks the theorems, not this simulator.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

DEPTH, WIDTH = 2, 8
STATE_SUFFIXES = ("wptr_wrap_cnt_q", "rptr_wrap_cnt_q", "under_rst", "storage")


def bitval(v: Any) -> int:
    if isinstance(v, str):
        if v in ("0", "1"):
            return int(v)
        raise ValueError(f"non-2-state literal {v!r}")
    return v


def pbits(s: str) -> int:
    """Yosys parameter literals are binary strings."""
    return int(s, 2)


def signed(x: int, width: int) -> int:
    return x - (1 << width) if width and x >> (width - 1) & 1 else x


def word(bits: list[Any], env: dict[int, int]) -> int:
    """Little-endian value of a connection (bit 0 first)."""
    out = 0
    for i, b in enumerate(bits):
        out |= (env[b] if isinstance(b, int) else bitval(b)) << i
    return out


class Netlist:
    """A Yosys JSON module, evaluated cell by cell (no SHA/census gate)."""

    def __init__(self, data: dict[str, Any], name: str = "netlist") -> None:
        self.name = name
        self.mod = next(iter(data["modules"].values()))
        self.cells: list[dict[str, Any]] = list(self.mod["cells"].values())
        self.ports = {n: p["bits"] for n, p in self.mod["ports"].items()}
        nets = self.mod["netnames"]
        find = lambda s: next(v["bits"] for k, v in nets.items() if k.endswith(s))
        self.wptr_bits, self.rptr_bits = find(STATE_SUFFIXES[0]), find(STATE_SUFFIXES[1])
        self.under_bits, self.storage_bits = find(STATE_SUFFIXES[2]), find(STATE_SUFFIXES[3])
        self.regs: dict[int, dict[str, Any]] = {}
        for c in self.cells:
            if c["type"] not in ("$adff", "$dff"):
                continue
            for i, (q, d) in enumerate(zip(c["connections"]["Q"], c["connections"]["D"])):
                if c["type"] == "$dff":
                    self.regs[q] = {"d": d, "arst": None, "value": 0}
                else:
                    p = c.get("parameters", {})
                    self.regs[q] = {
                        "d": d,
                        "arst": c["connections"]["ARST"][0],
                        "value": (pbits(p["ARST_VALUE"]) >> i) & 1,
                        "polarity": pbits(p["ARST_POLARITY"]),
                    }

    @classmethod
    def load(cls, path: Path) -> "Netlist":
        return cls(json.loads(path.read_text(encoding="utf-8")), path.stem)

    @staticmethod
    def _cell(c: dict[str, Any], env: dict[int, int]) -> None:
        t, con, par = c["type"], c["connections"], c.get("parameters", {})
        width = lambda k: pbits(par[k])
        ywidth = pbits(par["Y_WIDTH"]) if "Y_WIDTH" in par else len(con["Y"])
        mask = (1 << ywidth) - 1
        if t == "$not":
            res = ~word(con["A"], env)
        elif t == "$and":
            res = word(con["A"], env) & word(con["B"], env)
        elif t == "$or":
            res = word(con["A"], env) | word(con["B"], env)
        elif t == "$add":
            res = word(con["A"], env) + word(con["B"], env)
        elif t == "$sub":
            res = word(con["A"], env) - word(con["B"], env)
        elif t == "$mul":
            res = word(con["A"], env) * word(con["B"], env)
        elif t == "$neg":
            res = -signed(word(con["A"], env), width("A_WIDTH"))
        elif t == "$eq":
            res = int(word(con["A"], env) == word(con["B"], env))
        elif t in ("$shift", "$shiftx"):
            a = word(con["A"], env)
            b = signed(word(con["B"], env), width("B_WIDTH"))
            if t == "$shiftx" and (b < 0 or b >= width("A_WIDTH")):
                raise ValueError(f"$shiftx offset {b} outside [0,{width('A_WIDTH')})")
            if a and pbits(par["A_SIGNED"]) and b >= 0:
                a = signed(a, width("A_WIDTH"))
            res = (a << -b) if b < 0 else (a >> b)
        elif t == "$mux":
            res = word(con["B"], env) if word(con["S"], env) else word(con["A"], env)
        else:
            raise ValueError(f"unsupported cell {t}")
        res &= mask
        for i, net in enumerate(con["Y"]):
            env[net] = (res >> i) & 1

    def eval_comb(self, env: dict[int, int]) -> None:
        pending = [c for c in self.cells if c["type"] not in ("$adff", "$dff")]
        while pending:
            rest = []
            for c in pending:
                try:
                    self._cell(c, env)
                except KeyError:
                    rest.append(c)
            if len(rest) == len(pending):
                raise ValueError("combinational cycle")
            pending = rest

    def step(self, state: tuple[int, int, int, int], rst_n: int, wvalid: int,
             wdata: int, rready: int, clr: int = 0):
        """One clock edge; state = (wptr, rptr, under_rst, storage)."""
        w, r, under, storage = state
        env: dict[int, int] = {}
        for bits, val in ((self.wptr_bits, w), (self.rptr_bits, r),
                          (self.under_bits, under), (self.storage_bits, storage)):
            for i, net in enumerate(bits):
                env[net] = (val >> i) & 1
        for name, val in (("rst_ni", rst_n), ("wvalid_i", wvalid),
                          ("rready_i", rready), ("clr_i", clr)):
            env[self.ports[name][0]] = val
        for i, net in enumerate(self.ports["wdata_i"]):
            env[net] = (wdata >> i) & 1
        self.eval_comb(env)
        out = {k[:-2]: word(bits, env) for k, bits in self.ports.items()
               if k.endswith("_o")}
        nxt: dict[int, int] = {}
        def regval(x: Any) -> int:
            return env[x] if isinstance(x, int) else bitval(x)

        for q, reg in self.regs.items():
            if reg["arst"] is not None:
                fire = regval(reg["arst"]) == reg["polarity"]
                nxt[q] = reg["value"] if fire else regval(reg["d"])
            else:
                nxt[q] = regval(reg["d"])
        collect = lambda bits: sum(nxt[net] << i for i, net in enumerate(bits))
        return out, (collect(self.wptr_bits), collect(self.rptr_bits),
                     collect(self.under_bits), collect(self.storage_bits))


def decode(state: tuple[int, int, int, int]) -> dict[str, Any]:
    """The frozen `toRtl` decode of the 2-bit wrap pointers."""
    w, r, under, storage = state
    head, tail = r & 1, w & 1
    count = 0 if w == r else (2 if w == ((r + 2) & 3) else 1)
    return {"head": head, "tail": tail, "count": count,
            "mem": [(storage >> (8 * k)) & 0xFF for k in range(DEPTH)],
            "under": under}


def reachable(state: tuple[int, int, int, int]) -> bool:
    """The frozen `primFifoInv` in Python (no `underRst`, no w = r+3)."""
    w, r, under, _ = state
    return under == 0 and (w - r) & 3 in (0, 1, 2)


def abstract_step(d: dict[str, Any], wvalid: int, wdata: int, rready: int) -> dict[str, Any]:
    """Python mirror of `rtlFifoStep 1` / `fifoStep 1`."""
    push = bool(wvalid) and d["count"] < DEPTH
    pop = bool(rready) and d["count"] > 0
    mem = list(d["mem"])
    if push:
        mem[d["tail"]] = wdata
    return {"head": (d["head"] + int(pop)) % DEPTH,
            "tail": (d["tail"] + int(push)) % DEPTH,
            "count": d["count"] + int(push) - int(pop), "mem": mem}


def abstract_out(d: dict[str, Any]) -> dict[str, int | None]:
    """The observable channels of `FifoOutput` (rdata is `Option`)."""
    return {"wready": int(d["count"] < DEPTH),
            "rvalid": int(d["count"] > 0),
            "rdata": d["mem"][d["head"]] if d["count"] > 0 else None}
