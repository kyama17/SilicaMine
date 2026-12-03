#!/usr/bin/env python3
"""Independent cross-check for `opentitan-fifo` (issue #46).

The contract (`research/tasks/opentitan-fifo/contract.json`,
`acceptance.crosscheck`) names this script.  It is a second implementation of
the *netlist* semantics: it reads the checked-in Yosys 0.71 JSON
(`data/prim_fifo_d2_w8.json`) directly, evaluates the 49 cells bit-accurately,
and compares them with

1. a hand transcription of the **adapted** OpenTitan source
   (`prim_fifo_sync.sv` + `prim_fifo_sync_cnt.sv`, `Depth = 2`, `Width = 8`,
   `Pass = 0`, `Secure = 0`, `NeverClears = 0`, `clr_i = 0`), and
2. a plain Python list queue of capacity 2, the abstract `fifoStep 1` model.

It shares no code with `scripts/yosys_to_lean.py`, with the generated Lean
model `SilicaMine/Spec/Gen/PrimFifoD2.lean`, or with the link
`SilicaMine/Spec/YosysPrimFifo.lean`, so an emitter misreading (an address at
`head` instead of `tail`, a wrong wrap, a full/empty confusion) shows up here
even when the Lean equality still holds against the wrong model.

The state decode is the contract's: head = rptr % 2, tail = wptr % 2,
count = 0 if w = r, 2 if w = r + 2, else 1 (mod 4).  The check is run over the
12 reachable pointer pairs and the four input-bit pairs, with three payloads,
plus the empty, full, wrapping and two invariant-counterexample states.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
JSON_PATH = ROOT / "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
JSON_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
CELL_CENSUS = {
    "$add": 5, "$adff": 3, "$and": 7, "$dff": 1, "$eq": 3, "$mul": 2,
    "$mux": 11, "$neg": 2, "$not": 9, "$or": 1, "$shift": 2, "$shiftx": 1,
    "$sub": 2,
}
DEPTH, WIDTH = 2, 8


def bitval(v) -> int:
    if isinstance(v, str):
        if v in ("0", "1"):
            return int(v)
        raise ValueError(f"non-2-state literal {v!r}")
    return v


def pbits(s: str) -> int:
    """Yosys parameter literals are binary strings."""
    return int(s, 2)


def signed(x: int, width: int) -> int:
    return x - (1 << width) if x >> (width - 1) & 1 else x


def word(bits, env: dict[int, int]) -> int:
    """Little-endian value of a connection (bit 0 first)."""
    out = 0
    for i, b in enumerate(bits):
        out |= (env[b] if isinstance(b, int) else bitval(b)) << i
    return out


class Netlist:
    """The checked-in Yosys image, evaluated cell by cell."""

    def __init__(self, path: Path) -> None:
        raw = path.read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != JSON_SHA256:
            raise SystemExit(f"JSON sha256 mismatch: {digest}")
        data = json.loads(raw)
        self.mod = next(iter(data["modules"].values()))
        self.cells = list(self.mod["cells"].values())
        census: dict[str, int] = {}
        for c in self.cells:
            census[c["type"]] = census.get(c["type"], 0) + 1
        if census != CELL_CENSUS:
            raise SystemExit(f"cell census mismatch: {census}")
        self.ports = {n: p["bits"] for n, p in self.mod["ports"].items()}
        nets = self.mod["netnames"]
        find = lambda suffix: next(v["bits"] for k, v in nets.items() if k.endswith(suffix))
        self.wptr_bits = find("wptr_wrap_cnt_q")
        self.rptr_bits = find("rptr_wrap_cnt_q")
        self.under_bits = find("under_rst")
        self.storage_bits = find("storage")
        # Registers: Q nets -> (D nets, ARST net, ARST value).
        self.regs: dict[int, dict] = {}
        for c in self.cells:
            if c["type"] not in ("$adff", "$dff"):
                continue
            for i, (q, d) in enumerate(zip(c["connections"]["Q"], c["connections"]["D"])):
                if c["type"] == "$dff":
                    self.regs[q] = {"d": d, "arst": None, "value": 0}
                else:
                    p = c.get("parameters", {})
                    self.regs[q] = {
                        "d": d, "arst": c["connections"]["ARST"][0],
                        "value": (pbits(p["ARST_VALUE"]) >> i) & 1,
                        "polarity": pbits(p["ARST_POLARITY"]),
                    }

    def eval_comb(self, env: dict[int, int]) -> None:
        pending = [c for c in self.cells if c["type"] not in ("$adff", "$dff")]
        changed = True
        while pending and changed:
            changed, rest = False, []
            for c in pending:
                try:
                    self._cell(c, env)
                    changed = True
                except KeyError:
                    rest.append(c)
            pending = rest
        if pending:
            raise SystemExit(f"combinational cycle: {[c['type'] for c in pending]}")

    @staticmethod
    def _cell(c, env: dict[int, int]) -> None:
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
            # Yosys: $shift is a right shift for positive/unsigned B and a
            # left shift for negative B.  $shiftx is the right-shift form used
            # for the indexed part select; bits above A read as zero in the
            # two-state reading (the link proves the offset in range).
            if t == "$shiftx" and (b < 0 or b >= width("A_WIDTH")):
                raise SystemExit(f"$shiftx offset {b} outside [0,{width('A_WIDTH')})")
            if a and pbits(par["A_SIGNED"]) and b >= 0:
                a = signed(a, width("A_WIDTH"))
            res = (a << -b) if b < 0 else (a >> b)
        elif t == "$mux":
            res = word(con["B"], env) if word(con["S"], env) else word(con["A"], env)
        else:
            raise SystemExit(f"unsupported cell {t}")
        res &= mask
        for i, net in enumerate(con["Y"]):
            env[net] = (res >> i) & 1

    def step(self, state, rst_n, wvalid, wdata, rready, clr=0):
        """One clock edge.  `state = (wptr, rptr, under_rst, storage)`."""
        w, r, under, storage = state
        env: dict[int, int] = {}
        for i, net in enumerate(self.wptr_bits):
            env[net] = (w >> i) & 1
        for i, net in enumerate(self.rptr_bits):
            env[net] = (r >> i) & 1
        for i, net in enumerate(self.under_bits):
            env[net] = (under >> i) & 1
        for i, net in enumerate(self.storage_bits):
            env[net] = (storage >> i) & 1
        for name, val in (("rst_ni", rst_n), ("wvalid_i", wvalid),
                          ("rready_i", rready), ("clr_i", clr)):
            env[self.ports[name][0]] = val
        for i, net in enumerate(self.ports["wdata_i"]):
            env[net] = (wdata >> i) & 1
        self.eval_comb(env)
        out = {
            "wready": word(self.ports["wready_o"], env),
            "rvalid": word(self.ports["rvalid_o"], env),
            "rdata": word(self.ports["rdata_o"], env),
            "full": word(self.ports["full_o"], env),
            "depth": word(self.ports["depth_o"], env),
            "err": word(self.ports["err_o"], env),
        }
        nxt: dict[int, int] = {}
        for q, reg in self.regs.items():
            if reg["arst"] is not None:
                fire = env[reg["arst"]] == reg["polarity"]  # polarity 0 = low
                nxt[q] = reg["value"] if fire else env[reg["d"]]
            else:
                nxt[q] = env[reg["d"]]
        nw = sum(nxt[net] << i for i, net in enumerate(self.wptr_bits))
        nr = sum(nxt[net] << i for i, net in enumerate(self.rptr_bits))
        nunder = sum(nxt[net] << i for i, net in enumerate(self.under_bits))
        nstorage = sum(nxt[net] << i for i, net in enumerate(self.storage_bits))
        return out, (nw, nr, nunder, nstorage)


class SourceFifo:
    """`prim_fifo_sync` at Depth=2, Width=8, Pass=0, transcribed from the SV."""

    def __init__(self) -> None:
        self.w, self.r, self.under = 0, 0, 1
        self.mem = [0] * DEPTH

    def full(self) -> int:
        # wptr_wrap_cnt_q == (rptr_wrap_cnt_q ^ {1'b1, ...}): flip the MSB.
        return int(self.w == (self.r ^ 2))

    def empty(self) -> int:
        return int(self.w == self.r)

    def depth(self) -> int:
        # depth_o is `DepthW'(Depth)` / `DepthW'(wptr_o) - DepthW'(rptr_o)` /
        # `DepthW'(Depth) - DepthW'(rptr_o) + DepthW'(wptr_o)` in 2-bit
        # unsigned arithmetic, with the *physical* pointers wptr_o=rptr_o=low
        # bit.  It is not the occupancy off the invariant; on the 12 reachable
        # pairs it is.
        if self.full():
            return DEPTH
        wp, rp = self.w & 1, self.r & 1
        if (self.w >> 1) == (self.r >> 1):
            return (wp - rp) & 3
        return (DEPTH - rp + wp) & 3

    def outputs(self):
        return {
            "wready": (1 - self.full()) & (1 - self.under),
            "rvalid": 1 - self.empty(),
            "rdata": 0 if self.empty() else self.mem[self.r & 1],
            "full": self.full(),
            "depth": self.depth(),
            "err": 0,
        }

    def step(self, rst_n, wvalid, wdata, rready):
        out = self.outputs()
        push = wvalid & out["wready"]
        pop = out["rvalid"] & rready & (1 - self.under)
        if not rst_n:
            self.w, self.r, self.under = 0, 0, 1  # storage holds
        else:
            if push:
                self.mem[self.w & 1] = wdata
                self.w = (self.w + 1) & 3
            if pop:
                self.r = (self.r + 1) & 3
            self.under = 0
        return out


def decode(state):
    """Contract decode: head, tail, count, mem, from the netlist state."""
    w, r, under, storage = state
    head, tail = r & 1, w & 1
    count = 0 if w == r else (2 if w == ((r + 2) & 3) else 1)
    mem = [(storage >> (8 * k)) & 0xFF for k in range(DEPTH)]
    return {"head": head, "tail": tail, "count": count, "mem": mem, "under": under}


def main() -> int:
    c = Checker("opentitan-fifo")
    net = Netlist(JSON_PATH)

    c.equal(len(net.cells), 49, "49 cells")
    c.check(set(net.regs) == set(net.wptr_bits) | set(net.rptr_bits)
            | set(net.under_bits) | set(net.storage_bits),
            "the four state registers are exactly the three wrap counters plus storage")

    # 1. Source transcription vs the netlist, over the whole control space.
    #    The netlist must equal the SV at every state, not only reachable ones;
    #    the invariant is only needed to connect the decode to a queue.
    payloads = (0x00, 0x5A, 0xFF)
    states = list(itertools.product(range(4), range(4), (0, 1)))
    for w, r, under in states:
        for (wvalid, rready), data in itertools.product(
                itertools.product((0, 1), repeat=2), payloads):
            src = SourceFifo()
            src.w, src.r, src.under = w, r, under
            src.mem = [0x11, 0x22]
            want_out = src.outputs()
            want_nxt = src.step(1, wvalid, data, rready)
            storage = 0x22 << 8 | 0x11
            got_out, got_nxt = net.step((w, r, under, storage), 1, wvalid, data, rready)
            tag = f"state=(w{w} r{r} u{under}) in=(v{wvalid} r{rready} d{data:02x})"
            for k in ("wready", "rvalid", "rdata", "full", "depth", "err"):
                c.equal(got_out[k], want_out[k], f"port {k} {tag}")
            c.equal(got_nxt, (src.w, src.r, src.under,
                              (src.mem[1] << 8) | src.mem[0]), f"next state {tag}")

    # 2. Async reset: the pointers and the under_rst flag clear.  The storage
    #    is a `$dff` with no reset (P5/P6 of the contract): the model holds it
    #    by convention, while the RTL can still write it from a live state on
    #    the reset edge.  That branch is outside the claimed trajectory, so the
    #    cross-check only fixes the three `$adff` values here.
    for w, r, under in states:
        _, nxt = net.step((w, r, under, 0x3CA5), 0, 1, 0xEE, 1)
        c.equal((nxt[0], nxt[1], nxt[2]), (0, 0, 1),
                f"reset pointers and under_rst (w{w} r{r} u{under})")

    # 3. Invariant-relative translation: decode == a list queue, and the
    #    generated step is the abstract step on the decoded queue.
    for w, r in itertools.product(range(4), repeat=2):
        if ((w - r) & 3) == 3:
            continue  # w = r + 3 (mod 4): outside the invariant
        for (wvalid, rready), data in itertools.product(
                itertools.product((0, 1), repeat=2), payloads):
            state = (w, r, 0, 0x2211)
            d = decode(state)
            q = [d["mem"][(d["head"] + k) % DEPTH] for k in range(d["count"])]
            c.equal(len(q), d["count"], f"decode count (w{w} r{r})")
            c.equal(d["tail"], (d["head"] + d["count"]) % DEPTH,
                    f"decode tail = head + count (w{w} r{r})")
            out, nxt = net.step(state, 1, wvalid, data, rready)
            # Abstract model: inReady = count < DEPTH, outValid = count > 0.
            exp_ready = int(len(q) < DEPTH)
            exp_valid = int(len(q) > 0)
            c.equal(out["wready"], exp_ready, f"abstract inReady (w{w} r{r} v{wvalid})")
            c.equal(out["rvalid"], exp_valid, f"abstract outValid (w{w} r{r} v{wvalid})")
            c.equal(out["rdata"], q[0] if q else 0, f"abstract outData (w{w} r{r})")
            push = wvalid and len(q) < DEPTH
            pop = rready and bool(q)
            if push:
                q.append(data)
            if pop:
                q.pop(0)
            nd = decode(nxt)
            got_q = [nd["mem"][(nd["head"] + k) % DEPTH] for k in range(nd["count"])]
            tag = f"queue (w{w} r{r} v{wvalid} y{rready} d{data:02x})"
            c.equal(nd["under"], 0, f"under_rst cleared {tag}")
            c.equal(nd["count"], len(q), f"queue length {tag}")
            c.equal(got_q, q, f"queue contents {tag}")

    # 4. Vacuity states from `acceptance.vacuity_content`.
    def state(w, r, m0, m1):
        return (w, r, 0, (m1 << 8) | m0)

    empty = state(0, 0, 0x00, 0x00)
    out, _ = net.step(empty, 1, 0, 0x00, 0)
    c.equal((out["rvalid"], out["rdata"], out["wready"]), (0, 0x00, 1), "empty state")
    full = state(2, 0, 0xAA, 0x55)
    out, _ = net.step(full, 1, 0, 0x00, 0)
    c.equal(decode(full)["count"], 2, "full count")
    c.equal((out["rvalid"], out["rdata"], out["wready"]), (1, 0xAA, 0), "full state")
    out, nxt = net.step(full, 1, 0, 0x00, 1)
    c.equal((decode(nxt)["count"], decode(nxt)["head"]), (1, 1), "full pop")
    one = state(1, 0, 0x11, 0x22)
    out, nxt = net.step(one, 1, 1, 0x3C, 1)
    d = decode(nxt)
    c.equal((out["rdata"], d["count"], d["head"], d["tail"]), (0x11, 1, 1, 0), "both handshakes")
    c.equal(d["mem"], [0x11, 0x3C], "both handshakes write the vacated cell")
    wrap = state(0, 3, 0x11, 0x22)
    c.equal(decode(wrap)["count"], 1, "wrap count")
    out, nxt = net.step(wrap, 1, 0, 0x00, 1)
    c.equal((out["rdata"], decode(nxt)["head"], decode(nxt)["count"]), (0x22, 0, 0), "wrap pop")

    # 5. The invariant counterexamples: the link really is invariant-relative.
    bad = state(3, 0, 0x00, 0x00)
    _, nxt = net.step(bad, 1, 1, 0x3C, 0)
    d = decode(nxt)
    c.equal((decode(bad)["count"], d["count"]), (1, 0),
            "w = r + 3 push decodes the new state as empty (not count 2)")
    under = (0, 0, 1, 0x0000)
    _, nxt = net.step(under, 1, 1, 0x3C, 0)
    c.equal(decode(nxt)["count"], 0, "under_rst blocks the write")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
