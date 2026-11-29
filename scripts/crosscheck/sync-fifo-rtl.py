#!/usr/bin/env python3
"""Independent cross-check for `sync-fifo-rtl`.

Contract (`research/tasks/sync-fifo-rtl/contract.json`, `acceptance.crosscheck`):

    exact-integer Python model of the comparison wrap and count update versus a
    list queue for N in {0,1,2,3,4,7}, randomized inputs; checks
    abs(rtl) == queue and inv on every cycle.

The model below is transcribed from `rtl/sync_fifo.sv`, not from
`SilicaMine/Spec/RtlSyncFifo.lean`: `in_ready = count < DEPTH` and
`out_valid = count != 0` are combinational, so a cycle that pops does **not**
free a slot for a push in the same cycle.  The reference behaviour is a Python
list queue; the RTL side tracks `head`/`tail`/`count`/`mem` and must agree at
every cycle, including the invariant `tail = (head + count) % DEPTH`.
"""

from __future__ import annotations

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402


def clog2(x: int) -> int:
    """`$clog2` for x >= 1: smallest k with x <= 2^k."""
    return 0 if x <= 1 else (x - 1).bit_length()


class RtlFifo:
    """`rtl/sync_fifo.sv` at the cycle level, 1-bit data."""

    def __init__(self, depth: int) -> None:
        self.D = depth
        self.head = 0
        self.tail = 0
        self.count = 0
        self.mem = [0] * depth

    def inv(self) -> bool:
        return (0 <= self.head < self.D and 0 <= self.tail < self.D
                and 0 <= self.count <= self.D
                and self.tail == (self.head + self.count) % self.D)

    def in_ready(self) -> bool:
        return self.count < self.D

    def out_valid(self) -> bool:
        return self.count != 0

    def step(self, valid: int, data: int, ready: int) -> None:
        push = valid and self.in_ready()
        pop = ready and self.out_valid()
        if push:
            self.mem[self.tail] = data
            self.tail = 0 if self.tail == self.D - 1 else self.tail + 1
        if pop:
            self.head = 0 if self.head == self.D - 1 else self.head + 1
        self.count += (1 if push else 0) - (1 if pop else 0)

    def abs(self) -> list[int]:
        """The queue contents seen from `head`, length `count`."""
        return [self.mem[(self.head + k) % self.D] for k in range(self.count)]

    def out_data(self):
        return self.mem[self.head] if self.count else None


def wrap(p: int, D: int) -> int:
    """The RTL comparison wrap: `ptr == D-1 ? 0 : ptr+1`."""
    return 0 if p == D - 1 else p + 1


def main() -> int:
    c = Checker("sync-fifo-rtl")

    # 1. Comparison wrap = wrap modulo D, for all small D (the frozen lemma).
    for D in range(1, 17):
        for p in range(D):
            c.equal(wrap(p, D), (p + 1) % D, f"wrap D={D} p={p}")

    # 2. Width lemmas the contract relies on.
    for D in range(1, 65):
        c.check(D - 1 < 2 ** max(1, clog2(D)), f"D-1 < 2^max 1 (clog2 D) D={D}")
        c.check(D < 2 ** clog2(D + 1), f"D < 2^clog2(D+1) D={D}")

    # 3. Exhaustive short runs for N in {0,1,2,3}: every input sequence of
    #    length 4 over (valid, data, ready) in {0,1}^3, compared with a list.
    for N in (0, 1, 2, 3):
        D = N + 1
        for seq in itertools.product(itertools.product((0, 1), repeat=3), repeat=4):
            rtl = RtlFifo(D)
            q: list[int] = []
            c.check(rtl.abs() == q, f"init abs N={N}")
            for t, (valid, data, ready) in enumerate(seq):
                expect_ready = int(len(q) < D)
                expect_valid = int(bool(q))
                c.equal(int(rtl.in_ready()), expect_ready,
                        f"in_ready N={N} t={t} seq={seq}")
                c.equal(int(rtl.out_valid()), expect_valid,
                        f"out_valid N={N} t={t} seq={seq}")
                push = valid and len(q) < D
                pop = ready and bool(q)
                if pop:
                    q.pop(0)
                if push:
                    q.append(data)
                rtl.step(valid, data, ready)
                c.check(rtl.inv(), f"inv N={N} t={t} state={seq}")
                c.check(rtl.abs() == q, f"abs N={N} t={t} seq={seq}")
                c.equal(rtl.out_data(), q[0] if q else None,
                        f"out_data N={N} t={t} seq={seq}")

    # 4. Longer deterministic pseudo-random runs for N in {4, 7} (D = 5, 8).
    for N in (4, 7):
        D = N + 1
        rtl = RtlFifo(D)
        q: list[int] = []
        seed = 12345 + N
        for t in range(4000):
            seed = (1103515245 * seed + 12345) % (2 ** 31)
            valid, data, ready = (seed >> 5) & 1, (seed >> 7) & 1, (seed >> 11) & 1
            push = valid and len(q) < D
            pop = ready and bool(q)
            if pop:
                q.pop(0)
            if push:
                q.append(data)
            rtl.step(valid, data, ready)
            if not rtl.inv():
                c.check(False, f"inv N={N} t={t}")
                break
            if rtl.abs() != q:
                c.check(False, f"abs N={N} t={t}")
                break
            if rtl.out_data() != (q[0] if q else None):
                c.check(False, f"out_data N={N} t={t}")
                break
        else:
            c.check(True, f"random run N={N} 4000 cycles")

    # 5. The two non-claims are checked as facts about the model: a full FIFO
    #    does not accept a beat even when a pop is signalled in the same cycle.
    rtl = RtlFifo(2)
    rtl.step(1, 1, 0)
    rtl.step(1, 0, 0)
    c.equal(rtl.count, 2, "full after two pushes")
    c.equal(int(rtl.in_ready()), 0, "in_ready low when full")
    rtl.step(1, 1, 1)          # push requested, pop also requested
    c.equal(rtl.abs(), [0], "full + ready: push is dropped, pop still happens")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
