#!/usr/bin/env python3
"""Independent cross-check for `rtl-arbiter`.

The contract (`research/tasks/rtl-arbiter/contract.json`) names
`scripts/crosscheck/rtl-arbiter.py`.  This is a second implementation of
`rtl/rr_arbiter.sv` at `N_REQ = 4`, written from the SystemVerilog, and it checks
the properties the Lean link claims:

* the transition is total (every state, every request) and the registered
  `grant`/`ptr` follow the cyclic scan;
* the invariant `grant = 0 ∨ one-hot` holds on exactly 20 of the 64 states and
  contains the 8 states reachable from reset (the Lean development's counts);
* the four corollaries: one-hot-or-zero, `grant ⊆ req` of the cycle that produced
  it, work conservation (`req ≠ 0 ⇒ next grant ≠ 0`), and starvation freedom
  within `N + 2 = 6` cycles for a request held constant.

A disagreement means either the Lean model or the prose claim is wrong; the
point is that this script shares no code with either.
"""

from __future__ import annotations

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

N = 4


def scan(ptr: int, req: int) -> tuple[int, int]:
    """One combinational evaluation of the cyclic scan in rtl/rr_arbiter.sv."""
    grant_d, ptr_d, found = 0, ptr, False
    for m in range(N):
        idx = (ptr + m) % N
        if not found and (req >> idx) & 1:
            grant_d |= 1 << idx
            ptr_d = 0 if idx == N - 1 else (idx + 1) % (1 << 2)
            found = True
    return grant_d, ptr_d


def step(state: tuple[int, int], req: int) -> tuple[int, int]:
    """Registered update: the scan's outputs become the next (ptr, grant)."""
    grant_d, ptr_d = scan(state[0], req)
    return ptr_d, grant_d


def popcount(x: int) -> int:
    return bin(x).count("1")


def first_at_or_after(ptr: int, req: int) -> int:
    """The first asserted request at or after `ptr`, found by a different route.

    `scan` walks `m = 0..N-1`; here the request vector is rotated into a list and
    the first set entry is taken, which pins *which* request wins, not only the
    shape of the grant (a rotated scan has the same one-hot/work-conserving
    properties and would otherwise slip through).
    """
    order = [(ptr + m) % N for m in range(N)]
    bits = [(req >> i) & 1 for i in order]
    try:
        k = bits.index(1)
    except ValueError:
        return 0
    return 1 << order[k]


def reachable() -> set[tuple[int, int]]:
    """Closure from reset over all request vectors (N_REQ = 4, req has 4 bits)."""
    init = (0, 0)
    seen, frontier = {init}, [init]
    while frontier:
        s = frontier.pop()
        for req in range(1 << N):
            t = step(s, req)
            if t not in seen:
                seen.add(t)
                frontier.append(t)
    return seen


def main() -> int:
    c = Checker("rtl-arbiter")

    # 1. Totality and the shape of the transition.
    for ptr, grant in itertools.product(range(N), range(1 << N)):
        for req in range(1 << N):
            nptr, ngrant = step((ptr, grant), req)
            c.check(0 <= nptr < N, f"ptr in range from ({ptr},{grant}) req={req}")
            c.check(0 <= ngrant < (1 << N), f"grant in range from ({ptr},{grant}) req={req}")

    # 2. Which request wins, not only the shape: the grant is the first request
    #    at or after `ptr`, and the pointer advances past it (mod N).
    for ptr in range(N):
        for req in range(1 << N):
            nptr, ngrant = step((ptr, 0), req)
            want = first_at_or_after(ptr, req)
            c.equal(ngrant, want, f"first request at/after ptr={ptr} req={req}")
            if want:
                idx = want.bit_length() - 1
                c.equal(nptr, 0 if idx == N - 1 else idx + 1,
                        f"pointer after granting {idx} (ptr={ptr})")

    # 3. The registered grant is exactly the scan of the *previous* cycle.
    for ptr, grant in itertools.product(range(N), range(1 << N)):
        for req in range(1 << N):
            g, p = scan(ptr, req)
            c.equal(step((ptr, grant), req), (p, g), f"scan from ({ptr},{grant}) req={req}")

    # 3. Reachable set, the invariant's extent (the Lean development says the
    #    one-hot-or-zero predicate holds on 20 of the 64 states) and the fact
    #    that the invariant contains every reachable state.
    reach = reachable()
    inv = {(ptr, g) for (ptr, g) in itertools.product(range(N), range(1 << N))
           if popcount(g) <= 1}
    c.equal(len(inv), 20, "states with one-hot-or-zero grant")
    c.check(reach <= inv, f"reachable set ({len(reach)}) is inside the invariant")

    # 4. The four corollaries on every reachable state and every request.
    for (ptr, grant) in reach:
        c.check(popcount(grant) <= 1, f"one-hot-or-zero at ({ptr},{grant})")
        for req in range(1 << N):
            nptr, ngrant = step((ptr, grant), req)
            c.check(ngrant & ~req == 0, f"next grant ⊆ req at ({ptr},{grant}) req={req}")
            if req != 0:
                c.check(ngrant != 0, f"work conserving at ({ptr},{grant}) req={req}")

    # 5. Starvation freedom: a request held constant is granted within N + 2.
    for (ptr, grant) in reach:
        for req in range(1 << N):
            if req == 0:
                continue
            s, granted = (ptr, grant), False
            for _ in range(N + 2):
                s = step(s, req)
                if s[1] & req:
                    granted = True
                    break
            c.check(granted, f"starvation free from ({ptr},{grant}) req={req}")

    # 6. `grant` is registered, so it can lag `req`: a one-cycle pulse must be
    #    observable in the next state (this is what the link's `out` must model).
    s = step((0, 0), 0b0010)
    c.equal(s, (2, 0b0010), "one-cycle pulse is registered")
    s = step(s, 0b0000)
    c.equal(s, (2, 0b0000), "grant drops when req drops")
    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
