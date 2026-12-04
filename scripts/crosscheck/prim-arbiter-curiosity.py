#!/usr/bin/env python3
"""Independent Verifier for `prim-arbiter-curiosity` (issue #50).

A second, from-scratch integer model of the adapted OpenTitan
`prim_arbiter_ppc` at N=4, EnDataPort=0 (18-cell Yosys 0.71 image).  It shares
no code with the Lean link or the emitter: the combinational cones are
re-derived from the RTL (`masked_req`, `arb_req`, `ppc_out`, `winner`, leading
one), and `step` is the registered update with the async reset deasserted.

It checks the contract's headline over the reachable masks x all 16 requests
x both ready values, the five concrete vacuity states, and the killing
witnesses of the three frozen mutants.  The final stdout line is the standard
JSON report (`scripts/crosscheck/README.md`).
"""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent.parent
IMAGE = ROOT / "research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json"
SHA256 = "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
CENSUS = {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
          "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1}
N = 4
FULL = (1 << N) - 1
REACHABLE = {0b0000, 0b1000, 0b1100, 0b1110, 0b1111}


def popcount(x: int) -> int:
    return bin(x).count("1")


def arb_req(mask: int, req: int) -> int:
    """Masked requests win; an all-zero mask lets the raw request through."""
    masked = mask & req
    return masked if masked else req


def ppc_out(req: int) -> int:
    """Prefix OR: ppc[i] = OR_{j<=i} req[j]."""
    return sum(1 << i for i in range(N) if req & ((1 << (i + 1)) - 1))


def winner(p: int) -> int:
    """A one-hot mark of the lowest asserted prefix-OR bit."""
    return p ^ ((p << 1) & FULL)


def onehot0(x: int) -> bool:
    return popcount(x) <= 1


def idx_of(w: int) -> int:
    """Leading-one index (the lowest asserted request)."""
    for i in range(N - 1, -1, -1):
        if w & (1 << i):
            return i
    return 0


def out(mask: int, req: int, ready: bool) -> tuple[int, int, bool]:
    w = winner(ppc_out(arb_req(mask, req)))
    return (w if ready else 0, idx_of(w), req != 0)


def step(mask: int, req: int, ready: bool) -> int:
    """Registered mask update with `rst_ni = 1`."""
    p = ppc_out(arb_req(mask, req))
    if req != 0 and ready:
        return (p << 1) & FULL
    if req != 0 and not ready:
        return p
    return mask


def top_closed(m: int) -> bool:
    """Every asserted bit is followed by an asserted bit (a suffix of ones)."""
    return all((not (m & (1 << i))) or bool(m & (1 << (i + 1))) for i in range(N - 1))


def reach() -> set[int]:
    seen = {0}
    frontier = [0]
    while frontier:
        m = frontier.pop()
        for req in range(1 << N):
            for ready in (False, True):
                t = step(m, req, ready)
                if t not in seen:
                    seen.add(t)
                    frontier.append(t)
    return seen


def main() -> int:
    c = Checker("prim-arbiter-curiosity")

    # 0. The pinned image itself (18 cells, exact census).
    raw = IMAGE.read_bytes()
    c.equal(hashlib.sha256(raw).hexdigest(), SHA256, "JSON sha256")
    data = json.loads(raw.decode("utf-8"))
    module = data["modules"]["prim_arbiter_ppc"]
    census: dict[str, int] = {}
    for cell in module["cells"].values():
        census[cell["type"]] = census.get(cell["type"], 0) + 1
    c.equal(census, CENSUS, "18-cell census")
    c.equal(module["ports"]["data_o"]["bits"], ["1"] * 32,
            "data_o is the all-ones constant")

    # 1. Reachable mask set and the shape of the invariant.
    r = reach()
    c.equal(r, REACHABLE, "reachable masks from reset")
    for m in range(1 << N):
        c.equal(top_closed(m), m in REACHABLE,
                f"top-closed mask {m:04b} iff reachable")

    # 2. Headline over reachable masks x all requests x both ready values.
    for m in sorted(r):
        for req in range(1 << N):
            for ready in (False, True):
                gnt, ix, valid = out(m, req, ready)
                nm = step(m, req, ready)
                c.check(onehot0(gnt), f"gnt onehot0 m={m:04b} req={req:04b} ready={ready}")
                c.equal(valid, req != 0, f"valid m={m:04b} req={req:04b}")
                c.check(top_closed(nm), f"mask top step m={m:04b} req={req:04b} ready={ready}")
                if req != 0 and ready:
                    c.equal(gnt, 1 << ix,
                            f"idx names grant m={m:04b} req={req:04b}")
                    c.check(bool(gnt & req), f"grant implies req m={m:04b} req={req:04b}")
                if req != 0 and not ready:
                    c.equal(idx_of(winner(ppc_out(arb_req(nm, req)))),
                            idx_of(winner(ppc_out(arb_req(m, req)))),
                            f"backpressure idx lock m={m:04b} req={req:04b}")

    # 3. The five frozen vacuity states.
    c.equal((out(0, 0, True)[2], out(0, 0, True)[0], step(0, 0, True), top_closed(0)),
            (False, 0, 0, True), "(1) post-reset")
    # Contract clarification (Stage 3): the frozen prose for items (2)/(3)
    # quotes mask'=0110 / 0011.  The pinned RTL computes ppc_out as the
    # *inclusive* prefix OR, so req=0011 gives ppc_out=1111 and mask'=1110.
    # The emitter's 56,320 cell-level bit checks confirm this; the frozen
    # theorem statements are unaffected, only the two example numbers are.
    c.equal((arb_req(0b1000, 0b0011), ppc_out(0b0011),
             out(0b1000, 0b0011, True)[0],
             out(0b1000, 0b0011, True)[1], step(0b1000, 0b0011, True)),
            (0b0011, 0b1111, 0b0001, 0, 0b1110),
            "(2) normal grant; ppc_out=1111, mask'=1110")
    c.equal((out(0b1000, 0b0011, False)[0], step(0b1000, 0b0011, False)),
            (0, 0b1111), "(3) backpressure holds the whole ppc_out")
    locked = step(0b1000, 0b0011, False)
    c.equal(out(locked, 0b0011, True)[1], 0,
            "(3) releasing req=0011 still grants requester 0")
    c.equal(step(0, 0b1111, True), 0b1110,
            "(4) req=1111 gives popcount-3 mask")
    c.check(popcount(step(0, 0b1111, True)) == 3, "(4) mask onehot0 is false")
    c.check(not top_closed(0b0001) and 0b0001 not in r,
            "(5) mask=0001 is neither top-closed nor reachable")

    # 4. Killing witnesses for the three frozen mutants (a mutant must differ
    #    from the baseline at the exact point where a frozen theorem applies).
    wrap = ((ppc_out(arb_req(0, 0b1000)) << 1) & FULL) | (ppc_out(arb_req(0, 0b1000)) >> 3)
    c.equal((step(0, 0b1000, True), wrap),
            (0, 0b0001), "mut_mask_wrap witness values")
    c.check(not top_closed(wrap), "mut_mask_wrap killed by mask_top_step")
    drop = (ppc_out(arb_req(0, 0b0011)) << 1) & FULL
    c.equal((step(0, 0b0011, False), drop), (0b1111, 0b1110),
            "mut_lock_dropped state values")
    c.equal(idx_of(winner(ppc_out(arb_req(0b1111, 0b0011)))),
            0, "correct index after release")
    c.equal(idx_of(winner(ppc_out(arb_req(0b1110, 0b0011)))),
            1, "mutant index after release")
    c.check(idx_of(winner(ppc_out(arb_req(drop, 0b0011)))) !=
            idx_of(winner(ppc_out(arb_req(step(0, 0b0011, False), 0b0011)))),
            "mut_lock_dropped killed by backpressure lock")
    gnt, ix0, _ = out(0, 0b0011, True)
    # The frozen witness says MSB idx = 1; for ppc_out=1111 the MSB is bit 3.
    # The mutant is still killed: gnt has no bit 3.
    msb = (ppc_out(arb_req(0, 0b0011))).bit_length() - 1
    c.equal((gnt, ix0, msb), (0b0001, 0, 3),
            "mut_idx_gnt_mismatch witness values")
    c.check(not (gnt & (1 << msb)), "mut_idx_gnt_mismatch killed by idx-gnt agreement")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
