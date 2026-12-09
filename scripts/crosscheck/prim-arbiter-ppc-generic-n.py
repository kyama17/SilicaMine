#!/usr/bin/env python3
"""Independent Verifier for `prim-arbiter-ppc-generic-n` (issue #66).

Stdlib-only re-implementation of the *numeric* content of contract.json:
the generic prefix-OR / winner / rank closed forms over `Fin N`, checked at
N in {1,2,3,4,5,8}.  It checks

  * the closed form of `ppcMaskTop` (suffix-of-ones masks),
  * `ppcMaskTop_step` for every top-closed mask, request and ready value,
  * the disjunctive `ppcRank_step` (gnt_i OR rank' < rank),
  * the Fin (N+1) bounded response for every continuously asserted i,
  * the four contract vacuity traces,
  * the three contract mutants (each claim must be false), and
  * a sabotage switch flipping one prefix-OR bit, which MUST break the
    checker (a cross-check that cannot fail is decoration).

No Lean import, no Z3, no code shared with the proof.  The final stdout line
is the JSON report described in scripts/crosscheck/README.md.
"""

from __future__ import annotations

import json
import sys

WIDTHS = (1, 2, 3, 4, 5, 8)
TASK_ID = "prim-arbiter-ppc-generic-n"


def bit(x: int, i: int) -> bool:
    """getLsbD: out-of-range indices read as false."""
    return bool((x >> i) & 1)


def popcount(x: int) -> int:
    return bin(x).count("1")


def full(n: int) -> int:
    return (1 << n) - 1


def top_closed(m: int, n: int) -> bool:
    """m[i] -> m[i+1] for i : Fin (n-1)."""
    return all(not bit(m, i) or bit(m, i + 1) for i in range(n - 1))


def reachable_masks(n: int) -> list[int]:
    """The n+1 top-closed masks: suffix of ones ending at the top bit."""
    return [((1 << k) - 1) << (n - k) for k in range(n + 1)]


def arb_req(mask: int, req: int) -> int:
    masked = mask & req
    return masked if masked else req


def ppc_prefix(a: int, n: int, sabotage: bool = False) -> int:
    """Inclusive little-endian prefix OR, with an optional one-bit sabotor."""
    p = 0
    run = False
    for i in range(n):
        run = run or bit(a, i)
        if run:
            p |= 1 << i
    if sabotage and n >= 1:
        p ^= 1  # flip the least significant prefix-OR bit
    return p & full(n)


def winner(a: int, n: int, sabotage: bool = False) -> int:
    p = ppc_prefix(a, n, sabotage)
    return p ^ ((p << 1) & full(n))


def gnt(mask: int, req: int, n: int, sabotage: bool = False) -> int:
    return winner(arb_req(mask, req), n, sabotage)


def mask_next(mask: int, req: int, ready: bool, n: int,
              sabotage: bool = False) -> int:
    p = ppc_prefix(arb_req(mask, req), n, sabotage)
    if req and ready:
        return (p << 1) & full(n)
    if req and not ready:
        return p
    return mask


def rank(mask: int, i: int, n: int) -> int:
    return (i + popcount(mask)) % n


def bounded(mask: int, req: int, i: int, n: int,
            sabotage: bool = False) -> int | None:
    """First cycle k in 0..N whose combinational grant hits i, or None."""
    m = mask
    for k in range(n + 1):
        if bit(gnt(m, req, n, sabotage), i):
            return k
        m = mask_next(m, req, True, n, sabotage)
    return None


def run(sabotage: bool = False) -> dict[str, object]:
    failures: list[str] = []
    checks = 0

    def expect(cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond and len(failures) < 40:
            failures.append(msg)

    for n in WIDTHS:
        masks = reachable_masks(n)
        expect(len(masks) == n + 1, f"N{n}: reachable mask count {len(masks)}")
        expect(len(set(masks)) == n + 1, f"N{n}: reachable masks not distinct")
        for m in range(1 << n):
            expect(top_closed(m, n) == (m in masks),
                   f"N{n}: top-closed closed form disagrees at {m:0{n}b}")

        worst_k = 0
        for mask in masks:
            for req in range(1 << n):
                a = arb_req(mask, req)
                for ready in (True, False):
                    mnext = mask_next(mask, req, ready, n, sabotage)
                    expect(top_closed(mnext, n),
                           f"N{n}: ppcMaskTop_step mask={mask:0{n}b} "
                           f"req={req:0{n}b} ready={ready} -> {mnext:0{n}b}")
                for i in range(n):
                    if not bit(req, i):
                        continue  # hi hypothesis of ppcRank_step
                    now = bit(gnt(mask, req, n, sabotage), i)
                    r0 = rank(mask, i, n)
                    r1 = rank(mask_next(mask, req, True, n, sabotage), i, n)
                    expect(now or r1 < r0,
                           f"N{n}: rank step mask={mask:0{n}b} req={req:0{n}b} "
                           f"i={i} r0={r0} r1={r1}")
                    expect(0 <= r0 < n and 0 <= r1 < n,
                           f"N{n}: rank out of range at i={i}")
                    k = bounded(mask, req, i, n, sabotage)
                    expect(k is not None and k <= n,
                           f"N{n}: bounded response mask={mask:0{n}b} "
                           f"req={req:0{n}b} i={i} k={k}")
                    if k is not None:
                        worst_k = max(worst_k, k)
        # The slowest requester needs k = n-1 from the fully open mask;
        # every grant still occurs within the Fin (N+1) bound k <= N.
        expect(worst_k <= n,
               f"N{n}: worst bounded-response cycle {worst_k} > {n}")

    # Trace 1: N=1 trivial -- both masks top-closed and step preserves it.
    for m in (0, 1):
        for req in (0, 1):
            for ready in (True, False):
                expect(top_closed(mask_next(m, req, ready, 1), 1),
                       f"trace1 N=1 m={m} req={req} ready={ready}")

    # Trace 2: N=3 non-power-of-two -- 110 top-closed, 010 not, step keeps it.
    expect(top_closed(0b110, 3) and not top_closed(0b010, 3),
           "trace2 N=3 top-closed classification")
    expect(mask_next(0b110, 0b010, True, 3) == 0b100
           and top_closed(mask_next(0b110, 0b010, True, 3), 3),
           "trace2 N=3 ppcStep keeps ppcMaskTop")

    # Trace 3: N=4 bridge / ready cases.
    expect(arb_req(0b1000, 0b0011) == 0b0011
           and ppc_prefix(0b0011, 4) == 0b1111
           and winner(0b0011, 4) == 0b0001
           and bit(gnt(0b1000, 0b0011, 4), 0),
           "trace3 N=4 grant decode")
    expect(mask_next(0b1000, 0b0011, True, 4) == 0b1110
           and top_closed(mask_next(0b1000, 0b0011, True, 4), 4),
           "trace3 N=4 ready step")
    expect(mask_next(0b1000, 0b0011, False, 4) == 0b1111
           and top_closed(mask_next(0b1000, 0b0011, False, 4), 4),
           "trace3 N=4 backpressure hold")

    # Trace 4: N=8 granting cycle refutes the bare rank '<'.
    m8, r8 = 0b10000000, 0b00000011
    expect(bit(gnt(m8, r8, 8), 0), "trace4 N=8 gnt_0")
    r_before = rank(m8, 0, 8)
    r_after = rank(mask_next(m8, r8, True, 8), 0, 8)
    expect(r_before == 1 and r_after == 7 and not r_after < r_before,
           f"trace4 N=8 rank {r_before}->{r_after}: bare '<' must be false")

    # Mutant 1: prefix-OR dropped -> rotated req alone breaks top-closedness.
    mut1 = (0b0010 << 1) & full(4)  # req <<< 1 = 0100
    expect(mut1 == 0b0100 and not top_closed(mut1, 4)
           and top_closed(mask_next(0b1000, 0b0010, True, 4), 4),
           "mut_prefix_or_dropped survived at N=4 req=0010")

    # Mutant 2: off-by-one top-closed invariant (m[i] -> m[i+2]).
    def top_closed_mut(m: int, n: int) -> bool:
        return all(not bit(m, i) or bit(m, i + 2) for i in range(n - 1))

    expect(top_closed(0b110, 3) and not top_closed_mut(0b110, 3),
           "mut_top_closed_off_by_one survived at N=3 mask=110")

    # Mutant 3: bare rank '<' with the gnt_i disjunct removed.
    expect(bit(gnt(m8, r8, 8), 0) and not (r_after < r_before),
           "mut_rank_bare_lt survived at N=8 i=0")

    return {"checks": checks, "failures": failures}


def sabotage() -> dict[str, object]:
    """Flip one prefix-OR bit; a non-vacuous checker must then fail."""
    return run(sabotage=True)


def main() -> int:
    normal = run()
    sab = sabotage()
    sabotage_detected = bool(sab["failures"])
    failures = list(normal["failures"])
    if not sabotage_detected:
        failures.append("sabotage switch did not break the prefix-OR model")
    report = {
        "task_id": TASK_ID,
        "checks": int(normal["checks"]) + int(sab["checks"]) + 1,
        "failures": failures[:5],
        "pass": not failures,
        "sabotage_detected": sabotage_detected,
    }
    print(json.dumps(report, ensure_ascii=False))
    return 0 if report["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
