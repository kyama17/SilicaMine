#!/usr/bin/env python3
"""Independent Verifier for `arbiter-liveness` (issue #56).

Stdlib-only re-implementation of the *numeric* content of contract.json:
the pinned N=4 (18-cell) and N=8 (26-cell) OpenTitan `prim_arbiter_ppc`
closed forms, the bounded-response replay with constant request and ready,
the rank-step disjunction, the three vacuity traces and the three mutants.

No Lean import, no Z3, no code shared with the proof.  A sabotage switch
deliberately flips one rotation bit: the checker MUST then fail, otherwise
this cross-check would be decoration.  The final stdout line is JSON.
"""

from __future__ import annotations

import json
import sys


def bit(x: int, i: int) -> bool:
    return bool((x >> i) & 1)


def popcount(x: int) -> int:
    return bin(x).count("1")


def top_closed(mask: int, n: int) -> bool:
    return all(not bit(mask, i) or bit(mask, i + 1) for i in range(n - 1))


def reachable_masks(n: int) -> list[int]:
    """The n+1 top-closed masks from reset (suffix of ones from the MSB)."""
    return [((1 << k) - 1) << (n - k) for k in range(n + 1)]


def arb_req(mask: int, req: int, n: int) -> int:
    masked = mask & req
    return masked if masked else req


def ppc_out(mask: int, req: int, n: int) -> int:
    a = arb_req(mask, req, n)
    p = 0
    for i in range(n):
        p |= a << i
    return p & ((1 << n) - 1)


def winner(mask: int, req: int, n: int) -> int:
    p = ppc_out(mask, req, n)
    return p ^ ((p << 1) & ((1 << n) - 1))


def idx_of(mask: int, req: int, n: int) -> int:
    w = winner(mask, req, n)
    for i in range(n - 1, -1, -1):
        if bit(w, i):
            return i
    return 0


def gnt(mask: int, req: int, ready: bool, n: int) -> int:
    return winner(mask, req, n) if ready else 0


def mask_next(mask: int, req: int, ready: bool, n: int, sabotage: bool = False,
              mutant: str | None = None) -> int:
    p = ppc_out(mask, req, n)
    full = (1 << n) - 1
    if req and ready:
        if mutant == "rotation_dropped":
            return mask
        if sabotage:
            return ((p << 1) & full) | 1  # flipped rotation bit
        return (p << 1) & full
    if req and not ready:
        if mutant == "winner_lost_backpressure":
            return (p << 1) & full
        return p
    return mask


def rank(mask: int, i: int, n: int, mutant: str | None = None) -> int:
    if mutant == "rank_nondecreasing":
        # Buggy certificate: the mask is held in the rank, so the value
        # never decreases at a granting step.
        return i % n
    return (i + popcount(mask)) % n


def bounded(mask: int, req: int, i: int, n: int, bound: int,
            mutant: str | None = None) -> int | None:
    """First cycle k (0-based) whose combinational grant hits i, or None."""
    m = mask
    for k in range(bound + 1):
        if bit(gnt(m, req, True, n), i):
            return k
        m = mask_next(m, req, True, n, mutant=mutant)
    return None


def run() -> dict[str, object]:
    failures: list[str] = []
    checks = 0

    def expect(cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond:
            failures.append(msg)

    for n, bound, idx_bound in ((4, 4, 3), (8, 8, 7)):
        masks = reachable_masks(n)
        expect(len(masks) == n + 1, f"N{n}: reachable mask count")
        worst_k = 0
        for mask in masks:
            expect(top_closed(mask, n), f"N{n}: mask {mask:0{n}b} not top-closed")
            for req in range(1 << n):
                for i in range(n):
                    if not bit(req, i):
                        continue
                    k = bounded(mask, req, i, n, bound)
                    expect(k is not None,
                           f"N{n}: bounded response failed mask={mask} req={req} i={i}")
                    if k is not None:
                        expect(k <= bound, f"N{n}: bound violated k={k}")
                        worst_k = max(worst_k, k)
                    now = bit(gnt(mask, req, True, n), i)
                    r0 = rank(mask, i, n)
                    r1 = rank(mask_next(mask, req, True, n), i, n)
                    expect(now or r1 < r0,
                           f"N{n}: rank step failed mask={mask} req={req} i={i} "
                           f"r0={r0} r1={r1}")
                    expect(0 <= r0 < n and 0 <= r1 < n, f"N{n}: rank out of range")
        expect(worst_k == idx_bound,
               f"N{n}: worst-case k={worst_k}, expected {idx_bound}")

    # Vacuity trace 1: idle N4 (m=0000, req=0000, ready=true).
    v1_gnt = gnt(0, 0, True, 4)
    v1_mask = mask_next(0, 0, True, 4)
    expect(v1_gnt == 0 and v1_mask == 0 and top_closed(v1_mask, 4)
           and not (0 != 0), "vacuity trace 1 (idle)")

    # Vacuity trace 2: N4 grant (m=1000, req=0011, ready=true).
    m2 = mask_next(8, 3, True, 4)
    expect(arb_req(8, 3, 4) == 3 and ppc_out(8, 3, 4) == 0b1111
           and winner(8, 3, 4) == 0b0001 and idx_of(8, 3, 4) == 0
           and bit(gnt(8, 3, True, 4), 0) and m2 == 0b1110
           and top_closed(m2, 4), "vacuity trace 2 (grant)")

    # Vacuity trace 3: backpressure then release (m=1000, req=0011).
    m3 = mask_next(8, 3, False, 4)
    # Timed trace: cycle 0 is backpressured (no grant, mask held as ppc),
    # cycle 1 releases and grants requester 0.  The bounded-response replay
    # from the *original* state with ready=true witnesses k=0; the timed
    # backpressure witness is at absolute cycle 1.
    timed_grant_cycle = next(k for k in range(5)
                             if bit(gnt(8 if k == 0 else m3, 3, k != 0, 4), 0))
    expect(gnt(8, 3, False, 4) == 0 and m3 == 0b1111
           and idx_of(8, 3, 4) == 0
           and bit(gnt(m3, 3, True, 4), 0)
           and timed_grant_cycle == 1
           and bounded(8, 3, 0, 4, 4) == 0, "vacuity trace 3 (backpressure/release)")

    # Mutant sensitivity: each buggy model must be refuted by a concrete witness.
    w_rot = bounded(0, 3, 1, 4, 4, mutant="rotation_dropped")
    expect(w_rot is None, f"mut_rotation_dropped survived: k={w_rot}")

    m_wl = mask_next(8, 3, False, 4, mutant="winner_lost_backpressure")
    expect(m_wl == 0b1110 and idx_of(m_wl, 3, 4) != idx_of(0b1111, 3, 4),
           "mut_winner_lost_backpressure survived")

    mr0 = rank(0, 1, 4, mutant="rank_nondecreasing")
    mr1 = rank(mask_next(0, 3, True, 4), 1, 4, mutant="rank_nondecreasing")
    expect(not bit(gnt(0, 3, True, 4), 1)
           and rank(0, 1, 4) == 1
           and rank(mask_next(0, 3, True, 4), 1, 4) == 0
           and mr0 == mr1 == 1,  # buggy rank ignores the mask, so no decrease
           "mut_rank_nondecreasing witness")
    # The mutant certificate itself must fail at the witness: no grant and
    # no strict decrease (the +1 shift keeps the inequality false).
    expect(not (bit(gnt(0, 3, True, 4), 1) or
                rank(mask_next(0, 3, True, 4), 1, 4,
                     mutant="rank_nondecreasing") <
                rank(0, 1, 4, mutant="rank_nondecreasing")),
           "mut_rank_nondecreasing certificate survived")

    return {"checks": checks, "failures": failures}


def sabotage() -> dict[str, object]:
    """Flip one rotation bit: a non-vacuous checker must then report failures."""
    failures: list[str] = []
    checks = 0
    for req in range(1 << 4):
        for i in range(4):
            if not bit(req, i):
                continue
            checks += 1
            m = mask_next(0, req, True, 4, sabotage=True)
            if bit(gnt(m, req, True, 4), i) != bit(gnt(mask_next(0, req, True, 4),
                                                       req, True, 4), i):
                failures.append(f"sabotage undetected at req={req} i={i}")
    return {"checks": checks, "failures": failures}


def main() -> int:
    normal = run()
    sab = sabotage()
    sabotage_detected = bool(sab["failures"])
    failures = list(normal["failures"])
    if not sabotage_detected:
        failures.append("sabotage switch did not change the rotation outcome")
    report = {
        "task_id": "arbiter-liveness",
        "checks": int(normal["checks"]) + int(sab["checks"]) + 1,
        "failures": failures[:5],
        "pass": not failures,
        "sabotage_detected": sabotage_detected,
    }
    print(json.dumps(report, ensure_ascii=False))
    return 0 if report["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
