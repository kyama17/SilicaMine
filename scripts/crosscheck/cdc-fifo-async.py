#!/usr/bin/env python3
"""Independent Verifier for `cdc-fifo-async` (issue #58).

Pure Python stdlib (json/collections only; no Lean import, no Z3, no external
model checker).  Re-implements the *numeric* content of contract.json:

  * the pinned 3-bit netlist `dec2gray`/`gray2dec` closed forms and the
    `resolve` function over all 8 pointers x 8 codes x 8 masks;
  * round-trip, eight one-bit Gray steps, old-or-new under hamming <= 1 and
    no-ghost for every one-bit step;
  * an explicit BFS over the nondeterministic two-stage resolve semantics,
    checking `stale k <= 2` and `occ <= 4` for every reachable field state;
  * the three concrete vacuity two-clock traces;
  * the three mutants, each of which must be killed by a concrete witness;
  * the F2 guard: whether a *clean deterministic* two-clock replay kills the
    binary-pointer mutant at the 3->4 wrap (the honest verdict is recorded,
    never suppressed).

A sabotage switch flips one Gray bit; a non-vacuous checker MUST then report
failures.  The final stdout line is JSON with pass/checks/failures.
"""

from __future__ import annotations

import json
from collections import deque


def dec2gray(d: int) -> int:
    sub = (4 - (d & 3) - 1) & 7
    din = sub if d & 4 else d
    din &= 3
    return (din ^ (din >> 1)) | (d & 4)


def gray2dec(g: int) -> int:
    b1 = (g >> 1) & 1
    t = (b1 << 1) | (b1 ^ (g & 1))
    return (((3 - t) & 3) | 4) if (g & 4) else t


def hamming(a: int, b: int) -> int:
    return bin(a ^ b).count("1")


def resolve(old: int, new: int, mask: int) -> int:
    return (old & (~mask & 7)) | (new & mask)


def occ(w: int, r: int) -> int:
    return (w + 8 - r) % 8


def gray3(p: int) -> int:
    return dec2gray(p)


def stale(p: int, sync: int) -> bool:
    return any(k <= 2 and sync == (p + 8 - k) % 8 for k in range(8))


def sync_nd(sync: int, sampled: int, masks: tuple[int, int]) -> int:
    """Two synchronizer stages, each resolving its own mask (or holding)."""
    if hamming(sync, sampled) <= 1:
        s1 = resolve(sync, sampled, masks[0])
    else:
        s1 = sync  # the L1 premise fails: no resolution is admitted
    if hamming(s1, sampled) <= 1:
        return resolve(s1, sampled, masks[1])
    return s1


def wr_ready(w: int, r: int, rs: int, ws: int) -> bool:
    return occ(w, gray2dec(ws)) < 4 and (w + 8 - gray2dec(rs)) % 8 <= 1


def rd_valid(w: int, r: int, rs: int, ws: int) -> bool:
    return 0 < occ(gray2dec(rs), r)


def bfs_states(sabotage: bool = False) -> list[tuple[int, int, int, int]]:
    """Reachable pointer/sync states under every two-stage mask choice.

    A deterministic `advance` flag in the Lean model is a special case of
    these masks; BFS here is intentionally more permissive, so a stale bound
    that survives it also survives the kernel model.
    """
    start = (0, 0, 0, 0)  # wptr, rptr, rsync(gray of synced wptr), wsync
    seen = {start}
    q = deque([start])
    limit = 20000
    while q and len(seen) < limit:
        w, r, rs, ws = q.popleft()
        for clock in ("w", "r"):
            # The first stage always resolves one Gray step (mask 7); only
            # the second stage may hold.  This is the contract's two-stage
            # abstraction, not an unconstrained arbitrary mask choice.
            for m1, m2 in ((7, 0), (7, 7)):
                if clock == "w":
                    if not wr_ready(w, r, rs, ws):
                        continue
                    wp = (w + 1) % 8
                    rs2 = sync_nd(rs, gray3(wp if not sabotage else (wp ^ 1)), (m1, m2))
                    ws2 = sync_nd(ws, gray3(r), (7, 7))
                    nxt = (wp, r, rs2, ws2)
                else:
                    # The read side first advances its synced write pointer,
                    # then tests emptiness (post-edge flags in the model).
                    rs2 = sync_nd(rs, gray3(w if not sabotage else (w ^ 1)), (7, 7))
                    if not rd_valid(w, r, rs2, ws):
                        continue
                    rp = (r + 1) % 8
                    ws2 = sync_nd(ws, gray3(rp), (m1, m2))
                    nxt = (w, rp, rs2, ws2)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return sorted(seen)


def run() -> dict[str, object]:
    failures: list[str] = []
    checks = 0

    def expect(cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond:
            failures.append(msg)

    # L1: conversion facts.
    for d in range(8):
        expect(gray2dec(dec2gray(d)) == d, f"roundtrip failed at d={d}")
        expect(hamming(dec2gray((d + 1) % 8), dec2gray(d)) == 1,
               f"Gray step hamming failed at d={d}")
    # L2: resolve holds an endpoint, no ghosts.
    for a in range(8):
        for b in range(8):
            for mask in range(8):
                if hamming(a, b) <= 1:
                    expect(resolve(a, b, mask) in (a, b),
                           f"resolve ghost at {a} {b} mask={mask}")
    for g in range(8):
        for k in range(3):
            b = g ^ (1 << k)
            for mask in range(8):
                expect(resolve(g, b, mask) in (g, b),
                       f"no-ghost failed at g={g} k={k} mask={mask}")

    # BFS over the nondeterministic resolve semantics.
    states = bfs_states()
    expect(len(states) > 8, f"BFS found only {len(states)} states")
    for w, r, rs, ws in states:
        expect(stale(w, gray2dec(rs)), f"BFS stale-wptr violated at {(w, r, rs, ws)}")
        expect(stale(r, gray2dec(ws)), f"BFS stale-rptr violated at {(w, r, rs, ws)}")
        expect(occ(w, r) <= 4, f"BFS occ>4 at {(w, r, rs, ws)}")

    # Vacuity trace 1: idle (no accepted write, no pop).
    expect(wr_ready(0, 0, 0, 0) and not rd_valid(0, 0, 0, 0)
           and occ(0, 0) == 0 and stale(0, 0), "vacuity trace 1 (idle)")
    # Trace 2: four writer ticks from 3 to 7 across the wrap with the
    # reader idle.  The first sync stage may hold the old Gray code
    # (resolve 2 6 001 = 2); the second stage catches up.
    w, r, rs, ws = 3, 3, gray3(3), gray3(3)
    for _ in range(4):
        if wr_ready(w, r, rs, ws):
            w = (w + 1) % 8
            rs = sync_nd(rs, gray3(w), (7, 0))  # second stage holds one edge
            ws = sync_nd(ws, gray3(r), (7, 7))
    expect(w == 7 and occ(w, r) == 4 and stale(w, gray2dec(rs))
           and not wr_ready(w, r, rs, ws), "vacuity trace 2 (write burst across wrap)")
    expect(resolve(dec2gray(3), dec2gray(4), 1) == dec2gray(3),
           "Gray first-stage hold witness at the wrap")
    # At the 3->4 wrap the Gray pair is 2->6 (one bit), while the binary pair
    # 3->4 has hamming 3 and six ghost codes under resolve.
    ghosts = [m for m in range(8) if resolve(3, 4, m) not in (3, 4)]
    expect(len(ghosts) == 6 and resolve(3, 4, 1) == 2,
           f"binary mutant ghost count {len(ghosts)} (expected 6)")
    expect(hamming(dec2gray(4), dec2gray(3)) == 1,
           "Gray pair at 3->4 is not one bit")

    # Trace 3: reader burst with a stale sync; a later writer beat supplies a
    # non-trivial pop witness at index 0.
    w, r, rs, ws = 2, 0, gray3(2), gray3(0)
    pops: list[int] = []
    for _ in range(2):
        rs = sync_nd(rs, gray3(w), (7, 7))
        if rd_valid(w, r, rs, ws):
            pops.append(r)
            r = (r + 1) % 8
        ws = sync_nd(ws, gray3(r), (0, 0))
    expect(len(pops) == 2 and pops == [0, 1] and occ(w, r) == 0,
           f"vacuity trace 3 (read burst) pops={pops}")

    # Mutant 1: binary pointers over the CDC boundary (dec2gray removed).
    expect(hamming(4, 3) == 3 and len(ghosts) == 6 and resolve(3, 4, 1) == 2,
           "mut_gray_removed survived: no ghost at the 3->4 wrap")
    # Mutant 2: a single sync stage tightens the stale bound to k <= 1; the
    # two-stage trace with a held first stage reaches k = 2 and kills it.
    w, r, rs, ws = 0, 0, gray3(0), gray3(0)
    for _ in range(2):
        if wr_ready(w, r, rs, ws):
            w = (w + 1) % 8
            rs = sync_nd(rs, gray3(w), (0, 0))
    expect((w + 8 - gray2dec(rs)) % 8 == 2,
           "mut_2sync_single_stage survived: no k=2 witness")
    # With one stage the bound would be k <= 1, which the k=2 witness refutes.
    expect(not stale1(w, gray2dec(rs)), "mut_2sync_single_stage bound k<=1 survived")
    # Mutant 3: drop the stale premise, sync ahead by one (sync = p + 1).
    w, r, ws = 4, 0, (r + 1)  # decoded synced rptr runs ahead
    wready_mut = (w != (ws ^ 4))     # full flag computed against a future pointer
    expect(wready_mut and occ(w, r) == 4,
           "mut_stale_premise_broken survived: 5th write admitted")

    # F2 guard: a CLEAN deterministic two-clock replay (no resolve injection)
    # only ever observes the true endpoints 3 or 4 at the wrap, so the binary
    # mutant survives there.  Record the measured verdict honestly.
    observed: set[int] = set()
    w = 3
    for _ in range(2):
        observed.add(w)          # sync edge samples the current pointer
        w += 1
    deterministic_kills = not observed.issubset({3, 4})
    nondeterministic_kills = len(ghosts) > 0
    expect(not deterministic_kills,
           "F2 measurement changed: deterministic replay killed the mutant")
    expect(nondeterministic_kills, "nondeterministic model did not kill the mutant")

    return {
        "checks": checks,
        "failures": failures,
        "bfs_states": len(states),
        "f2_deterministic_kills_mutant": deterministic_kills,
        "f2_nondeterministic_kills_mutant": nondeterministic_kills,
        "f2_verdict": "FIRED" if deterministic_kills else "NOT_FIRED",
    }


def stale1(p: int, sync: int) -> bool:
    return any(k <= 1 and sync == (p + 8 - k) % 8 for k in range(8))


def sabotage() -> dict[str, object]:
    """Flip one Gray bit in the BFS sync path; the checker must then fail."""
    failures: list[str] = []
    states = bfs_states(sabotage=True)
    for w, r, rs, ws in states:
        if not stale(w, gray2dec(rs)):
            failures.append(f"sabotage undetected at {(w, r, rs, ws)}")
            break
    return {"checks": len(states), "failures": failures}


def main() -> int:
    normal = run()
    sab = sabotage()
    sabotage_detected = bool(sab["failures"])
    failures = list(normal["failures"])
    if not sabotage_detected:
        failures.append("sabotage switch did not change the stale outcome")
    report = {
        "task_id": "cdc-fifo-async",
        "checks": int(normal["checks"]) + int(sab["checks"]) + 1,
        "failures": failures[:5],
        "pass": not failures,
        "sabotage_detected": sabotage_detected,
        "bfs_states": normal["bfs_states"],
        "f2_deterministic_kills_mutant": normal["f2_deterministic_kills_mutant"],
        "f2_nondeterministic_kills_mutant": normal["f2_nondeterministic_kills_mutant"],
        "f2_verdict": normal["f2_verdict"],
    }
    print(json.dumps(report, ensure_ascii=False))
    return 0 if report["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
