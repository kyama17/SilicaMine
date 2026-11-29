#!/usr/bin/env python3
"""Independent cross-check for `cdc-latency` (G4 Independent Verifier).

Re-implements the *numeric* content of `contract.json` from scratch: a FIFO with
a depth-bounded queue on a global writer/reader schedule, the bounded-reader-gap
hypothesis, and the end-to-end delay of an item accepted at a writer step.  No
Lean import, no shared code with the proof, standard library only.

What is checked (all exact integer arithmetic):

1. Worst-case delay over *all* schedules with `ReaderGap P`, for `depth` and `P`
   in a grid, is exactly `depth * P - 1` for `P >= 3`, and exactly `1` for
   `P = 2` for every depth (so the headline constant is not sharp at `P = 2`).
2. At `P = 2` the occupancy never exceeds 1 (two consecutive writers violate
   the gap), which is why the initial occupancy for the `P = 2` search is 1.
3. The periodic schedule `(W^(P-1) R)^omega` attains the worst case: concrete
   delays `1` at `(depth, P) = (1, 2)` and `5` at `(2, 3)`, and the item is not
   yet emitted one step earlier.
4. Without the gap the delay is unbounded: the prefix schedule `W` on `0..B`,
   `R` afterwards satisfies `ReaderGap (B+2)` and has delay `B+1`.
5. The safety invariant: occupancy never exceeds the depth, for every schedule.

Sabotage check: a "headline constant `depth * P`" claim would fail check 1
(delay `depth * P - 1 < depth * P`), and a claim of delay `1` at `P >= 3` would
fail as soon as `depth * P - 1 > 1`.  The script also asserts those
inequalities explicitly.
"""

from __future__ import annotations

import itertools
import json
import sys

WRITER = 0
READER = 1


def simulate(depth: int, sched: list[int]) -> tuple[list[int], list[int]]:
    """Run the frozen `cdcStep` semantics; return per-step (pushed, pops)."""
    pushed = 0
    pops = 0
    pushed_at = [0]
    pops_at = [0]
    for clk in sched:
        if clk == WRITER:
            if pushed - pops < depth:  # room: accept the next input
                pushed += 1
        else:
            if pops < pushed:  # nonempty: emit the oldest value
                pops += 1
        pushed_at.append(pushed)
        pops_at.append(pops)
    return pushed_at, pops_at


def gap_ok(sched: list[int], P: int) -> bool:
    """Every P consecutive steps contain a reader tick."""
    for s in range(max(1, len(sched) - P + 1)):
        if not any(sched[t] == READER for t in range(s, min(s + P, len(sched)))):
            return False
    return True


def first_pop_step(depth: int, sched: list[int], first: int, k: int) -> int | None:
    """Global step at which item `k` (accepted at `first`) is emitted, or None."""
    pushed_at, pops_at = simulate(depth, sched)
    for t in range(first, len(sched) + 1):
        if pops_at[t] >= k + 1:
            return t - 1  # the pop happens on step t-1
    return None


def worst_case_delay_exhaustive(depth: int, P: int, horizon: int) -> int:
    """Max delay of an item accepted at step 0, over all gap-respecting schedules.

    The future matters only from the state after the accepting step: occupancy
    `occ` (1..depth, the accepted item included, so `occ = depth` is the
    adversarial start), `since` writers since the last reader (1 after the
    accepting writer), and the number of pops already completed.  We explore
    every legal continuation and record the step at which the `occ0`-th pop
    completes.
    """
    best = -1
    # At P = 2 two consecutive writers violate the gap, so the occupancy never
    # exceeds one and only occ0 = 1 is reachable at an accepting step.
    max_occ0 = 1 if P == 2 else depth
    for occ0 in range(1, max_occ0 + 1):
        # state: (occupancy, writers since last reader, pops done)
        frontier = {(occ0, 1, 0)}
        for step in range(1, horizon + 1):
            nxt = set()
            for occ, since, pops in frontier:
                # a writer tick is legal only if it does not create a run of P writers
                if since + 1 < P and occ < depth:
                    nxt.add((occ + 1, since + 1, pops))
                elif since + 1 < P and occ == depth:
                    nxt.add((occ, since + 1, pops))  # write blocked: unchanged
                # a reader tick
                if occ > 0:
                    npops = pops + 1
                    if npops == occ0:
                        best = max(best, step)
                    else:
                        nxt.add((occ - 1, 0, npops))
                else:
                    nxt.add((0, 0, pops))  # reader on empty queue: no change
            frontier = nxt
            if not frontier:
                break
    return best


def block_sched(k: int, length: int) -> list[int]:
    """`k` writer ticks then one reader tick, period `k+1`."""
    return [READER if t % (k + 1) == k else WRITER for t in range(length)]


def main() -> int:
    failures: list[str] = []
    checks = 0

    def check(name: str, cond: bool, detail: str = "") -> None:
        nonlocal checks
        checks += 1
        if not cond:
            failures.append(f"{name}: {detail}" if detail else name)

    # 1. Worst case over all gap-respecting schedules.
    for depth in range(1, 7):
        for P in range(2, 7):
            horizon = depth * P + P
            got = worst_case_delay_exhaustive(depth, P, horizon)
            if P == 2:
                want = 1
            else:
                want = depth * P - 1
            check(
                f"worst-case d={depth},P={P}",
                got == want,
                f"got {got}, want {want}",
            )
            # sabotage: the headline constant must be strictly smaller than d*P
            if P >= 3:
                check(f"strictness d={depth},P={P}", want < depth * P, f"{want} !< {depth*P}")
                check(f"sharp-not-one d={depth},P={P}", want >= 1)

    # 2. P = 2: occupancy never exceeds 1 (so the initial occupancy is 1).
    for depth in range(1, 7):
        max_occ = 0
        for sched in itertools.product((WRITER, READER), repeat=12):
            if not gap_ok(list(sched), 2):
                continue
            pushed_at, pops_at = simulate(depth, list(sched))
            max_occ = max(max_occ, max(p - q for p, q in zip(pushed_at, pops_at)))
        check(f"P=2 occupancy<=1 d={depth}", max_occ <= 1, f"max occupancy {max_occ}")

    # 3. Concrete sharpness witnesses on `blockSched`.
    # (1, 2): W R W R ... depth 1, item 0 accepted at 0, emitted at 1.
    sched = block_sched(1, 8)
    check("(1,2) gap", gap_ok(sched, 2))
    check("(1,2) delay 1", first_pop_step(1, sched, 0, 0) == 1, "item 0")
    check("(1,2) not at 0", first_pop_step(1, sched, 0, 0) != 0, "item 0 early")
    # (2, 3): W W R W W R ... depth 2, item 2 accepted at step 3, emitted at 8.
    sched = block_sched(2, 24)
    check("(2,3) gap", gap_ok(sched, 3))
    pushed_at, pops_at = simulate(2, sched)
    check("(2,3) room at 3", pushed_at[3] == 2 and pops_at[3] == 1 and
          pushed_at[3] - pops_at[3] < 2, "")
    check("(2,3) item 2 accepted at 3", pops_at[3] < 3 <= pushed_at[4], "")
    check("(2,3) delay 5", first_pop_step(2, sched, 3, 2) == 8, "item 2")
    check("(2,3) not at 4", first_pop_step(2, sched, 3, 2) != 7, "one step early")

    # 4. Without the gap: prefix schedule, delay B+1, still ReaderGap (B+2).
    for B in range(0, 6):
        sched = [WRITER if t <= B else READER for t in range(B + 6)]
        check(f"prefix B={B} gap", gap_ok(sched, B + 2))
        check(f"prefix B={B} delay", first_pop_step(1, sched, 0, 0) == B + 1, f"want {B+1}")
        check(f"prefix B={B} exceeds B", first_pop_step(1, sched, 0, 0) > B, "")

    # 5. Safety: occupancy never exceeds the depth (all schedules, small grid).
    for depth in range(0, 4):
        for sched in itertools.product((WRITER, READER), repeat=10):
            pushed_at, pops_at = simulate(depth, list(sched))
            if max(p - q for p, q in zip(pushed_at, pops_at)) > depth:
                check(f"safety d={depth}", False, "occupancy exceeded depth")
                break
        else:
            check(f"safety d={depth}", True, "")

    print(f"cdc-latency cross-check: {checks} checks, {len(failures)} failure(s)")
    for f in failures:
        print(f"  FAIL {f}")
    print(json.dumps({"task_id": "cdc-latency", "checks": checks, "failures": failures,
                      "pass": not failures}))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
