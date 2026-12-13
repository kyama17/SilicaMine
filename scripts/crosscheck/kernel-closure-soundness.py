#!/usr/bin/env python3
"""Independent cross-check for `kernel-closure-soundness` (issue #74).

A second, pure-Python implementation of the numeric content of the contract,
written from `contract.json` and `blueprint.md` rather than from the Lean
proof.  It re-implements the three concrete circuits over cycles 0..10 with
`fractions.Fraction`, checks `DeadlineWitnessUnique`, `CostRefines` and
`HasGapWitness` directly, verifies F1/F2 at the D = 3 and D = 1 witnesses, and
runs the two mandated sabotage variants (flipped gap inequality, collapsed
deadline window) which MUST be detected.  Stdlib only; no Lean import.

The final line is emitted by ``Checker.finish()`` and carries the additive,
report-only ``discrepancy_class`` field.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

CYCLES = range(0, 11)


# --- independent sample streams ------------------------------------------------
STREAMS = (
    (lambda t: False),
    (lambda t: t % 2 == 0),
    (lambda t: True),
)

# --- the three concrete circuits, transcribed from the contract ---------------
def const_one(inp, t):
    """State init 0, next s _ = s, out s = s + 1  =>  observation 1 everywhere."""
    return Fraction(1)


def step_to_one(inp, t):
    """State init 0, next _ _ = 1, out s = s  =>  0 at cycle 0, 1 thereafter."""
    return Fraction(0) if t == 0 else Fraction(1)


def pulse(inp, t):
    """Non-constant window-unique witness: 1 on cycles 0..3, 0 from cycle 4."""
    return Fraction(1) if t < 4 else Fraction(0)


# --- contract predicates, re-implemented exactly ------------------------------
def obs(value):
    return value  # obs = id in every concrete witness


def eval_at(circuit, inp, t):
    return obs(circuit(inp, t))


def cost_refines(circuit, D, evt, goal):
    for inp in STREAMS:
        for t in CYCLES:
            if not evt(inp, t):
                continue
            if not any(eval_at(circuit, inp, t + k) == goal(inp, t)
                       for k in range(D + 1)):
                return False
    return True


def has_gap(evt, goal, goalp, delta, strict=True):
    """HasGapWitness; `strict=False` is the flipped (sabotage) inequality."""
    for inp in STREAMS:
        for t in CYCLES:
            if not evt(inp, t):
                continue
            magnitude = abs(goalp(inp, t) - goal(inp, t))
            if magnitude > delta if strict else magnitude >= delta:
                return True
    return False


def deadline_unique(circuit, D, evt, collapse=False):
    """DeadlineWitnessUnique; `collapse=True` is the D -> 0 sabotage."""
    hi = 0 if collapse else D
    for inp in STREAMS:
        for t in CYCLES:
            if not evt(inp, t):
                continue
            values = {eval_at(circuit, inp, t + k) for k in range(hi + 1)}
            if len(values) > 1:
                return False
    return True


def ambiguous(circuit, D, evt):
    """Both refinements hold while a zero-tolerance gap witness exists."""
    return (cost_refines(circuit, D, evt, goal0)
            and cost_refines(circuit, D, evt, goal1)
            and has_gap(evt, goal0, goal1, Fraction(0)))


def evtB(inp, t):
    return True


def evt0(inp, t):
    return t == 0


def goal0(inp, t):
    return Fraction(0)


def goal1(inp, t):
    return Fraction(1)


def f1_holds(circuit, D, evt, delta):
    """The F1 refutation, checked numerically rather than assumed."""
    return (deadline_unique(circuit, D, evt)
            and cost_refines(circuit, D, evt, goal1)
            and has_gap(evt, goal0, goal1, delta)
            and not cost_refines(circuit, D, evt, goal0))


def main() -> int:
    c = Checker("kernel-closure-soundness",
                ["deadline_witness_ambiguity", "gap_strictness"])

    # --- 1. D = 3 constant observation: window uniqueness at k = 0..3 ---------
    for t in CYCLES:
        for k in range(4):
            c.equal(eval_at(const_one, STREAMS[0], t + k), Fraction(1),
                    f"constOne obs at t={t} k={k}")
    c.check(deadline_unique(const_one, 3, evtB), "D=3 constOne window unique")

    # --- 2. gap magnitude and F1 at D = 3 -------------------------------------
    magnitude = abs(goal1(STREAMS[0], 7) - goal0(STREAMS[0], 7))
    c.equal(magnitude, Fraction(1), "gap magnitude = 1 at t=7")
    c.lt(Fraction(1, 2), magnitude, "gap 1/2 < 1")
    c.check(has_gap(evtB, goal0, goal1, Fraction(1, 2)), "gap witness (> 1/2)")
    c.check(not cost_refines(const_one, 3, evtB, goal0),
            "golden refinement fails at constOne")
    c.check(f1_holds(const_one, 3, evtB, Fraction(1, 2)), "F1 at constOne D=3")

    # --- 3. F2 at D = 3: CostRefines ↔ no zero-tolerance gap -------------------
    golden = cost_refines(const_one, 3, evtB, goal0)
    zero_gap = has_gap(evtB, goal0, goal1, Fraction(0))
    c.equal(golden, not zero_gap, "F2 iff at constOne D=3")
    c.check((not golden) and zero_gap, "F2 sides both false, non-vacuous")

    # --- 4. D = 1 window ambiguity: the uniqueness hypothesis is necessary ----
    c.equal(eval_at(step_to_one, STREAMS[0], 0), Fraction(0), "step obs at t=0")
    c.equal(eval_at(step_to_one, STREAMS[0], 1), Fraction(1), "step obs at t=1")
    c.check(ambiguous(step_to_one, 1, evt0), "D=1 ambiguity: both refine + gap")
    c.check(not deadline_unique(step_to_one, 1, evt0), "D=1 window NOT unique")
    # F2's iff fails on step_to_one exactly because huniq is absent.
    step_golden = cost_refines(step_to_one, 1, evt0, goal0)
    step_zero_gap = has_gap(evt0, goal0, goal1, Fraction(0))
    c.check(step_golden and step_zero_gap,
            "F2 without huniq would be false at step D=1")
    c.check(step_golden != (not step_zero_gap), "F2 iff fails without huniq")

    # --- 5. non-constant window-unique witness (K1 defusal) ---------------------
    c.check(eval_at(pulse, STREAMS[0], 0) != eval_at(pulse, STREAMS[0], 4),
            "pulse observation is non-constant")
    c.check(deadline_unique(pulse, 3, evt0), "pulse D=3 window unique")
    c.check(f1_holds(pulse, 3, evt0, Fraction(1, 2)), "F1 at pulse D=3")
    c.equal(cost_refines(pulse, 3, evt0, goal0),
            not has_gap(evt0, goal0, goal1, Fraction(0)),
            "F2 iff at pulse D=3")

    # --- 6. sabotage A: flip the gap inequality from > to >= ------------------
    strict_at_one = has_gap(evtB, goal0, goal1, Fraction(1), strict=True)
    flipped_at_one = has_gap(evtB, goal0, goal1, Fraction(1), strict=False)
    c.check((not strict_at_one) and flipped_at_one,
            "sabotage gap >= detected at equality")
    # The flipped predicate would wrongly trigger F1 on step_to_one at D=1.
    c.check(has_gap(evt0, goal0, goal1, Fraction(1), strict=False)
            and not has_gap(evt0, goal0, goal1, Fraction(1), strict=True),
            "sabotage gap >= would refute a surviving mutant")

    # --- 7. sabotage B: collapse the D=1 window to a single cycle -------------
    c.check(deadline_unique(step_to_one, 1, evt0)
            == False, "real D=1 window is not unique")  # noqa: E712
    c.check(deadline_unique(step_to_one, 1, evt0, collapse=True),
            "collapsed window is trivially unique")
    c.check(ambiguous(step_to_one, 1, evt0), "ambiguity present at D=1")
    c.check(not ambiguous(step_to_one, 0, evt0),
            "sabotage collapsed window destroys the ambiguity")

    # --- 8. exact-arithmetic sanity over the whole cycle range -----------------
    for t in CYCLES:
        c.equal(eval_at(step_to_one, STREAMS[1], t),
                Fraction(0) if t == 0 else Fraction(1),
                f"step obs at t={t}")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
