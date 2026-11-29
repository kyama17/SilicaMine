#!/usr/bin/env python3
"""Independent cross-check for `top2-mask`.

Contract (`research/tasks/top2-mask/contract.json`): for `w : Fin 4 -> R` with
`|w 3| <= |w 2| <= |w 1| <= |w 0|` and `M` a two-element set of pruned
coordinates,

    pruneError w M = sum_{i in M} w i^2

    (i)   pruneError w M >= w 2^2 + w 3^2                 (optimal value)
    (ii)  M = {2, 3} attains it; not uniquely when there are ties
    (iii) equality <=> every dropped magnitude <= every retained magnitude
    (iv)  w 2^2 + w 3^2 <= 2 * w 2^2, sharp when |w 2| = |w 3|
    plus the exchange lemma (strict improvement when a strictly larger
    magnitude replaces a smaller one) and the ties-up quantisation
    counterexample: round(3/2) = 2, round(-(3/2)) = -1.

Exact `Fraction` arithmetic, all six masks enumerated, rounding re-implemented
as `floor (x + 1/2)` (ties toward +infinity) from the contract text.
"""

from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

MASK_PAIRS = [frozenset(p) for p in itertools.combinations(range(4), 2)]


def prune_error(w: tuple[Fraction, ...], M: frozenset[int]) -> Fraction:
    return sum((w[i] ** 2 for i in M), Fraction(0))


def ordered(w) -> bool:
    return abs(w[3]) <= abs(w[2]) <= abs(w[1]) <= abs(w[0])


def separator(w, M: frozenset[int]) -> bool:
    return all(abs(w[i]) <= abs(w[j])
               for i in M for j in range(4) if j not in M)


def round_half_up(x: Fraction) -> int:
    """`roundToInt`: ties toward +infinity, i.e. `floor (x + 1/2)`."""
    return math.floor(x + Fraction(1, 2))


def quantize(step: Fraction, x: Fraction) -> Fraction:
    return step * round_half_up(x / step)


SAMPLES = [
    (Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
    (Fraction(4), Fraction(2), Fraction(2), Fraction(1)),
    (Fraction(-3), Fraction(2), Fraction(-2), Fraction(1)),
    (Fraction(5), Fraction(5), Fraction(0), Fraction(0)),
    (Fraction(1), Fraction(1), Fraction(1), Fraction(1, 2)),
    (Fraction(5, 2), Fraction(5, 2), Fraction(7, 3), Fraction(1, 7)),
    (Fraction(2), Fraction(3, 2), Fraction(3, 2), Fraction(0)),
]


def main() -> int:
    c = Checker("top2-mask")

    for w in SAMPLES:
        c.check(ordered(w), f"sample is ordered: {w}")
        opt = w[2] ** 2 + w[3] ** 2
        values = {M: prune_error(w, M) for M in MASK_PAIRS}

        # (i) optimal value lower-bounds every two-element pruning
        for M, v in values.items():
            c.le(opt, v, f"(i) {tuple(sorted(M))} w={w}")

        # (ii) attained at {2, 3}
        c.equal(values[frozenset({2, 3})], opt, f"(ii) attained w={w}")

        # (iii) equality <=> offset case separator
        for M, v in values.items():
            c.equal(v == opt, separator(w, M),
                    f"(iii) iff {tuple(sorted(M))} w={w}")

        # (iv) at most twice the third-largest squared magnitude
        c.le(opt, 2 * w[2] ** 2, f"(iv) two-thirds w={w}")

        # exchange lemma
        for M in MASK_PAIRS:
            for i in M:
                for j in range(4):
                    if i == j or abs(w[i]) >= abs(w[j]):
                        continue
                    lhs = prune_error(w, M)
                    # the contract's literal right-hand side: prune M \ {i}
                    # plus a *separate* w j^2 term (double counted if j in M)
                    rhs = prune_error(w, M - {i}) + w[j] ** 2
                    c.lt(lhs, rhs, f"exchange i={i} j={j} w={w}")

    # (ii) not unique: all four magnitudes equal => all six prunings optimal
    flat = (Fraction(1), Fraction(1), Fraction(1), Fraction(1))
    c.equal(len({prune_error(flat, M) for M in MASK_PAIRS}), 1,
            "all magnitudes equal: six-way tie")
    c.equal(prune_error(flat, frozenset({0, 1})),
            prune_error(flat, frozenset({2, 3})), "argmin not unique")

    # (iv) sharp: |w 2| = |w 3| gives equality
    sharp = (Fraction(3), Fraction(1), Fraction(5, 2), Fraction(5, 2))
    c.equal(prune_error(sharp, frozenset({2, 3})), 2 * sharp[2] ** 2,
            "(iv) sharp when |w2| = |w3|")

    # ties-up rounding and the quantisation non-commutation counterexample
    c.equal(round_half_up(Fraction(3, 2)), 2, "round(3/2) = 2")
    c.equal(round_half_up(Fraction(-3, 2)), -1, "round(-3/2) = -1")
    c.equal(quantize(Fraction(1), Fraction(3, 2)), 2, "quantize(3/2) = 2")
    c.equal(quantize(Fraction(1), Fraction(-3, 2)), -1, "quantize(-3/2) = -1")

    w = (Fraction(2), Fraction(3, 2), Fraction(-3, 2), Fraction(0))
    c.check(ordered(w), "counterexample is ordered")
    opt = w[2] ** 2 + w[3] ** 2
    keep_01 = frozenset({2, 3})       # drop the two smallest magnitudes
    keep_02 = frozenset({1, 3})       # tie at |3/2|: also optimal before rounding
    c.equal(prune_error(w, keep_01), opt, "pre-quantisation: {0,1} optimal")
    c.equal(prune_error(w, keep_02), opt, "pre-quantisation: {0,2} optimal")

    q = tuple(quantize(Fraction(1), x) for x in w)
    after_01 = sum((q[i] ** 2 for i in keep_01), Fraction(0))
    after_02 = sum((q[i] ** 2 for i in keep_02), Fraction(0))
    c.equal(after_01, Fraction(1), "post-quantisation dropped mass of {2,3}")
    c.equal(after_02, Fraction(4), "post-quantisation dropped mass of {1,3}")
    c.check(after_01 != after_02,
            "quantisation does not preserve the pre-quantisation tie")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
