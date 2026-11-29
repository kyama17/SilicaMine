#!/usr/bin/env python3
"""Independent cross-check for `softmax-l1`.

Contract (`research/tasks/softmax-l1/contract.json`):

    softmax x i = exp (x i) / sum_j exp (x j)
    sum_i |softmax (x + δ) i - softmax x i| <= max_i |δ i|
    and the constant 1 is sharp: the n = 2 family x = (-r/2, r/2),
    δ = (r, -r) has ratio -> 1 as r -> 0+.

This is a second implementation of that claim with `decimal` at 60 digits.  It
does not import Lean and it does not look at `SoftmaxSensitivity.lean`; the
sharpness family is re-derived here from the logistic closed form.

Tolerance: the bound is checked with 1e-40 slack, which is ~18 orders of
magnitude above the 60-digit rounding error of the sums used below, so a
violation is real and not a rounding artefact.
"""

from __future__ import annotations

import sys
from decimal import Decimal, getcontext
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

getcontext().prec = 60

TOL = Decimal("1e-40")
LADDER = [Decimal(1) / Decimal(10) ** n for n in range(0, 9)]


def exp(x: Decimal) -> Decimal:
    return x.exp()


def softmax(xs: list[Decimal]) -> list[Decimal]:
    ex = [exp(x) for x in xs]
    total = sum(ex, Decimal(0))
    return [e / total for e in ex]


def l1(v: list[Decimal]) -> Decimal:
    return sum((abs(c) for c in v), Decimal(0))


def linf(v: list[Decimal]) -> Decimal:
    return max(abs(c) for c in v)


def lcg(seed: int, n: int) -> list[Decimal]:
    """Deterministic small integers in [-n, n] -- reproducible, no `random`."""
    out = []
    s = seed
    for _ in range(n):
        s = (1103515245 * s + 12345) % (2 ** 31)
        out.append(Decimal((s % (2 * n + 1)) - n))
    return out


def main() -> int:
    c = Checker("softmax-l1")

    # 1. The headline inequality on deterministic grids, n = 1..5.
    for seed in range(1, 5):
        for n in range(1, 6):
            x = lcg(seed * 7 + n, n)
            d = lcg(seed * 13 + n, n)
            p = softmax(x)
            q = softmax([a + b for a, b in zip(x, d)])
            diff = l1([a - b for a, b in zip(q, p)])
            c.le(diff, linf(d) + TOL, f"headline seed={seed} n={n}")

    # 2. Translation invariance: softmax (x + c) = softmax x, so the LHS is 0
    #    for a common shift while the RHS is |c|.
    x = [Decimal("0.5"), Decimal("-1.25"), Decimal(2)]
    q = softmax([v + Decimal(3) for v in x])
    p = softmax(x)
    c.le(l1([a - b for a, b in zip(q, p)]), TOL, "translation invariance LHS")

    # 3. The n = 2 extremal family: with x = (0, r), δ = (r, -r),
    #    l1 = sigma r - sigma (-r) doubled = 2 tanh (r/2), and |δ|_inf = r.
    for r in LADDER:
        p = softmax([Decimal(0), r])
        q = softmax([r, Decimal(0)])
        diff = l1([a - b for a, b in zip(q, p)])
        c.le(diff, r + TOL, f"family bound r={r}")
        # closed form 2 tanh (r/2) = 2 (e^r - 1) / (e^r + 1)
        closed = 2 * (exp(r) - 1) / (exp(r) + 1)
        c.le(abs(diff - closed), TOL, f"family closed form r={r}")

    # 4. Sharpness: the ratio tends to 1, so no constant c < 1 is admissible.
    ratios = []
    for r in LADDER:
        p = softmax([Decimal(0), r])
        q = softmax([r, Decimal(0)])
        diff = l1([a - b for a, b in zip(q, p)])
        ratios.append(diff / r)
    c.le(ratios[0], Decimal(1) + TOL, "ratio <= 1 at r = 1")
    for i in range(1, len(ratios)):
        c.check(ratios[i] > ratios[i - 1], f"ratio increases at r={LADDER[i]}")
    c.check(ratios[-1] > Decimal("0.99999999"),
            f"ratio at r=1e-8 is {ratios[-1]}, want > 0.99999999")
    for cc in ("0.9", "0.99", "0.999"):
        const = Decimal(cc)
        witness = next(r for r in LADDER
                       if l1([a - b for a, b in zip(softmax([r, Decimal(0)]),
                                                    softmax([Decimal(0), r]))])
                       > const * r)
        c.check(witness is not None, f"constant {cc} refuted at r={witness}")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
