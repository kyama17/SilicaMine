#!/usr/bin/env python3
"""Independent cross-check for `deadline-policy`.

Contract: with `K = 2 v log(2n/η)`, `scoreRadius v η n T = sqrt(K/T)` and

    Is24Optimal v η n m T  :=  scoreRadius v η n (2T) + m <= scoreRadius v η n T

the policy crossover is

    Is24Optimal  <=>  T * (6 + 4 sqrt 2) * m^2 <= K.

This is a second, numerical implementation of that equivalence with `decimal`
at 50 digits: it computes both sides independently, sweeps a grid that includes
the boundary, and re-checks the two witnesses the Lean development proves.  It
shares no code with the Lean proof; a wrong constant or a flipped inequality
shows up as a disagreement here.

The identity behind the constant is
`(1 - 1/sqrt 2)^2 * 2 = 3 - 2 sqrt 2` and `3 - 2 sqrt 2 = 1/(3 + 2 sqrt 2)`,
hence `T * m^2 * (6 + 4 sqrt 2) <= K`.
"""

from __future__ import annotations

import sys
from decimal import Decimal, getcontext
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

getcontext().prec = 50
TOL = Decimal("1e-40")
# The contract's witness parameters: eta = 2 * exp(-10), so that
# 2 n / eta = exp(10) and K = 2 v log(2n/eta) = 10 exactly at v = 1/2, n = 1.
ETA = 2 * Decimal(-10).exp()


def sqrt(x: Decimal) -> Decimal:
    return x.sqrt()


def ln(x: Decimal) -> Decimal:
    return x.ln()


def budget(v: Decimal, eta: Decimal, n: int) -> Decimal:
    return 2 * v * ln(Decimal(2 * n) / eta)


def radius(v: Decimal, eta: Decimal, n: int, T: int) -> Decimal:
    return sqrt(budget(v, eta, n) / Decimal(T))


def is24(v, eta, m, n, T) -> bool:
    return radius(v, eta, n, 2 * T) + m <= radius(v, eta, n, T)


def threshold(v, eta, m, n, T) -> bool:
    return Decimal(T) * (6 + 4 * sqrt(Decimal(2))) * m * m <= budget(v, eta, n)


def main() -> int:
    c = Checker("deadline-policy")

    # 1. The constant identity: (2 + sqrt 2)^2 = 6 + 4 sqrt 2.
    r2 = sqrt(Decimal(2))
    c.le(abs((2 + r2) ** 2 - (6 + 4 * r2)), TOL, "constant identity")
    # 2 (1 + sqrt 2)^2 as well.
    c.le(abs(2 * (1 + r2) ** 2 - (6 + 4 * r2)), TOL, "constant identity (2(1+r2)^2)")

    # 2. Pin the budget to the contract's formula: with v = 1/2, n = 1 and
    #    eta = 2 exp(-10) the budget is exactly 10, so the T = 1 dense radius
    #    is sqrt 10 and the 2:4 radius sqrt 5.  A wrong log argument or a
    #    dropped factor changes these numbers.
    c.le(abs(budget(Decimal("0.5"), ETA, 1) - 10), TOL, "K = 10 at the witness point")
    c.le(abs(radius(Decimal("0.5"), ETA, 1, 1) - Decimal(10).sqrt()), TOL,
         "dense radius T=1 = sqrt 10")
    c.le(abs(radius(Decimal("0.5"), ETA, 1, 2) - Decimal(5).sqrt()), TOL,
         "sparse radius T=1 = sqrt 5")
    c.le(abs(radius(Decimal("0.5"), ETA, 1, 10) - 1), TOL, "dense radius T=10 = 1")
    # The `2n` in the budget is load-bearing: at n = 1 it coincides with `2`,
    # so a log(2/eta) bug is invisible there.  At n = 4, K = 10 + log 4.
    c.le(abs(budget(Decimal("0.5"), ETA, 4) - (10 + Decimal(4).ln())), TOL,
         "K = 10 + log 4 at n = 4")

    # 3. The equivalence on a grid, including points close to the boundary.
    grid = []
    for v in (Decimal("0.5"), Decimal(1), Decimal("0.125"), Decimal("3")):
        for eta in (Decimal("1e-3"), ETA, Decimal("0.25"), Decimal("1e-1")):
            for n in (1, 2, 4, 16):
                for T in (1, 2, 3, 5, 7, 10, 25):
                    for m in (Decimal("0.01"), Decimal("0.5"), Decimal(1), Decimal("1.5")):
                        grid.append((v, eta, m, n, T))

    mismatches = 0
    for v, eta, m, n, T in grid:
        a, b = is24(v, eta, m, n, T), threshold(v, eta, m, n, T)
        if a != b:
            mismatches += 1
            c.check(False, f"iff v={v} eta={eta} m={m} n={n} T={T} ({a} vs {b})")
        c.check(True, "iff")
    c.equal(mismatches, 0, f"no mismatch over {len(grid)} grid points")

    # 4. Boundary: solve for the m that makes the two sides equal, then check
    #    that a hair below is sparse-optimal and a hair above is not.
    checked = 0
    for v, eta, n, T in ((Decimal("0.5"), ETA, 1, 5),
                         (Decimal(1), Decimal("1e-3"), 4, 7)):
        K = budget(v, eta, n)
        m_star = sqrt(K / (Decimal(T) * (6 + 4 * r2)))
        for factor, expect in ((Decimal("0.999"), True), (Decimal("1.001"), False)):
            m = m_star * factor
            c.equal(is24(v, eta, m, n, T), expect,
                    f"boundary v={v} n={n} T={T} factor={factor}")
            c.equal(threshold(v, eta, m, n, T), expect,
                    f"boundary threshold v={v} n={n} T={T} factor={factor}")
            checked += 1
    c.check(checked == 4, "boundary cases checked")

    # 5. The two witnesses the Lean development proves (same parameters).
    v, eta, n, m = Decimal("0.5"), ETA, 1, Decimal("0.5")
    sparse_r = radius(v, eta, n, 2) + m
    dense_r = radius(v, eta, n, 1)
    c.lt(sparse_r, dense_r, "T=1: 2:4 is strictly better")
    dense10 = radius(v, eta, n, 10)
    sparse10 = radius(v, eta, n, 20) + m
    c.lt(dense10, sparse10, "T=10: dense is strictly better")
    c.check(is24(v, eta, m, n, 1), "T=1 sparse-optimal")
    c.check(not is24(v, eta, m, n, 10), "T=10 not sparse-optimal")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
