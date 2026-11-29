#!/usr/bin/env python3
"""Independent cross-check for `width-div`.

Contract (`research/tasks/width-div/contract.json`):

    widthShiftDiv W k a b = ((a * 2^k) mod 2^W) / b        (integer division)

read as the fixed-point value `qhat / 2^k` against the exact `a / b`, and then

    (i)   a * 2^k < 2^W  =>  0 <= a/b - qhat/2^k < 2^-k
    (ii)  b <= 2^W       =>  (a/b - qhat/2^k < 2^-k  <=>  a * 2^k < 2^W)
    (iii) a <= b         =>  |qhat/2^k - a/b| <= 1
    (iv)  k = W, a = b = 2^W - 1  =>  qhat = 0 and the error is exactly 1
    plus the closed form
          a/b - qhat/2^k = (((a*2^k)/2^W)*2^W + (a*2^k) % 2^W % b) / (b*2^k).

Everything below is exact `fractions.Fraction` arithmetic; the truncating
divider is re-implemented from the formula, not imported from Lean.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402


def width_shift_div(W: int, k: int, a: int, b: int) -> int:
    """`((a * 2^k) mod 2^W) / b`, integer division."""
    return ((a * 2 ** k) % 2 ** W) // b


def error(W: int, k: int, a: int, b: int) -> Fraction:
    return Fraction(a, b) - Fraction(width_shift_div(W, k, a, b), 2 ** k)


def closed_form(W: int, k: int, a: int, b: int) -> Fraction:
    a2k = a * 2 ** k
    num = (a2k // 2 ** W) * 2 ** W + (a2k % 2 ** W) % b
    return Fraction(num, b * 2 ** k)


def operands(W: int, k: int):
    """Small but boundary-heavy sample: fits, one past the fit, repeated."""
    two_w = 2 ** W
    edge = (two_w >> k) if k < W else 1
    a_vals = {0, 1, 2}
    a_vals |= {max(0, edge - 1), edge, edge + 1, two_w - 1, two_w, two_w + 1}
    b_vals = {1, 2, 3, 5, 7, min(8, two_w), two_w - 1, two_w}
    for a in sorted(x for x in a_vals if 0 <= x <= two_w + 1):
        for b in sorted(x for x in b_vals if 1 <= x <= two_w):
            yield a, b


def main() -> int:
    c = Checker("width-div")
    half_k = {k: Fraction(1, 2 ** k) for k in range(0, 12)}

    for W in range(1, 10):
        for k in range(0, W + 1):
            for a, b in operands(W, k):
                e = error(W, k, a, b)
                fit = a * 2 ** k < 2 ** W
                tag = f"W={W} k={k} a={a} b={b}"

                # closed form
                c.equal(e, closed_form(W, k, a, b), f"closed form {tag}")

                # (i) fits => 0 <= error < 2^-k
                if fit:
                    c.check(0 <= e, f"(i) nonnegative {tag}")
                    c.lt(e, half_k[k], f"(i) strict {tag}")

                # (ii) exact characterisation of the 2^-k guarantee
                if b <= 2 ** W:
                    c.equal(e < half_k[k], fit, f"(ii) iff {tag}")

                # (iii) a <= b => error <= 1
                if a <= b:
                    c.le(abs(e), Fraction(1), f"(iii) error <= 1 {tag}")

    # (iv) the worst case is exactly 1
    for W in range(1, 9):
        a = b = 2 ** W - 1
        qhat = width_shift_div(W, W, a, b)
        c.equal(qhat, 0, f"(iv) W={W} qhat")
        c.equal(error(W, W, a, b), Fraction(1), f"(iv) W={W} error == 1")

    # (iv) is attained, i.e. the bound in (iii) is not loose
    c.equal(error(4, 4, 15, 15), Fraction(1), "(iv) concrete W=4")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
