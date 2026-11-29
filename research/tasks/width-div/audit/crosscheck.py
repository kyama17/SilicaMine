#!/usr/bin/env python3
"""Independent cross-check for `width-div` (Gate G4, exact arithmetic).

Re-implements the contract's numeric content without importing Lean:

    widthShiftDiv W k a b = ((a * 2^k) % 2^W) // b

and compares it with the exact rational value `a/b`, using `fractions.Fraction`
so every comparison is exact.  The file mirrors the statements of
`SilicaMine/Approx/WidthDivider.lean` and must pass on its own; it is written
from `contract.json` only.

Checks
  1. decomposition: a/b - qhat/2^k == (m*2^W + s)/(b*2^k),
     m = (a*2^k) // 2^W, s = ((a*2^k) % 2^W) % b
  2. feasible:  a*2^k < 2^W  ->  |qhat/2^k - a/b| < 2^-k
  3. sharp:     b <= 2^W     ->  (|qhat/2^k - a/b| < 2^-k  <->  a*2^k < 2^W)
  4. ratio:     |qhat/2^k - a/b| <= a/b
  5. <= 1:      a <= b       ->  |qhat/2^k - a/b| <= 1
  6. worst:     k = W, a = b = 2^W - 1  ->  qhat = 0 and error == 1

Exit code 0 iff no violation.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction


def width_shift_div(W: int, k: int, a: int, b: int) -> int:
    return ((a * (1 << k)) % (1 << W)) // b


def error(W: int, k: int, a: int, b: int) -> Fraction:
    return Fraction(a, b) - Fraction(width_shift_div(W, k, a, b), 1 << k)


def main() -> int:
    violations: list[str] = []
    checks = 0

    for W in range(1, 7):
        for k in range(0, 8):
            for b in range(1, (1 << W) + 1):
                for a in range(0, 3 * (1 << W)):
                    checks += 1
                    X = a * (1 << k)
                    m, Y = divmod(X, 1 << W)
                    s = Y % b
                    e = error(W, k, a, b)
                    q = width_shift_div(W, k, a, b)

                    # 1. exact decomposition
                    if e != Fraction(m * (1 << W) + s, b * (1 << k)):
                        violations.append(f"decomp W={W} k={k} a={a} b={b}")

                    # 2. and 3. feasible region and its sharpness
                    bound = Fraction(1, 1 << k)
                    inside = X < (1 << W)
                    holds = abs(e) < bound
                    if inside and not holds:
                        violations.append(f"feasible W={W} k={k} a={a} b={b}")
                    if b <= (1 << W) and holds != inside:
                        violations.append(f"sharp W={W} k={k} a={a} b={b}")

                    # 4. ratio bound
                    if abs(e) > Fraction(a, b):
                        violations.append(f"ratio W={W} k={k} a={a} b={b}")

                    # 5. <= 1 under a <= b
                    if a <= b and abs(e) > 1:
                        violations.append(f"le_one W={W} k={k} a={a} b={b}")

                    # 6. worst case
                    if k == W and a == b == (1 << W) - 1:
                        if q != 0 or abs(e) != 1:
                            violations.append(f"worst W={W}")

    print(f"width-div cross-check: {checks} exact-rational cases, "
          f"{len(violations)} violation(s)")
    for v in violations[:20]:
        print("  FAIL", v)
    # Machine-readable report consumed by scripts/audit_runner.py (last line).
    print(json.dumps({"task_id": "width-div", "checks": checks,
                      "failures": violations[:5], "pass": not violations},
                     ensure_ascii=False))
    return 0 if not violations else 1


if __name__ == "__main__":
    sys.exit(main())
