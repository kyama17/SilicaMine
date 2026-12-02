#!/usr/bin/env python3
"""Independent cross-check for `fp8-nan-bridge`.

Contract (`research/tasks/fp8-nan-bridge/contract.json`):

* `SilicaMine.Approx.fp8ToReal` is a total decoder for the 256 words of
  `BitVec 8`: bit 7 is the sign, bits 6-3 the exponent field with bias 7,
  bits 2-0 the mantissa field; `e = 0` means `sign * m / 512`, `e >= 1` means
  `sign * 2^(e-7) * (1 + m/8)`.  Every one of the 256 words gets a finite
  real, including the two NaN codes.
* FloatLib's `FloatFormat.e4m3` is the OCP E4M3 reading: exactly the two codes
  `0x7F` and `0xFF` (exponent field 15, mantissa field 7) are NaN, there is no
  infinity, the largest finite magnitude is `448` at `0x7E`, and the total
  `Model.toReal` maps NaN to `0`.
* The headline is the equality on the non-NaN codes only.

Everything below re-implements both decoders from that prose with exact
`fractions.Fraction` arithmetic; nothing is imported from Lean or FloatLib.
The last section sabotages the model on purpose (bias 8, grid `m/256`, NaN set
`{0xFF}`) to show that the check can fail.
"""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ALL_CODES = range(256)
NAN_CODES = frozenset({0x7F, 0xFF})


def fields(word: int) -> tuple[int, int, int]:
    """`(sign, exp field, mantissa field)` of an 8-bit E4M3 word."""
    return (word >> 7) & 1, (word >> 3) & 0xF, word & 0x7


def pow2(k: int) -> Fraction:
    return Fraction(2 ** k) if k >= 0 else Fraction(1, 2 ** -k)


def surrogate(word: int, bias: int = 7, sub_scale: int = 512) -> Fraction:
    """The repository's total `fp8ToReal`, from the contract's prose only."""
    s, e, m = fields(word)
    sign = -1 if s else 1
    if e == 0:
        return sign * Fraction(m, sub_scale)
    return sign * pow2(e - bias) * (1 + Fraction(m, 8))


def floatlib_e4m3(word: int) -> Fraction:
    """FloatLib `Model.toReal` on `FloatFormat.e4m3`, re-derived separately.

    Deliberately *not* a call to `surrogate`: FloatLib's reading is written in
    its own shape (significand `(8 + m) / 8` times a power of two, subnormal
    step `2^-9` from `minSubnormalExponent`), so the two sides are different
    algebraic routes to the same value.  The only difference in policy is that
    E4M3 has exactly two NaN codes and `Model.toReal` totalises NaN to `0`
    (there is no infinity to handle).
    """
    s, e, m = fields(word)
    sign = -1 if s else 1
    if e == 15 and m == 7:  # NaN: the total decoder returns 0
        return Fraction(0)
    if e == 0:  # subnormal: m * 2^-9
        return sign * Fraction(m) * pow2(-9)
    return sign * Fraction(8 + m, 8) * pow2(e - 7)


def is_nan_bits(word: int) -> bool:
    _, e, m = fields(word)
    return e == 15 and m == 7


def main() -> int:
    c = Checker("fp8-nan-bridge")

    # 1-2. All 256 codes: agree exactly off the two NaN codes, differ exactly on
    #      them, with the contract's values.
    mismatches = [w for w in ALL_CODES if surrogate(w) != floatlib_e4m3(w)]
    c.equal(sorted(mismatches), sorted(NAN_CODES),
            "the two decoders differ exactly on 0x7F and 0xFF")
    c.equal(len([w for w in ALL_CODES if surrogate(w) == floatlib_e4m3(w)]), 254,
            "254 of 256 codes agree")
    for w in ALL_CODES:
        same = surrogate(w) == floatlib_e4m3(w)
        c.equal(same, w not in NAN_CODES,
                f"code 0x{w:02X}: equality iff non-NaN "
                f"(surrogate={surrogate(w)}, floatlib={floatlib_e4m3(w)})")
    c.equal(surrogate(0x7F), Fraction(480), "surrogate 0x7F = 480")
    c.equal(floatlib_e4m3(0x7F), Fraction(0), "FloatLib 0x7F = 0 (NaN)")
    c.equal(surrogate(0xFF), Fraction(-480), "surrogate 0xFF = -480")
    c.equal(floatlib_e4m3(0xFF), Fraction(0), "FloatLib 0xFF = 0 (NaN)")

    # 3. The code set *is* `{0x7F, 0xFF}` (the contract's `fp8IsNaN_iff`).
    nan_set = {w for w in ALL_CODES if is_nan_bits(w)}
    c.equal(nan_set, set(NAN_CODES), "the bit-level NaN test is exactly {0x7F, 0xFF}")

    # 4. Range: 448 over the non-NaN codes, sharp at 0x7E and 0xFE; 480 overall.
    non_nan = [w for w in ALL_CODES if w not in NAN_CODES]
    biggest = max(abs(surrogate(w)) for w in non_nan)
    c.equal(biggest, Fraction(448), "max |surrogate| over non-NaN codes is 448")
    c.equal([w for w in non_nan if abs(surrogate(w)) == biggest], [0x7E, 0xFE],
            "448 is attained exactly at 0x7E and 0xFE")
    overall = [(w, abs(surrogate(w))) for w in ALL_CODES]
    top = max(v for _, v in overall)
    c.equal(top, Fraction(480), "max |surrogate| over all codes is 480")
    c.equal([w for w, v in overall if v == top], [0x7F, 0xFF],
            "480 in absolute value is attained exactly at the two NaN codes")
    c.equal(max(surrogate(w) for w in ALL_CODES), Fraction(480),
            "the signed maximum is +480 at 0x7F")
    c.equal([w for w in ALL_CODES if surrogate(w) == 480], [0x7F],
            "+480 is attained only at 0x7F")
    c.equal(min(surrogate(w) for w in ALL_CODES), Fraction(-480),
            "the signed minimum is -480 at 0xFF")
    c.equal([w for w in ALL_CODES if surrogate(w) == -480], [0xFF],
            "-480 is attained only at 0xFF")
    c.check(all(abs(surrogate(w)) <= 448 for w in non_nan),
            "every non-NaN code is inside [-448, 448]")
    c.check(any(abs(surrogate(w)) > 448 for w in NAN_CODES),
            "the 448 bound does NOT hold on the NaN codes (C3)")

    # 5. The contract's named witnesses, recomputed from the model.
    c.equal(surrogate(0x38), Fraction(1), "0x38 = 1")
    c.equal(floatlib_e4m3(0x38), Fraction(1), "FloatLib 0x38 = 1")
    c.equal(surrogate(0x01), Fraction(1, 512), "0x01 = 1/512 (subnormal branch)")
    c.equal(floatlib_e4m3(0x01), Fraction(1, 512), "FloatLib 0x01 = 1/512")
    c.equal(surrogate(0x7E), Fraction(448), "0x7E = 448 (max finite)")
    c.equal(surrogate(0x00), Fraction(0), "0x00 = 0")
    c.equal(surrogate(0x80), Fraction(0), "0x80 = -0, totalised to 0")

    # 6. Sabotage: the checks above must be able to fail.
    c.check(any(surrogate(w, bias=8) != floatlib_e4m3(w) for w in non_nan),
            "bias 8 is detected (0x38 would become 1/2)")
    c.check(surrogate(0x38, bias=8) == Fraction(1, 2), "bias-8 0x38 is 1/2, not 1")
    c.check(surrogate(0x01, sub_scale=256) != floatlib_e4m3(0x01),
            "subnormal grid m/256 is detected at 0x01")
    c.check({w for w in ALL_CODES if w in (0xFF,)} != nan_set,
            "a NaN set of {0xFF} only is detected")
    c.check(any(abs(surrogate(w)) > 448 for w in ALL_CODES),
            "a 448 bound on all 256 codes would be refuted")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
