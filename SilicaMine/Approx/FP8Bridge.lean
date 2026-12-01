/-
Copyright (c) 2026 SilicaMine contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import SilicaMine.Approx.FP8
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Model.Lean

/-!
# The E4M3 surrogate meets FloatLib: a value-level bridge

`SilicaMine.Approx.fp8ToReal` (`SilicaMine/Approx/FP8.lean`) is a **total**
decoder from the 256 eight-bit words to reals.  It assigns a finite value to
every code, including the two codes that the OCP 8-bit Floating Point
Specification revision 1.0 (2023-12-01) §5.1 and §5.2.3 reserve for NaN: the
surrogate reads `0x7F` as `480` and `0xFF` as `-480`, while E4M3 has **no**
infinity, exactly two NaN codes, and a largest finite magnitude of `448` at
`0x7E`.

This module compares that surrogate with the external semantics of FloatLib
v4.2.0 (`977034049972c6d559debd6ba7603b9619ec98df`, MIT), whose
`FloatFormat.e4m3 := .finiteMaxNaN 4 3` and total `Model.toReal` are the cited
OCP reading.  The results are:

* `fp8ToReal_eq_toReal_of_nonNan` — on every code that is not one of the two
  NaN codes, the surrogate equals FloatLib's value.  Because E4M3FN has no
  infinity, **no side condition beyond non-NaN** is needed: no `Option`, no
  `WithTop`, no sub-range and no conversion;
* `fp8IsNaN_iff` — the complement of that hypothesis is *exactly*
  `{0x7F, 0xFF}`, so the decoders agree on exactly 254 of the 256 codes;
* `abs_fp8ToReal_le_448` (sharp at `0x7E` via `abs_fp8ToReal_le_448_sharp`) —
  the non-NaN range of the surrogate is contained in `[-448, 448]`;
* the two failure witnesses `fp8ToReal 0x7F = 480`, `fp8ToReal 0xFF = -480`
  against FloatLib's `0`, kept visible as `bridge_fails_on_nanCode` (the
  equality cannot be restated as an `iff`).

## Scope

This is a **value-level** bridge only.  It says nothing about arithmetic,
rounding or equality of produced codes (the surrogate rounds half toward
`+∞`, FloatLib rounds to nearest even, and the two are not reconciled here).
E4M3 has no infinity, so no NaN/Inf arithmetic is modelled.  The surrogate is
**not** claimed to be IEEE/OCP-conformant beyond the equality on the 254
non-NaN codes; `480` and `-480` are not E4M3 values and `448` is not a bound
on the NaN codes.  Error-bound preservation is deliberately *not* claimed:
transporting `mx_block_dot_error_bound` through the equality is a short `rw`.
FloatLib is a pinned external dependency, not part of this repository's
proofs' kernel base; the axiom audit of this module is
`[propext, Classical.choice, Quot.sound]`.

## Main results

* `fp8ToReal_eq_toReal_of_nonNan`
* `abs_fp8ToReal_le_448`, `abs_fp8ToReal_le_448_sharp`
* `fp8IsNaN_iff`, `fp8IsNaN_eq_model_isNaN`
* `fp8ToReal_nanCode_pos`, `fp8ToReal_nanCode_neg`, `bridge_fails_on_nanCode`

## References

* OCP *8-bit Floating Point Specification* rev. 1.0, 2023-12-01, §5.1, §5.2.3.
* FloatLib, `FloatLib/Floats/Formats/BinaryInterchange/Format/Catalog.lean:183`,
  `Model/Carrier.lean:172,218`, `Model/RealSemantics.lean:130`.
-/

namespace SilicaMine.Approx

noncomputable section

open FloatLib.Floats.Formats.BinaryInterchange

/-- Bit-level E4M3 NaN test: the exponent field is `15` and the mantissa field
is `7`.  Frozen by the task contract; the iff-characterisation is
`fp8IsNaN_iff`. -/
def fp8IsNaN (x : BitVec 8) : Bool := (fp8Exp x == 15) && (fp8Mant x == 7)

/-- The surrogate's NaN test is true on exactly the two OCP NaN codes. -/
theorem fp8IsNaN_iff (x : BitVec 8) :
    fp8IsNaN x = true ↔
      x = BitVec.ofNat 8 0x7F ∨ x = BitVec.ofNat 8 0xFF := by
  revert x
  decide

/-- The surrogate's NaN test coincides with FloatLib's policy-aware `isNaN` on
every one of the 256 codes. -/
theorem fp8IsNaN_eq_model_isNaN (x : BitVec 8) :
    fp8IsNaN x =
      Model.isNaN (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat) := by
  revert x
  decide

/-! ## Field extraction and constant facts -/

theorem expWidth_e4m3 : FloatFormat.e4m3.expWidth = 4 := rfl

theorem fracWidth_e4m3 : FloatFormat.e4m3.fracWidth = 3 := rfl

theorem exponentBias_e4m3 : FloatFormat.e4m3.exponentBias = 7 := rfl

theorem pow2_fracWidth_e4m3 : Model.pow2 FloatFormat.e4m3.fracWidth = 8 := by
  rw [Model.pow2_eq_two_pow, fracWidth_e4m3]
  norm_num

theorem model_ofNatBits_eq (x : BitVec 8) :
    Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat =
      Model.ofBits (fmt := FloatFormat.e4m3) x := by
  unfold Model.ofNatBits FloatFormat.ofWordNat
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

theorem model_expField_eq (x : BitVec 8) :
    Model.expField (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat) =
      fp8Exp x := by
  rw [model_ofNatBits_eq]
  revert x
  decide

theorem model_fracField_eq (x : BitVec 8) :
    Model.fracField (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat) =
      fp8Mant x := by
  rw [model_ofNatBits_eq]
  revert x
  decide

theorem model_signBit_eq (x : BitVec 8) :
    Model.signBit (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat) =
      decide (128 ≤ x.toNat) := by
  rw [model_ofNatBits_eq]
  revert x
  decide

/-- The `ofNatBits` word is the `ofFields` word of the three extracted fields. -/
theorem ofFields_eq_ofNatBits (x : BitVec 8) :
    Model.ofFields FloatFormat.e4m3 (decide (128 ≤ x.toNat)) (fp8Exp x)
        (fp8Mant x) =
      Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat := by
  rw [← model_signBit_eq x, ← model_expField_eq x, ← model_fracField_eq x,
    model_ofNatBits_eq]
  exact Model.ofFields_signBit_expField_fracField (fmt := FloatFormat.e4m3) _

theorem fp8Exp_lt_sixteen (x : BitVec 8) : fp8Exp x < 16 := by
  unfold fp8Exp
  have h : x.toNat % 128 < 128 := Nat.mod_lt _ (by norm_num)
  omega

theorem fp8Mant_lt_eight (x : BitVec 8) : fp8Mant x < 8 := by
  unfold fp8Mant
  exact Nat.mod_lt _ (by norm_num)

/-- E4M3 is a finite-max-NaN format: non-NaN means finite, so the normal-value
formula applies without an infinity case. -/
theorem model_isFinite_of_nonNan (x : BitVec 8) (h : fp8IsNaN x = false) :
    Model.isFinite (Model.ofFields FloatFormat.e4m3 (decide (128 ≤ x.toNat))
      (fp8Exp x) (fp8Mant x)) = true := by
  have hnan : Model.isNaN (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat) = false := by
    rw [← fp8IsNaN_eq_model_isNaN]
    exact h
  rw [ofFields_eq_ofNatBits]
  change (!Model.isNaN (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat)) = true
  rw [hnan]
  rfl

theorem sign_ite_eq (x : BitVec 8) :
    (if decide (128 ≤ x.toNat) then (-1 : ℝ) else 1) = fp8Sign x := by
  unfold fp8Sign
  by_cases h : x.toNat < 128
  · have h' : ¬ (128 ≤ x.toNat) := by omega
    simp [h, h']
  · have h' : (128 ≤ x.toNat) := by omega
    simp [h, h']

theorem minSubnormal_eq : (FloatFormat.e4m3.minSubnormalExponent : ℤ) = -9 := rfl

theorem fp8Mag_of_ne (x : BitVec 8) (h : fp8Exp x ≠ 0) :
    fp8Mag x = fp8Scale (fp8Exp x) * (1 + (fp8Mant x : ℝ) / 8) := by
  unfold fp8Mag
  rw [ite_eq_right h]

theorem fp8Mag_of_eq_zero (x : BitVec 8) (h : fp8Exp x = 0) :
    fp8Mag x = (fp8Mant x : ℝ) / 512 := by
  unfold fp8Mag
  rw [h]
  norm_num

/-- Normal-case arithmetic: `(8 + m) * 2^(e - 10) = 2^(e - 7) * (1 + m/8)`. -/
theorem normal_arith (e m : Nat) :
    ((8 + m : ℕ) : ℝ) * (2 : ℝ) ^ ((e : ℤ) - 10)
      = (2 : ℝ) ^ ((e : ℤ) - 7) * (1 + (m : ℝ) / 8) := by
  have h : ((e : ℤ) - 10) = ((e : ℤ) - 7) + (-3 : ℤ) := by ring
  rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have h3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
  rw [h3]
  push_cast
  field_simp

/-- The same arithmetic in the exact shape FloatLib's normal formula produces. -/
theorem normal_arith' (x : BitVec 8) :
    ((Model.pow2 FloatFormat.e4m3.fracWidth + fp8Mant x : ℕ) : ℝ) *
      (2 : ℝ) ^ (Int.ofNat (fp8Exp x) - Int.ofNat FloatFormat.e4m3.exponentBias -
        Int.ofNat FloatFormat.e4m3.fracWidth)
      = (2 : ℝ) ^ ((fp8Exp x : ℤ) - 7) * (1 + (fp8Mant x : ℝ) / 8) := by
  rw [pow2_fracWidth_e4m3, exponentBias_e4m3, fracWidth_e4m3]
  have hb : (2 : ℝ) ^ (Int.ofNat (fp8Exp x) - Int.ofNat 7 - Int.ofNat 3)
      = (2 : ℝ) ^ ((fp8Exp x : ℤ) - 10) := by
    congr 1
    simp only [Int.ofNat_eq_natCast]
    ring
  rw [hb]
  exact normal_arith (fp8Exp x) (fp8Mant x)

theorem toReal_ofFields_zero (s : Bool) :
    Model.toReal (Model.ofFields FloatFormat.e4m3 s 0 0) = 0 := by
  have hz : Model.isZero (Model.ofFields FloatFormat.e4m3 s 0 0) = true := by
    cases s <;> decide
  exact Model.toReal_eq_zero_of_isZero _ hz

/-! ## The bridge -/

set_option maxHeartbeats 1000000 in
/-- **Headline.** On every non-NaN code the total surrogate equals FloatLib's
OCP E4M3 value.  No hypothesis beyond non-NaN is needed because E4M3 has no
infinity. -/
theorem fp8ToReal_eq_toReal_of_nonNan (x : BitVec 8) (h : fp8IsNaN x = false) :
    fp8ToReal x =
      Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat) := by
  rw [← ofFields_eq_ofNatBits]
  by_cases he0 : fp8Exp x = 0
  · rw [he0]
    by_cases hm0 : fp8Mant x = 0
    · rw [hm0, toReal_ofFields_zero, fp8ToReal, fp8Mag_of_eq_zero x he0, hm0]
      norm_num
    · have hval := Model.toReal_ofFields_subnormal (fmt := FloatFormat.e4m3)
        (decide (128 ≤ x.toNat)) (fp8Mant x) hm0 (by
          simpa [fracWidth_e4m3] using fp8Mant_lt_eight x)
      rw [hval, sign_ite_eq, minSubnormal_eq,
        FloatLib.Floats.Formats.Flocq.bpow_binaryRadix]
      have h9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
      rw [h9, fp8ToReal, fp8Mag_of_eq_zero x he0]
      ring
  · have hval := Model.toReal_ofFields_normal_of_isFinite (fmt := FloatFormat.e4m3)
        (decide (128 ≤ x.toNat)) (fp8Exp x) (fp8Mant x) he0 (by
          rw [show (2 : Nat) ^ FloatFormat.e4m3.expWidth = 16 by
            rw [expWidth_e4m3]; norm_num]
          exact fp8Exp_lt_sixteen x) (by
          simpa [fracWidth_e4m3] using fp8Mant_lt_eight x)
        (model_isFinite_of_nonNan x h)
    rw [hval, sign_ite_eq, FloatLib.Floats.Formats.Flocq.bpow_binaryRadix, mul_assoc]
    rw [normal_arith' x, fp8ToReal, fp8Mag_of_ne x he0]
    rw [show fp8Scale (fp8Exp x) = (2 : ℝ) ^ ((fp8Exp x : ℤ) - 7) from rfl]

/-- At exponent field `15`, a non-NaN code has mantissa at most `6`; `m = 7` is
exactly the excluded NaN pair. -/
theorem fp8Mant_le_six_of_nonNan (x : BitVec 8) (h : fp8IsNaN x = false)
    (he : fp8Exp x = 15) : fp8Mant x ≤ 6 := by
  have hm : fp8Mant x < 8 := fp8Mant_lt_eight x
  by_contra h6
  have hm7 : fp8Mant x = 7 := by omega
  have htrue : fp8IsNaN x = true := by
    unfold fp8IsNaN
    simp [he, hm7]
  rw [h] at htrue
  exact Bool.noConfusion htrue

/-- The magnitude of the surrogate is the absolute value, so sign cases do not
matter for the range bound. -/
theorem abs_fp8ToReal_eq_mag (x : BitVec 8) : |fp8ToReal x| = fp8Mag x := by
  rw [fp8ToReal, abs_mul]
  have hs : |fp8Sign x| = 1 := by
    unfold fp8Sign
    split <;> norm_num
  have hm : 0 ≤ fp8Mag x := by
    unfold fp8Mag
    split
    · positivity
    · have hp : 0 < fp8Scale (fp8Exp x) := by
        unfold fp8Scale
        exact zpow_pos (by norm_num) _
      positivity
  rw [hs, one_mul, abs_of_nonneg hm]

/-- **Range bound.** Every non-NaN E4M3 code has magnitude at most `448`, the
largest finite E4M3 value. -/
theorem abs_fp8ToReal_le_448 (x : BitVec 8) (h : fp8IsNaN x = false) :
    |fp8ToReal x| ≤ 448 := by
  rw [abs_fp8ToReal_eq_mag]
  have hm8 : (fp8Mant x : ℝ) ≤ 7 := by
    have := fp8Mant_lt_eight x
    exact_mod_cast Nat.le_of_lt_succ this
  have hm0 : (0 : ℝ) ≤ (fp8Mant x : ℝ) := Nat.cast_nonneg _
  by_cases he0 : fp8Exp x = 0
  · rw [fp8Mag_of_eq_zero x he0]
    linarith
  · rw [fp8Mag_of_ne x he0]
    by_cases he15 : fp8Exp x = 15
    · have hm6 : (fp8Mant x : ℝ) ≤ 6 := by
        have := fp8Mant_le_six_of_nonNan x h he15
        exact_mod_cast this
      have hs : fp8Scale (fp8Exp x) = 256 := by
        rw [he15]; unfold fp8Scale; norm_num
      rw [hs]
      nlinarith
    · have hle : fp8Exp x ≤ 14 := by
        have := fp8Exp_lt_sixteen x
        omega
      have hs : fp8Scale (fp8Exp x) ≤ 128 := by
        unfold fp8Scale
        have hz : ((fp8Exp x : ℤ) - 7) ≤ ((14 : ℤ) - 7) := by omega
        have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz
        norm_num at h
        exact h
      have hscale_pos : 0 < fp8Scale (fp8Exp x) := by
        unfold fp8Scale
        exact zpow_pos (by norm_num) _
      nlinarith

/-! ## The two exceptional codes -/

/-- Witness: the positive NaN code decodes to `480` in the surrogate. -/
theorem fp8ToReal_nanCode_pos : fp8ToReal (BitVec.ofNat 8 0x7F) = 480 := by
  have h := fp8ToReal_ofExpMant 15 7 (by norm_num) (by norm_num) (by norm_num)
  rw [show fp8OfExpMant 15 7 = (BitVec.ofNat 8 0x7F) from by decide] at h
  rw [h]
  norm_num [fp8Scale]

/-- Witness: the negative NaN code decodes to `-480` in the surrogate. -/
theorem fp8ToReal_nanCode_neg : fp8ToReal (BitVec.ofNat 8 0xFF) = -480 := by
  have h : (BitVec.ofNat 8 0xFF) = fp8Neg (BitVec.ofNat 8 0x7F) := by decide
  rw [h, fp8_neg_real, fp8ToReal_nanCode_pos]

/-- Witness: the largest finite value `448` is attained at `0x7E`. -/
theorem fp8ToReal_maxFinite : fp8ToReal (BitVec.ofNat 8 0x7E) = 448 := by
  have h := fp8ToReal_ofExpMant 15 6 (by norm_num) (by norm_num) (by norm_num)
  rw [show fp8OfExpMant 15 6 = (BitVec.ofNat 8 0x7E) from by decide] at h
  rw [h]
  norm_num [fp8Scale]

/-- The bound is attained, so it cannot be lowered. -/
theorem abs_fp8ToReal_le_448_sharp :
    |fp8ToReal (BitVec.ofNat 8 0x7E)| = 448 := by
  rw [fp8ToReal_maxFinite]
  norm_num

/-- FloatLib maps the positive NaN code to `0` (NaN and infinity are totalised
to zero by `Model.toReal`). -/
theorem model_toReal_nanCode_pos :
    Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) = 0 := by
  rw [Model.toReal_eq,
    Model.toDyadic?_eq_none_of_isFinite_eq_false
      (x := Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) (by decide)]

/-- FloatLib maps the negative NaN code to `0`. -/
theorem model_toReal_nanCode_neg :
    Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0xFF) = 0 := by
  rw [Model.toReal_eq,
    Model.toDyadic?_eq_none_of_isFinite_eq_false
      (x := Model.ofNatBits (fmt := FloatFormat.e4m3) 0xFF) (by decide)]

/-- The bridge fails on the positive NaN code: `480` against FloatLib's `0` is
the visible reason the headline cannot be an `iff`. -/
theorem bridge_fails_on_nanCode :
    fp8ToReal (BitVec.ofNat 8 0x7F) ≠
      Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) := by
  rw [fp8ToReal_nanCode_pos, model_toReal_nanCode_pos]
  norm_num

end

end SilicaMine.Approx
