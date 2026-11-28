import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SilicaMine.Approx.UniformQuant

/-!
# FP8 E4M3: a bit-level model and its rounding error

The 8-bit word is split into a sign bit, a 4-bit exponent and a 3-bit
mantissa.  The exponent bias is `7`.  The model below uses sign-magnitude
encoding, so bit-level negation is addition of `0x80` (equivalently, flipping
the sign bit).  All 256 patterns are given a total value; the E4M3 NaN
pattern is therefore assigned a finite surrogate value, which does not affect
the sign-symmetry result.

For a normal binade with exponent field `e`, the spacing of adjacent values is
`2^(e-10)` and round-to-nearest therefore has relative error at most
`2^-4 = 1/16`.
-/

namespace SilicaMine.Approx

noncomputable section

/-- Real scale factor `2^(e-7)` attached to E4M3 exponent field `e`. -/
def fp8Scale (e : Nat) : ℝ := (2 : ℝ) ^ ((e : ℤ) - 7)

/-- Unit in the last place for an E4M3 normal binade with exponent field `e`. -/
def fp8ULP (e : Nat) : ℝ := fp8Scale e / 8

/-- Sign of an FP8 word: `+1` for the lower half of the code space and `-1`
for the upper half (sign bit set). -/
def fp8Sign (x : BitVec 8) : ℝ := if x.toNat < 128 then 1 else -1

/-- Exponent field of an FP8 word. -/
def fp8Exp (x : BitVec 8) : Nat := (x.toNat % 128) / 8

/-- Mantissa field of an FP8 word. -/
def fp8Mant (x : BitVec 8) : Nat := x.toNat % 8

/-- Magnitude of the value represented by an FP8 word. -/
def fp8Mag (x : BitVec 8) : ℝ :=
  if fp8Exp x = 0 then
    (fp8Mant x : ℝ) / 512
  else
    fp8Scale (fp8Exp x) * (1 + (fp8Mant x : ℝ) / 8)

/-- Real value represented by an FP8 E4M3 word. -/
def fp8ToReal (x : BitVec 8) : ℝ := fp8Sign x * fp8Mag x

/-- Bit-level FP8 negation: add `0x80`, i.e. flip the sign bit. -/
def fp8Neg (x : BitVec 8) : BitVec 8 := x + (128 : BitVec 8)

/-- Build a non-negative normal FP8 word from an exponent field and a
mantissa field. -/
def fp8OfExpMant (e m : Nat) : BitVec 8 := BitVec.ofNat 8 (e * 8 + m)

theorem fp8Neg_toNat (x : BitVec 8) :
    (fp8Neg x).toNat = (x.toNat + 128) % 256 := by
  unfold fp8Neg
  rw [BitVec.toNat_add]
  norm_num

/-- The low seven bits (and hence exponent and mantissa) are unchanged by
FP8 negation. -/
theorem fp8Neg_mod128 (x : BitVec 8) :
    (fp8Neg x).toNat % 128 = x.toNat % 128 := by
  rw [fp8Neg_toNat]
  have hx : x.toNat < 256 := x.isLt
  rcases Nat.lt_or_ge x.toNat 128 with h | h
  · have houter : (x.toNat + 128) % 256 = x.toNat + 128 := by
      apply Nat.mod_eq_of_lt
      omega
    rw [houter, Nat.add_mod_right]
  · have houter : (x.toNat + 128) % 256 = x.toNat - 128 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : x.toNat + 128 - 256 = x.toNat - 128 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [houter]
    rw [← Nat.mod_eq_sub_mod h]

theorem fp8Exp_neg (x : BitVec 8) : fp8Exp (fp8Neg x) = fp8Exp x := by
  unfold fp8Exp
  rw [fp8Neg_mod128]

theorem fp8Mant_neg (x : BitVec 8) : fp8Mant (fp8Neg x) = fp8Mant x := by
  unfold fp8Mant
  calc
    (fp8Neg x).toNat % 8 = (fp8Neg x).toNat % 128 % 8 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 128)]
    _ = x.toNat % 128 % 8 := by rw [fp8Neg_mod128]
    _ = x.toNat % 8 := Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 128)

theorem fp8Mag_neg (x : BitVec 8) : fp8Mag (fp8Neg x) = fp8Mag x := by
  unfold fp8Mag
  rw [fp8Exp_neg, fp8Mant_neg]

theorem fp8Sign_neg (x : BitVec 8) : fp8Sign (fp8Neg x) = -fp8Sign x := by
  unfold fp8Sign
  rw [fp8Neg_toNat]
  have hx : x.toNat < 256 := x.isLt
  rcases Nat.lt_or_ge x.toNat 128 with h | h
  · have hmod : (x.toNat + 128) % 256 = x.toNat + 128 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hlt : ¬ x.toNat + 128 < 128 := by omega
    simp [h, hlt]
  · have hmod : (x.toNat + 128) % 256 = x.toNat - 128 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : x.toNat + 128 - 256 = x.toNat - 128 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hge : ¬ x.toNat < 128 := by omega
    have hlt : x.toNat - 128 < 128 := by omega
    simp [hge, hlt]

/-- FP8 sign flip negates the represented real value. -/
theorem fp8_neg_real (x : BitVec 8) : fp8ToReal (fp8Neg x) = -fp8ToReal x := by
  unfold fp8ToReal
  rw [fp8Sign_neg, fp8Mag_neg]
  ring

/-- Decoding a non-negative normal code with exponent field `e` and mantissa
field `m`. -/
theorem fp8ToReal_ofExpMant (e m : Nat) (he : 1 ≤ e) (he15 : e ≤ 15) (hm : m < 8) :
    fp8ToReal (fp8OfExpMant e m) = fp8Scale e * (1 + (m : ℝ) / 8) := by
  have hval : (fp8OfExpMant e m).toNat = e * 8 + m := by
    unfold fp8OfExpMant
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  have hlt128 : e * 8 + m < 128 := by omega
  have hsign : fp8Sign (fp8OfExpMant e m) = 1 := by
    unfold fp8Sign
    rw [hval]
    simp [hlt128]
  have hexp : fp8Exp (fp8OfExpMant e m) = e := by
    unfold fp8Exp
    rw [hval, Nat.mod_eq_of_lt hlt128]
    rw [Nat.add_comm (e * 8) m]
    rw [Nat.add_mul_div_right m e (by norm_num)]
    rw [Nat.div_eq_of_lt hm]
    omega
  have hmant : fp8Mant (fp8OfExpMant e m) = m := by
    unfold fp8Mant
    rw [hval]
    rw [Nat.mul_comm e 8]
    rw [Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt hm
  unfold fp8ToReal
  rw [hsign, fp8Mag, hexp, hmant]
  rw [ite_eq_right (by omega)]
  ring

/-- Round-to-nearest in one E4M3 normal binade changes a real number by at
most `1/16` of its magnitude.

The hypothesis `x ∈ [scale, 2 * scale - ULP]` keeps `x` in the binade and
avoids the rounding carry into the next exponent.  The code produced by the
rounding is `fp8OfExpMant e m`, where `m` is the rounded mantissa. -/
theorem fp8_e4m3_round_error_bound (e : Nat) (he1 : 1 ≤ e) (he2 : e ≤ 14)
    (x : ℝ) (hlo : fp8Scale e ≤ x)
    (hhi : x ≤ 2 * fp8Scale e - fp8ULP e) :
    let m : ℤ := roundToInt ((x - fp8Scale e) / fp8ULP e)
    |fp8ToReal (fp8OfExpMant e m.toNat) - x| ≤ x / 16 := by
  dsimp only
  set scale : ℝ := fp8Scale e with hscale
  set ulp : ℝ := fp8ULP e with hulp
  have hscale_pos : 0 < scale := by
    rw [hscale]
    unfold fp8Scale
    exact zpow_pos (by norm_num) _
  have hscale_eq : scale = 8 * ulp := by
    rw [hscale, hulp]
    unfold fp8ULP
    ring
  have hulp_pos : 0 < ulp := by
    nlinarith
  have hlo' : scale ≤ x := by simpa [hscale] using hlo
  have hhi' : x ≤ 2 * scale - ulp := by simpa [hscale, hulp] using hhi
  set r : ℝ := (x - scale) / ulp with hr
  have hrlo : 0 ≤ r := by
    rw [hr]
    exact div_nonneg (by linarith) (le_of_lt hulp_pos)
  have hrhi : r ≤ 7 := by
    rw [hr, div_le_iff₀ hulp_pos]
    nlinarith
  set m : ℤ := roundToInt r with hm
  have hmb := roundToInt_mem hrlo hrhi
  have hm0 : 0 ≤ m := by simpa [hm] using hmb.1
  have hm7 : m ≤ 7 := by simpa [hm] using hmb.2
  have hm_toNat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
  have hm8 : m.toNat < 8 := by
    have : (m.toNat : ℤ) ≤ 7 := by simpa [hm_toNat] using hm7
    omega
  have hdec := fp8ToReal_ofExpMant e m.toNat he1 (by omega) hm8
  have hdec' : fp8ToReal (fp8OfExpMant e m.toNat) =
      scale * (1 + (m.toNat : ℝ) / 8) := by
    simpa [scale] using hdec
  have hcast : (m.toNat : ℝ) = (m : ℝ) := by
    exact_mod_cast hm_toNat
  have hxr : x = scale + r * ulp := by
    rw [hr]
    field_simp
    ring
  have hdecomp : fp8ToReal (fp8OfExpMant e m.toNat) - x =
      ulp * ((m : ℝ) - r) := by
    rw [hdec', hxr, hcast]
    rw [hscale_eq]
    ring
  have hround : |(m : ℝ) - r| ≤ 1 / 2 := by
    simpa [hm] using roundToInt_error r
  rw [hdecomp, abs_mul, abs_of_pos hulp_pos]
  have hstep : ulp * |(m : ℝ) - r| ≤ ulp / 2 := by
    nlinarith
  have hrel : ulp / 2 ≤ x / 16 := by
    nlinarith
  linarith

end

end SilicaMine.Approx
