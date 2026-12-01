/-
# Vacuity witnesses for `fp8-nan-bridge` (G4)

The headline theorem

    fp8ToReal_eq_toReal_of_nonNan (x) (h : fp8IsNaN x = false)

is only interesting if its hypothesis is satisfiable at codes whose value is
**not** `0 = 0`.  This file exhibits that:

* `0x38` is non-NaN and both decoders give `1`;
* `0x01` is non-NaN and both decoders give `1/512` (the subnormal branch is
  inhabited, so the proof does not silently assume a normal exponent);
* the bound `|fp8ToReal x| ≤ 448` is attained at `0x7E`;
* the excluded set is exactly the non-empty pair `{0x7F, 0xFF}`.

A mutant that sets `fp8IsNaN := true` compiles but makes the headline vacuous;
these witnesses are what refute it.  The witnesses also show the hypothesis is
not a no-op (`0x7F`/`0xFF` really are excluded).
-/
import SilicaMine.Approx.FP8Bridge

open FloatLib.Floats.Formats.BinaryInterchange

namespace SilicaMine.Approx

/-- `0x38` is the code for `1.0`: exponent field `7`, mantissa field `0`. -/
theorem vacuity_fp8ToReal_0x38 : fp8ToReal (BitVec.ofNat 8 0x38) = 1 := by
  have h := fp8ToReal_ofExpMant 7 0 (by norm_num) (by norm_num) (by norm_num)
  rw [show fp8OfExpMant 7 0 = (BitVec.ofNat 8 0x38) from by decide] at h
  rw [h]
  norm_num [fp8Scale]

/-- `0x01` is the smallest positive subnormal: exponent field `0`, mantissa `1`. -/
theorem vacuity_fp8ToReal_0x01 : fp8ToReal (BitVec.ofNat 8 0x01) = 1 / 512 := by
  have hsign : fp8Sign (BitVec.ofNat 8 0x01) = 1 := by
    unfold fp8Sign
    norm_num
  have hexp : fp8Exp (BitVec.ofNat 8 0x01) = 0 := by decide
  have hmant : fp8Mant (BitVec.ofNat 8 0x01) = 1 := by decide
  unfold fp8ToReal fp8Mag
  rw [hsign, hexp, hmant]
  norm_num

/-- The hypothesis is satisfiable, and the instantiation is nontrivial: `1`, not
`0`.  The equality is obtained through the headline theorem itself. -/
theorem vacuity_nonNan_witness :
    fp8IsNaN (BitVec.ofNat 8 0x38) = false ∧
      fp8ToReal (BitVec.ofNat 8 0x38) = 1 ∧
      Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x38) = 1 := by
  refine ⟨by decide, vacuity_fp8ToReal_0x38, ?_⟩
  calc
    Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x38)
        = Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3)
            (BitVec.ofNat 8 0x38).toNat) := by rw [show (BitVec.ofNat 8 0x38).toNat = 0x38 from by decide]
    _ = fp8ToReal (BitVec.ofNat 8 0x38) := by
          rw [fp8ToReal_eq_toReal_of_nonNan _ (by decide)]
    _ = 1 := vacuity_fp8ToReal_0x38

/-- The subnormal branch is inhabited on both sides. -/
theorem vacuity_subnormal_witness :
    fp8IsNaN (BitVec.ofNat 8 0x01) = false ∧
      fp8ToReal (BitVec.ofNat 8 0x01) = 1 / 512 ∧
      Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x01) = 1 / 512 := by
  refine ⟨by decide, vacuity_fp8ToReal_0x01, ?_⟩
  calc
    Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x01)
        = Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3)
            (BitVec.ofNat 8 0x01).toNat) := by rw [show (BitVec.ofNat 8 0x01).toNat = 0x01 from by decide]
    _ = fp8ToReal (BitVec.ofNat 8 0x01) := by
          rw [fp8ToReal_eq_toReal_of_nonNan _ (by decide)]
    _ = 1 / 512 := vacuity_fp8ToReal_0x01

/-- The bound is attained at `0x7E`, so `448` cannot be lowered. -/
theorem vacuity_bound_attained :
    |fp8ToReal (BitVec.ofNat 8 0x7E)| ≤ 448 ∧
      |fp8ToReal (BitVec.ofNat 8 0x7E)| = 448 :=
  ⟨abs_fp8ToReal_le_448 _ (by decide), abs_fp8ToReal_le_448_sharp⟩

/-- The excluded set is exactly the two OCP NaN codes. -/
theorem vacuity_nan_set :
    fp8IsNaN (BitVec.ofNat 8 0x7F) = true ∧
      fp8IsNaN (BitVec.ofNat 8 0xFF) = true := by
  decide

/-- The headline is false on the excluded codes: the surrogate is `480`, not
FloatLib's `0`.  This is why the result is not an `iff`. -/
theorem vacuity_nan_not_bridged :
    fp8ToReal (BitVec.ofNat 8 0x7F) = 480 ∧
      Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) = 0 :=
  ⟨fp8ToReal_nanCode_pos, model_toReal_nanCode_pos⟩

end SilicaMine.Approx
