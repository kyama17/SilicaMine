import SilicaMine.Approx.MXFP8Systolic

/-!
# Vacuity witness for `mxfp8-systolic-e2e`

A concrete, non-degenerate instantiation of the unified MXFP8 systolic theory.

We use one PE (`N = 1`) and block length one (`k = 1`).  The single FP8 E4M3
element is the word for `1.0` (exponent field `7`, mantissa `0`), the shared
E8M0 scale is exponent field `127` (so `e8m0ToReal = 1`), the true activation
and weight are both `1.0`, and the local MAC operator adds a constant `1/4`.
Thus the MXFP8 quantization error is zero but the PE arithmetic error is
strictly positive, so the resulting bounds are nontrivial:

* `peStepErr = stepErr = 1/4`;
* the leaky bound with `α = 1/2` is `1/2`;
* the outlier `s_before = 127 → s_after = 128` has scale factor `2`.
-/

namespace MXFP8SystolicAudit

open SilicaMine.Approx
open SilicaMine.Core

/-- E4M3 code for `1.0`: exponent field `7`, mantissa `0`. -/
def oneWord : BitVec 8 := fp8OfExpMant 7 0

/-- E8M0 exponent field `127`, i.e. unbiased exponent `0`. -/
def unitScaleWord : BitVec 8 := BitVec.ofNat 8 127

/-- An MXFP8 block with unit scale and all payloads equal to `1.0`. -/
def unitBlock : MXBlock 1 where
  scale := unitScaleWord
  elems := fun _ => oneWord

theorem unitScaleWord_val : e8m0ToReal unitScaleWord = 1 := by
  unfold unitScaleWord e8m0ToReal
  norm_num

theorem oneWord_val : fp8ToReal oneWord = 1 := by
  unfold oneWord
  rw [fp8ToReal_ofExpMant 7 0 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [fp8Scale]

theorem unitBlock_elem (i : Fin 1) : mxElemToReal unitBlock i = 1 := by
  fin_cases i
  simp [mxElemToReal, unitBlock, unitScaleWord_val, oneWord_val]

/-- A MAC operator whose local error is exactly `1/4` on every call. -/
noncomputable def unitMacErr : ℝ → ℝ → ℝ → ℝ := fun acc x w => acc + x * w + 1 / 4

theorem unitMacErr_local :
    ∀ acc x w : ℝ, |peLocalError unitMacErr acc x w| ≤ 1 / 4 := by
  intro acc x w
  unfold peLocalError unitMacErr
  norm_num

/-- Stationary weights: one PE whose block is `unitBlock` and whose true
weight vector is `1.0`. -/
def unitWeights : MXWeights 1 1 where
  block := fun _ => unitBlock
  real := fun _ _ => 1

theorem unitWeights_admissible : MXWeightAdmissible unitWeights 1 0 1 where
  scale_le := by
    intro j
    fin_cases j
    change e8m0ToReal unitScaleWord ≤ 1
    rw [unitScaleWord_val]
  real_bounded := by
    intro j l
    fin_cases j
    fin_cases l
    norm_num [unitWeights, unitBlock, unitScaleWord_val]
  quant_error := by
    intro j l
    fin_cases j
    fin_cases l
    simp [unitWeights, unitBlock_elem]

/-- A firing admissible input. -/
def unitInput : MXAdmissibleInput 1 1 0 1 where
  valid := true
  ready := true
  actBlock := unitBlock
  actReal := fun _ => 1
  scale_le := by
    change e8m0ToReal unitScaleWord ≤ 1
    rw [unitScaleWord_val]
  real_bounded := by
    intro l
    fin_cases l
    norm_num [unitBlock, unitScaleWord_val]
  quant_error := by
    intro l
    fin_cases l
    rw [unitBlock_elem]
    norm_num

/-- A stalled admissible input. -/
def stallInput : MXAdmissibleInput 1 1 0 1 where
  valid := false
  ready := true
  actBlock := unitBlock
  actReal := fun _ => 1
  scale_le := by
    change e8m0ToReal unitScaleWord ≤ 1
    rw [unitScaleWord_val]
  real_bounded := by
    intro l
    fin_cases l
    norm_num [unitBlock, unitScaleWord_val]
  quant_error := by
    intro l
    fin_cases l
    rw [unitBlock_elem]
    norm_num

/-- The constant firing input stream. -/
def unitStream : Nat → MXAdmissibleInput 1 1 0 1 := fun _ => unitInput

/-! ### Non-triviality of the numeric bounds -/

example : peStepErr 1 1 1 1 1 0 0 (1 / 4) = 1 / 4 := by
  norm_num [peStepErr]

example : stepErr 1 1 1 1 1 1 0 0 (1 / 4) = 1 / 4 := by
  norm_num [stepErr, peStepErr]

example : stepErr 1 1 1 1 1 1 0 0 (1 / 4) / (1 - 1 / 2) = 1 / 2 := by
  norm_num [stepErr, peStepErr]

example :
    outlierScaleFactor (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) = 2 := by
  unfold outlierScaleFactor e8m0ToReal
  norm_num

/-! ### L2: stall invariance -/

example :
    (exactSystolic 1 0 1 unitWeights).next (fun _ : Fin 1 => 0) stallInput =
        (fun _ : Fin 1 => 0) ∧
      (approxSystolic 1 0 1 unitMacErr unitWeights).next
          (fun _ : Fin 1 => 0) stallInput = (fun _ : Fin 1 => 0) ∧
      (exactMXStage 1 0 1 unitWeights).next (fun _ : Fin 1 => 0) stallInput =
        (fun _ : Fin 1 => 0) ∧
      (approxMXStage 1 0 1 unitMacErr unitWeights).next
          (fun _ : Fin 1 => 0) stallInput = (fun _ : Fin 1 => 0) :=
  mxfp8_systolic_stall_invariance 1 0 1 unitMacErr unitWeights
    (fun _ => 0) stallInput rfl

/-! ### L3: single active-beat error -/

example :
    |(approxSystolic 1 0 1 unitMacErr unitWeights).next
        (fun _ : Fin 1 => 0) unitInput 0 -
      (exactSystolic 1 0 1 unitWeights).next
        (fun _ : Fin 1 => 0) unitInput 0| ≤
      peStepErr 1 1 1 1 1 0 0 (1 / 4) :=
  mxfp8_systolic_step_error 1 0 1 unitMacErr unitWeights
    (fun _ : Fin 1 => 0) unitInput 1 0 (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    unitMacErr_local unitWeights_admissible rfl 0

/-! ### T1: accumulated error -/

example :
    |(approxSystolic 1 0 1 unitMacErr unitWeights).eval unitStream 2 -
      (exactSystolic 1 0 1 unitWeights).eval unitStream 2| ≤
      (mxActiveCount unitStream 2 : ℝ) * stepErr 1 1 1 1 1 1 0 0 (1 / 4) :=
  mxfp8_systolic_accum_error 1 0 1 unitMacErr unitWeights unitStream 2
    1 0 (1 / 4) 1
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    unitMacErr_local unitWeights_admissible

/-! ### T2: contractive leaky `ApproxRefines` -/

theorem leaky_witness :
    ApproxRefines (fun x : ℝ => x) (fun x : ℝ => x)
      (stepErr 1 1 1 1 1 1 0 0 (1 / 4) / (1 - 1 / 2))
      ((approxMXStage 1 0 1 unitMacErr unitWeights).seq
        (leakyFeedbackCircuit (1 / 2) 0))
      ((exactMXStage 1 0 1 unitWeights).seq
        (leakyFeedbackCircuit (1 / 2) 0)) :=
  mxfp8_systolic_leaky_approxRefines 1 0 1 unitMacErr unitWeights
    1 0 (1 / 4) 1 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    unitMacErr_local unitWeights_admissible

example :
    |(((approxMXStage 1 0 1 unitMacErr unitWeights).seq
          (leakyFeedbackCircuit (1 / 2) 0)).eval unitStream 3) -
      (((exactMXStage 1 0 1 unitWeights).seq
          (leakyFeedbackCircuit (1 / 2) 0)).eval unitStream 3)| ≤ 1 / 2 := by
  have h := leaky_witness unitStream 3
  have hb : stepErr 1 1 1 1 1 1 0 0 (1 / 4) / (1 - 1 / 2) = 1 / 2 := by
    norm_num [stepErr, peStepErr]
  rw [hb] at h
  exact h

/-! ### T3: outlier impact -/

example :
    stepErr 1 1 1 (e8m0ToReal (BitVec.ofNat 8 128)) 1 1 0 0 (1 / 4) =
        stepErr 1 1 1
          (outlierScaleFactor (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) *
            e8m0ToReal (BitVec.ofNat 8 127)) 1 1 0 0 (1 / 4) ∧
      mxStep (BitVec.ofNat 8 128) 7 =
        outlierScaleFactor (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) *
          mxStep (BitVec.ofNat 8 127) 7 :=
  mxfp8_systolic_outlier_impact 1 1 1
    (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) 1 1 0 0 (1 / 4) 7

example :
    mxStep (BitVec.ofNat 8 128) 7 =
      2 * mxStep (BitVec.ofNat 8 127) 7 := by
  have h := (mxfp8_systolic_outlier_impact 1 1 1
    (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) 1 1 0 0 (1 / 4) 7).2
  have hfac : outlierScaleFactor (BitVec.ofNat 8 127) (BitVec.ofNat 8 128) = 2 := by
    unfold outlierScaleFactor e8m0ToReal
    norm_num
  rw [hfac] at h
  exact h

end MXFP8SystolicAudit
