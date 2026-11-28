import SilicaMine.Approx.MXScale

/-!
# Vacuity witnesses for `mx-scale-policy`

The contract must be satisfiable and non-trivial: the canonical scale satisfies
the policy, a concrete E8M0 scale is admissible, a concrete block does not
saturate, the step bound is strictly positive, and the separation theorem has
a concrete witness.
-/

namespace SilicaMine.Approx

/-- The canonical ceil-power-of-two scale satisfies the policy at `amax = 1`. -/
example : CeilScale 1 (ceilScale 1) :=
  ceilScale_spec (by norm_num)

/-- `1/256 = 2^-8` is an admissible ceil-scale for `amax = 1`. -/
example : CeilScale 1 (1 / 256) := by
  refine ⟨by norm_num, ⟨-8, by norm_num⟩, ?_, ?_⟩
  · norm_num [alignedScale, fp8Max]
  · norm_num [alignedScale, fp8Max]

/-- A two-element block of ones does not saturate under the E8M0 scale. -/
example : ∀ i : Fin 2, |(fun _ : Fin 2 => (1 : ℝ)) i / (1 / 256)| ≤ fp8Max := by
  have hS : CeilScale 1 (1 / 256) := by
    refine ⟨by norm_num, ⟨-8, by norm_num⟩, ?_, ?_⟩
    · norm_num [alignedScale, fp8Max]
    · norm_num [alignedScale, fp8Max]
  exact ceilScale_no_saturation (fun _ : Fin 2 => (1 : ℝ)) (by intro i; norm_num) hS

/-- The step at exponent 0 is strictly below twice the aligned step. -/
example : mxStepR (1 / 256) 0 < 2 * mxStepR (alignedScale 1) 0 :=
  ceilScale_step_lt_two (amax := 1) (S := 1 / 256)
    ⟨by norm_num, ⟨-8, by norm_num⟩, by norm_num [alignedScale, fp8Max],
      by norm_num [alignedScale, fp8Max]⟩ 0

/-- The subnormal-grid error bound is non-trivial. -/
example :
    |subnormalQuantize 1 ((3 : ℝ) / 4 * (1 / 512)) - (3 : ℝ) / 4 * (1 / 512)| ≤
      (1 : ℝ) / 1024 :=
  subnormalQuantize_error 1 ((3 : ℝ) / 4 * (1 / 512)) (by norm_num)

/-- The policy separation theorem has a concrete witness. -/
example : ∃ (Sstar S x : ℝ),
    0 < Sstar ∧ Sstar = alignedScale 1 ∧ CeilScale 1 S ∧
      0 < x ∧ x ≤ 7 * Sstar / 512 ∧
        |subnormalQuantize Sstar x - x| < |subnormalQuantize S x - x| :=
  scale_policy_separation

/-- The scale factor propagates to the block-dot budget. -/
example :
    mxDotBudget 1 (1 / 256) 1 1 1 ((1 : ℝ) / 16) ((1 : ℝ) / 16) <
      2 * mxDotBudget 1 (alignedScale 1) 1 1 1 ((1 : ℝ) / 16) ((1 : ℝ) / 16) :=
  ceilScale_dot_budget_lt_two
    (amax := 1) (Sa := 1 / 256) (Sb := 1) (Ma := 1) (Mb := 1)
    (ea := 1 / 16) (eb := 1 / 16) (k := 1)
    ⟨by norm_num, ⟨-8, by norm_num⟩, by norm_num [alignedScale, fp8Max],
      by norm_num [alignedScale, fp8Max]⟩ (by norm_num) (by norm_num) (by norm_num)

end SilicaMine.Approx
