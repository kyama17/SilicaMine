import SilicaMine.Approx.DeadlinePolicy

/-!
# Mutant `mutant_reversed`: the threshold inequality read backwards

Buggy claim: `Is24Optimal v η m n T ↔ crossoverBudget v η n ≤ T · (maskConst · m²)`
instead of the frozen `T · (maskConst · m²) ≤ crossoverBudget`.

Refuted at `v = 1/2`, `η = 2 exp(-10)`, `n = 1`, `m = 1/2`, `T = 1`:
`crossoverBudget = 10` and `maskConst · m² = 1.5 + √2 ≈ 2.914`, so the true
threshold `2.914 ≤ 10` holds and `Is24Optimal` is true (`√5 + 1/2 = 2.736 <
√10 = 3.162`, the frozen `sparse_witness`), while the reversed inequality
`10 ≤ 2.914` is false.

This file MUST fail to typecheck: the failing goal is `10 ≤ 1.5 + √2`.
-/

open scoped NNReal

open SilicaMine.Approx

namespace DeadlinePolicyMutantReversed

/-- Buggy instance: the headline with the threshold inequality reversed, at the
contract's sparse witness. -/
theorem mutant_reversed :
    Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 1 ↔
      crossoverBudget (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 ≤
        (1 : ℝ) * (maskConst * ((1 / 2 : ℝ) ^ 2)) := by
  have h24 : Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 1 :=
    le_of_lt sparse_witness
  constructor
  · intro _
    unfold crossoverBudget
    push_cast
    rw [log_witness]
    unfold maskConst
    have h2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    norm_num
    -- goal: `10 ≤ 1.5 + sqrt 2`, which is false; the bound below confirms the
    -- negation, so `nlinarith` cannot close the false goal.
    nlinarith [h2]
  · intro _
    exact h24

end DeadlinePolicyMutantReversed
