import SilicaMine.Approx.DeadlinePolicy

/-!
# Mutant `mutant_const_62`: the crossover constant hand-expanded as `6 + 2√2`

Buggy claim: `maskConst = 6 + 2√2 = (1 + √2)²` instead of `6 + 4√2 =
(2 + √2)² = 2 (1 + √2)²`.  The cross factor `2` is dropped.

Refuted at `v = 1/2`, `η = 2 exp(-10)`, `n = 1`, `m = 1/2`, `T = 4`: the true
threshold is `4 · 11.657 · 0.25 = 11.657 > 10`, so `Is24Optimal` is false, while
the mutant threshold `4 · 8.828 · 0.25 = 8.828 ≤ 10` would make it true.

This file MUST fail to typecheck: the failing goal is `6 + 4√2 ≤ 10`, which is
false (`6 + 4√2 ≈ 11.657`).
-/

open scoped NNReal

open SilicaMine.Approx

namespace DeadlinePolicyMutantConst62

/-- Buggy instance: the headline with `6 + 2√2` in place of `maskConst`, at
`T = 4`. -/
theorem mutant_const_62 :
    Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 4 ↔
      (4 : ℝ) * ((6 + 2 * Real.sqrt 2) * ((1 / 2 : ℝ) ^ 2)) ≤
        crossoverBudget (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 := by
  -- The mutant right-hand side is true: `8.828 ≤ 10`.
  have hR : (4 : ℝ) * ((6 + 2 * Real.sqrt 2) * ((1 / 2 : ℝ) ^ 2)) ≤
      crossoverBudget (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 := by
    unfold crossoverBudget
    push_cast
    rw [log_witness]
    have h2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    nlinarith [h2]
  refine ⟨fun _ => hR, ?_⟩
  intro _
  -- The mutant equivalence therefore forces `Is24Optimal` at `T = 4`, whose
  -- true threshold is `6 + 4√2 ≈ 11.657 > 10`.
  rw [policy_crossover_iff (by norm_num) (by positivity) eta_lt_one (by norm_num)
    (by norm_num) (by norm_num)]
  unfold crossoverBudget
  push_cast
  rw [log_witness]
  unfold maskConst
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  push_cast
  -- goal: `6 + 4√2 ≤ 10`, false (`6 + 4√2 ≈ 11.657`).
  nlinarith [h1]

end DeadlinePolicyMutantConst62
