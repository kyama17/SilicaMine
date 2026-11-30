import SilicaMine.Approx.DeadlinePolicy

/-!
# Mutant `mutant_budget_no_union`: the budget drops the union bound

Buggy claim: `crossoverBudget v η n = 2 v log(2/η)` instead of
`2 v log(2n/η)`, i.e. the `η ↦ η/n` union bound over the `n` logits is omitted.

Refuted at `v = 1`, `η = 2 exp(-10)`, `n = 4`, `m = 1/2`, `T = 7`: the true
budget is `2 (10 + log 4) = 22.77`, so `7 · 11.657 · 0.25 = 20.40 ≤ 22.77` and
`Is24Optimal` is true, while the mutant budget `2 · 10 = 20` makes
`20.40 ≤ 20` false.

This file MUST fail to typecheck: the failing goal is `20.40 ≤ 20`, i.e.
`7 · (6 + 4√2) / 4 ≤ 20`, false since `7 · (6 + 4√2) / 4 > 20`.
-/

open scoped NNReal

open SilicaMine.Approx

namespace DeadlinePolicyMutantBudgetNoUnion

/-- Buggy instance: the headline with `log(2/η)` in place of `log(2n/η)`, at
`n = 4`, `T = 7`. -/
theorem mutant_budget_no_union :
    Is24Optimal (1 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 4 7 ↔
      (7 : ℝ) * (maskConst * ((1 / 2 : ℝ) ^ 2)) ≤
        2 * (1 : ℝ) * Real.log (2 / (2 * Real.exp (-10))) := by
  -- The true union-bound budget is `2 (log 4 + 10) = 22.77`, so 2:4 wins.
  have h24 : Is24Optimal (1 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 4 7 := by
    rw [policy_crossover_iff (by norm_num) (by positivity) eta_lt_one (by norm_num)
      (by norm_num) (by norm_num)]
    have hlog4 : Real.log (2 * (4 : ℝ) / (2 * Real.exp (-10))) = Real.log 4 + 10 := by
      have h : 2 * (4 : ℝ) / (2 * Real.exp (-10)) = 4 * Real.exp 10 := by
        rw [Real.exp_neg]
        field_simp
      rw [h, Real.log_mul (by norm_num) (Real.exp_ne_zero 10), Real.log_exp]
    unfold crossoverBudget
    push_cast
    rw [hlog4]
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hlog4' : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h2 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    push_cast
    rw [hlog4']
    unfold maskConst
    nlinarith
  constructor
  · intro _
    -- The mutant budget `2 log(2/η) = 20` makes the threshold false.
    rw [show (2 : ℝ) / (2 * Real.exp (-10)) = 2 * (1 : ℝ) / (2 * Real.exp (-10)) by ring,
      log_witness]
    unfold maskConst
    have h2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      norm_num
    push_cast
    -- goal: `7 · (6 + 4√2) / 4 ≤ 20`, false since the left side is `20.40`.
    nlinarith [h2]
  · intro _
    exact h24

end DeadlinePolicyMutantBudgetNoUnion
