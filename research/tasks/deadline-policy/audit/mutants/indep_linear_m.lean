import SilicaMine.Approx.DeadlinePolicy

/-!
# Independent mutant `indep_linear_m` — MUST FAIL

Authored at Stage 4 by the reviewer from `contract.json` alone (not from the
proof).

Misreading under test: the threshold read as **linear** in the mask term, i.e.

```
T * (maskConst * m) ≤ crossoverBudget v η n
```

instead of the frozen `T * (maskConst * m ^ 2) ≤ crossoverBudget v η n`.  The
derivation squares a nonnegative inequality, so the linear form is a plausible
hand-transcription of "the mask error enters the budget" that is off by a factor
`m` (here `m = 1/2`, so the linear form is *twice* as strict).

Refuting values: `v = 1/2`, `η = 2 exp(-10)` (so `K = 10`), `n = 1`, `m = 1/2`,
`T = 2`.

* Truth: `2 * (6 + 4√2) * (1/2)^2 = 3 + 2√2 ≈ 5.828 ≤ 10`, so
  `Is24Optimal` holds — the radii are `√(10/4) + 1/2 = 2.081 ≤ √(10/2) = 2.236`.
* Mutant: `2 * (6 + 4√2) * (1/2) = 6 + 4√2 ≈ 11.657 ≤ 10` is false.

`lake env lean` must exit non-zero; the audit counts this file as killed.  The
last goal is the mutant threshold `2 * (maskConst * (1/2)) ≤ crossoverBudget`,
i.e. `6 + 4√2 ≤ 10`, which is false because `√2 > 1`; `nlinarith` reports
`linarith failed to find a contradiction` on it (none exists — the mutant
inequality is refuted, not proved).
-/

open scoped NNReal

open SilicaMine.Approx

namespace DeadlinePolicyMutantLinearM

/-- The true side is inhabited at `T = 2`, from the frozen headline. -/
theorem h24 :
    Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 2 := by
  rw [policy_crossover_iff (by norm_num) (by positivity) eta_lt_one (by norm_num)
    (by norm_num) (by norm_num)]
  unfold crossoverBudget maskConst
  push_cast
  rw [log_witness]
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  nlinarith

/-- Deliberately false: the headline with `m` in place of `m ^ 2`, at `T = 2`. -/
theorem indep_linear_m :
    Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 2 ↔
      (2 : ℝ) * (maskConst * (1 / 2 : ℝ)) ≤
        crossoverBudget (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 := by
  constructor
  · intro _
    -- goal: `6 + 4√2 ≤ 10`, false since `1 < √2`.
    unfold crossoverBudget maskConst
    push_cast
    rw [log_witness]
    have h2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
      norm_num
    push_cast
    nlinarith
  · intro _
    exact h24

end DeadlinePolicyMutantLinearM
