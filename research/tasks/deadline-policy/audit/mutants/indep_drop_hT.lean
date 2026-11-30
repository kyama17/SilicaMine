import SilicaMine.Approx.DeadlinePolicy

/-!
# Independent mutant `indep_drop_hT` — MUST FAIL

Authored at Stage 4 by the reviewer from `contract.json` alone (not from the
proof).

Misreading under test: the headline read as an unconditional equivalence, i.e.
the hypothesis `hT : 0 < T` of

```
theorem policy_crossover_iff {v : ℝ≥0} {η m : ℝ} {n T : ℕ}
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) (hn : 0 < n) (hm : 0 < m) (hT : 0 < T) :
    Is24Optimal v η m n T ↔ (T : ℝ) * (maskConst * m ^ 2) ≤ crossoverBudget v η n
```

dropped as a formality, so that the `mp` direction holds at `T = 0` (`hT` is
`0 < T`, so `T = 0` is the one excluded value).

Refuting values (frozen definitions, `T = 0`): `v = 1/2`,
`η = 2 exp(-10)`, `n = 1`, `m = 1/2`.

* Right-hand side: `0 * (maskConst * (1/2)^2) = 0 ≤ crossoverBudget = 10`, true.
* Left-hand side: the frozen `scoreRadius` divides by `T`, and `10 / 0 = 0` in
  `ℝ`, so `scoreRadius … 0 = √0 = 0`.  Hence `Is24Optimal … 0` reads
  `0 + 1/2 ≤ 0`, which is false.

So `Is24Optimal v η m n 0` is false while the threshold inequality is true: the
implication below is refuted and must not typecheck.  (The contract's
`derivation` says exactly this: `T = 0` is excluded because the frozen radius
reads as perfect accuracy there.)

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/

open scoped NNReal

open SilicaMine.Approx

namespace DeadlinePolicyMutantDropHT

/-- Deliberately false: the `mp` direction of the headline without `0 < T`, at
`T = 0`.  The goal left at the end is `0 + 1 / 2 ≤ 0`, which `norm_num` reduces
to `False`. -/
theorem indep_drop_hT
    (h : (0 : ℝ) * (maskConst * ((1 / 2 : ℝ) ^ 2)) ≤
      crossoverBudget (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1) :
    Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 0 := by
  -- The frozen radius divides by the round count, and `10 / 0 = 0` in `ℝ`.
  have hz : scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 0 = 0 := by
    unfold scoreRadius srRadius
    simp
  unfold Is24Optimal
  simp only [show (2 * 0 : ℕ) = 0 by norm_num, hz]
  -- goal: `0 + 1 / 2 ≤ 0`.
  norm_num

end DeadlinePolicyMutantDropHT
