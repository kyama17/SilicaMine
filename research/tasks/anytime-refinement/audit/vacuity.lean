import SilicaMine.Approx.AnytimeRefinement

set_option autoImplicit false

/-!
# Vacuity witnesses for `anytime-refinement`

The concrete instance is the affine contraction `x ↦ x/2 + 1` with fixed point
`2`.  Starting at `0`, the iterates are `0, 1, 3/2, 7/4, …` and the errors are
`2, 1, 1/2, 1/4, …`.  The residual test with threshold `1/4` fires at `3/2`
(the next iterate is `7/4`), so the early exit really is data dependent.  The
last example is the contract theorem at this instance.
-/

namespace SilicaMine.Approx

/-- The affine instance is a contraction with modulus `1/2`. -/
example : Contraction (affine (1 / 2) 1) (1 / 2) :=
  affine_contraction (by norm_num) (by norm_num)

/-- Its fixed point is `2`. -/
example : affine (1 / 2) 1 2 = 2 := by norm_num [affine]

/-- Two iterates from `0` give `3/2`. -/
example : iterate (affine (1 / 2) 1) 2 0 = 3 / 2 := by norm_num [iterate, affine]

/-- The geometric error bound is attained: `1/2 = (1/2)^2 * 2`. -/
example : |iterate (affine (1 / 2) 1) 2 0 - 2| = (1 / 2 : ℝ) ^ 2 * |0 - 2| := by
  norm_num [iterate, affine]

/-- The residual certificate at `3/2`: the step is `1/4`, so `7/4` is within
`1/2` of the fixed point. -/
example : |affine (1 / 2) 1 (3 / 2) - (3 / 2)| ≤ (1 - 1 / 2 : ℝ) * (1 / 2) := by
  norm_num [affine]

example : |affine (1 / 2) 1 (3 / 2) - 2| ≤ (1 / 2 : ℝ) :=
  residual_error (f := affine (1 / 2) 1) (α := 1 / 2) (x := 3 / 2) (δ := 1 / 2)
    (affine_contraction (by norm_num) (by norm_num)) (by norm_num [affine])
    (by norm_num [affine])

/-- The early-exit loop from `0` with fuel 4 stops after three steps at `7/4`. -/
example : runResidual (affine (1 / 2) 1) (1 / 4) 4 0 = (7 / 4, 3) := by
  norm_num [runResidual, affine]

/-- It uses no more than its fuel. -/
example : (runResidual (affine (1 / 2) 1) (1 / 4) 4 0).2 ≤ 5 :=
  runResidual_snd_le _ _ _ _

/-- The contract theorem at `k = 4`, deadline `10`, two cycles per step and
error budget `1/2`: the loop fits the deadline and meets the budget. -/
example : 2 * (runResidual (affine (1 / 2) 1) (1 / 4) 4 0).2 ≤ 10 ∧
    |(runResidual (affine (1 / 2) 1) (1 / 4) 4 0).1 - 2| ≤ (1 / 2 : ℝ) :=
  earlyExit_deadline (f := affine (1 / 2) 1) (α := 1 / 2) (xstar := 2)
    (thr := 1 / 4) (δ := 1 / 2)
    (affine_contraction (by norm_num) (by norm_num)) (by norm_num [affine])
    (by norm_num [affine]) (fun _ => 1 / 2) 4 10 2 0 (by norm_num) (by norm_num)

end SilicaMine.Approx
