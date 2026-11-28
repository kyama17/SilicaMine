import SilicaMine.Arithmetic.MulRefinement

/-!
# Vacuity witnesses for `arith-mul-refinement`

The refinement statement must be non-vacuous: the budget is a positive real,
the two circuits compute different values on a concrete input, and the theorem
instantiates at a concrete width.  All proofs are closed computations or
direct instantiations.
-/

namespace SilicaMine.Arithmetic

open SilicaMine.Core
open SilicaMine.Approx

/-- The budget at `W = 4, K = 1` is `(16 + 16) * 2 + 4 = 68`. -/
example : truncMulErrorBound 4 1 = 68 := by
  norm_num [truncMulErrorBound]

/-- The budget is strictly positive, so the refinement is not a zero-error
claim. -/
example : 0 < truncMulErrorBound 4 1 := by
  norm_num [truncMulErrorBound]

/-- The refinement theorem instantiates at `W = 4, K = 1`. -/
example :
    ApproxRefines (fun x : BitVec 8 => (x.toNat : ℝ))
      (fun x : BitVec 8 => (x.toNat : ℝ)) (truncMulErrorBound 4 1)
      (truncMulCircuit 4 1) (mulCircuit 4) :=
  truncMul_approxRefines_mul 4 1

/-- On the unit case `3 * 5`, the truncated datapath returns 8 while the exact
one returns 15; the error 7 is below the budget 68. -/
example : ((approxMul 4 1 3#4 5#4).toNat : ℝ) = 8 := by
  norm_num [approxMul, approxMulNat]

example : ((exactMul 4 3#4 5#4).toNat : ℝ) = 15 := by
  norm_num [exactMul]

example :
    |((approxMul 4 1 3#4 5#4).toNat : ℝ) -
      ((exactMul 4 3#4 5#4).toNat : ℝ)| ≤ truncMulErrorBound 4 1 :=
  truncMul_pointwise_error 4 1 3#4 5#4

/-- The exact circuit refines itself with zero error at a concrete width. -/
example :
    ApproxRefines (fun x : BitVec 8 => (x.toNat : ℝ))
      (fun x : BitVec 8 => (x.toNat : ℝ)) 0 (mulCircuit 4) (mulCircuit 4) :=
  mulCircuit_approxRefines_refl 4

end SilicaMine.Arithmetic
