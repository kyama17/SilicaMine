import SilicaMine.Core.ApproxRefinement
import SilicaMine.Arithmetic.Multiplier

/-!
# Refinement link between the approximate and exact multipliers

`SilicaMine.Approx.exactMul` and `SilicaMine.Arithmetic.mul` are two
presentations of the full `2W`-bit product.  After proving them equal, the
truncated multiplier of `SilicaMine.Approx.ApproxMul` is packaged as a
`SeqCircuit` refining the width-generic exact multiplier circuit.
-/

namespace SilicaMine.Arithmetic

open SilicaMine.Core
open SilicaMine.Approx

set_option autoImplicit false

/-- The approximate-exact product word coincides with the width-generic
multiplier output; both hold `a.toNat * b.toNat`. -/
theorem exactMul_eq_mul (W : Nat) (a b : BitVec W) :
    exactMul W a b = mul W a b := by
  apply BitVec.eq_of_toNat_eq
  rw [exactMul_toNat, mul_toNat]

/-- Exact multiplier circuit built from the width-generic `mul`.  It mirrors
`exactMulCircuit`, so that the truncated multiplier can be compared against
the verified Arithmetic multiplier through `ApproxRefines`. -/
def mulCircuit (W : Nat) :
    SeqCircuit (BitVec W × BitVec W) (BitVec W × BitVec W) (BitVec (2 * W)) where
  init := (0, 0)
  next _ i := i
  out s := mul W s.1 s.2

@[simp]
theorem mulCircuit_eval_zero (W : Nat)
    (inp : Nat → BitVec W × BitVec W) :
    (mulCircuit W).eval inp 0 = mul W (0 : BitVec W) (0 : BitVec W) :=
  rfl

@[simp]
theorem mulCircuit_eval_succ (W : Nat)
    (inp : Nat → BitVec W × BitVec W) (t : Nat) :
    (mulCircuit W).eval inp (t + 1) = mul W (inp t).1 (inp t).2 := by
  rw [SeqCircuit.eval, SeqCircuit.run_succ]
  rfl

/-- The truncated multiplier refines the width-generic exact multiplier with
the uniform bound `truncMulErrorBound W K`. -/
theorem truncMul_approxRefines_mul (W K : Nat) :
    ApproxRefines
      (fun x : BitVec (2 * W) => (x.toNat : ℝ))
      (fun x : BitVec (2 * W) => (x.toNat : ℝ))
      (truncMulErrorBound W K)
      (truncMulCircuit W K) (mulCircuit W) := by
  intro inp t
  cases t with
  | zero =>
      simpa [mulCircuit_eval_zero, truncMulCircuit_eval_zero, exactMul_eq_mul]
        using truncMul_pointwise_error W K (0 : BitVec W) (0 : BitVec W)
  | succ t =>
      simpa [mulCircuit_eval_succ, truncMulCircuit_eval_succ, exactMul_eq_mul]
        using truncMul_pointwise_error W K (inp t).1 (inp t).2

/-- The exact multiplier circuit refines itself with zero error. -/
theorem mulCircuit_approxRefines_refl (W : Nat) :
    ApproxRefines
      (fun x : BitVec (2 * W) => (x.toNat : ℝ))
      (fun x : BitVec (2 * W) => (x.toNat : ℝ))
      0 (mulCircuit W) (mulCircuit W) :=
  approxRefines_refl _ 0 le_rfl (mulCircuit W)

end SilicaMine.Arithmetic
