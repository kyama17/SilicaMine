/-
INDEPENDENT MUTANT (reviewer-authored at Stage 4, from the contract only;
must be rejected).

The contract fixes the masking rows "0 & X = 0, 1 | X = 1" in *both* operand
positions.  This mutant keeps the left-hand row (`cst false` on the left) but
drops the right-hand row, so `X & 0` is no longer recognised as `0`.

Refuting expression: `lit X & lit 0`.  The real checker returns `cst false`
(masking), hence accepts it; the mutant returns `top` and rejects it.  The
mutant remains *sound* (it over-approximates), so the kill is by the precision
specification, not by `taint_sound`: the theorem below is the contract's
stated transfer-table obligation and fails to compile.
-/
import SilicaMine.Spec.XOptimismCheck

set_option autoImplicit false

namespace SilicaMine.Spec

/-- Mutant `and`: keeps only the left-hand masking row. -/
def andA_mut : Dom → Dom → Dom
  | .cst false, _ => .cst false
  | .cst true, d => d
  | d, .cst true => d
  | .taint, .taint => .taint
  | _, _ => .top

/-- Mutant abstract evaluation: real transfers except `andA_mut`. -/
def absE_mut : Expr → (Nat → Dom) → Dom
  | .lit .zero, _ => .cst false
  | .lit .one, _ => .cst true
  | .lit _, _ => .top
  | .var n, ρA => ρA n
  | .and a b, ρA => andA_mut (absE_mut a ρA) (absE_mut b ρA)
  | .or a b, ρA => orA (absE_mut a ρA) (absE_mut b ρA)
  | .not a, ρA => notA (absE_mut a ρA)
  | .mux c t f, ρA =>
      muxA (absE_mut c ρA) (absE_mut t ρA) (absE_mut f ρA) (Expr.eq t f)

/-- Mutant checker. -/
def taint_mut (e : Expr) : Dom := absE_mut e (fun _ => .taint)

/-- The kill: the right-hand masking row `X & 0 = 0`. -/
theorem indep_and_right_masking :
    taint_mut (.and (.lit .x) (.lit .zero)) = .cst false := by
  decide

end SilicaMine.Spec
