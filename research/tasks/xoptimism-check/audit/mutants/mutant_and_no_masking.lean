/-
MUTANT (must be rejected): `andA` without the masking rule.

The real transfer returns `cst false` whenever either operand is `cst false`,
even if the other operand is `top`.  This mutant only masks when both operands
are constants, so `cst false & top` becomes `top`.

Kill: the precision witness `taint (.and (.lit .zero) (.lit .x)) = .cst false`.
The real checker returns `cst false`; the mutant returns `top`, so the theorem
below fails to compile.  This is a *precision* mutant: it stays sound and is
killed by the specification of the checker, not by `taint_sound`.
-/
import SilicaMine.Spec.XOptimismCheck

set_option autoImplicit false

namespace SilicaMine.Spec

/-- Mutant `and`: masks only when both operands are known constants. -/
def andA_mut : Dom → Dom → Dom
  | .cst false, .cst _ => .cst false
  | .cst _, .cst false => .cst false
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

/-- The kill: the masking precision witness. -/
theorem mutant_and_no_masking :
    taint_mut (.and (.lit .zero) (.lit .x)) = .cst false := by
  decide

end SilicaMine.Spec
