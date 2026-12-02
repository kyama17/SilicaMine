/-
MUTANT (must be rejected): `mux` returns the first branch when the condition
may be `X`/`Z`.

The real `muxA` uses the syntactic branch-equality flag: with `same = false` it
returns `muxTop t f`, which is `top` when the branches differ.  The mutant
ignores the flag and always returns the true branch for a `top` condition.

Kill: soundness on `mux (lit .x) (lit .one) (lit .zero)`.  The mutant accepts
this expression as `cst true`, but `eval4` is `X` (the two branches differ), so
the soundness instance below is false and fails to compile.  Unlike the other
two mutants, this one is killed by *soundness*, not only by precision.
-/
import SilicaMine.Spec.XOptimismCheck

set_option autoImplicit false

namespace SilicaMine.Spec

/-- Mutant `mux`: always returns the first branch for a `top` condition. -/
def muxA_mut : Dom → Dom → Dom → Bool → Dom
  | .cst false, _, f, _ => f
  | .cst true, t, _, _ => t
  | .taint, t, f, _ => Dom.join t f
  | .top, t, _, _ => t

/-- Mutant abstract evaluation: real transfers except `muxA_mut`. -/
def absE_mut : Expr → (Nat → Dom) → Dom
  | .lit .zero, _ => .cst false
  | .lit .one, _ => .cst true
  | .lit _, _ => .top
  | .var n, ρA => ρA n
  | .and a b, ρA => andA (absE_mut a ρA) (absE_mut b ρA)
  | .or a b, ρA => orA (absE_mut a ρA) (absE_mut b ρA)
  | .not a, ρA => notA (absE_mut a ρA)
  | .mux c t f, ρA =>
      muxA_mut (absE_mut c ρA) (absE_mut t ρA) (absE_mut f ρA) (Expr.eq t f)

/-- Mutant checker. -/
def taint_mut (e : Expr) : Dom := absE_mut e (fun _ => .taint)

/-- The counterexample expression `mux X 1 0`. -/
def evil : Expr := .mux (.lit .x) (.lit .one) (.lit .zero)

/-- The mutant accepts `mux X 1 0` as the constant `true`. -/
example : taint_mut evil = .cst true := by decide

/-- The concrete evaluation of `mux X 1 0` is `X`, so it is not X-free. -/
example : ¬ XFree (eval4 evil (fun _ => .zero)) := by
  simp [XFree, alpha, eval4, evil, mux4]

/-- The kill: the mutant violates the soundness statement. -/
theorem mutant_mux_first_branch (h : taint_mut evil ≠ Dom.top) :
    XFree (eval4 evil (fun _ => .zero)) :=
  absurd h (by decide)

end SilicaMine.Spec
