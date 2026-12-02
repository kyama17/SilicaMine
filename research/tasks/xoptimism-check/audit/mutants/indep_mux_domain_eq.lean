/-
INDEPENDENT MUTANT (reviewer-authored at Stage 4, from the contract only;
must be rejected).

The contract says `muxA` takes a *syntactic*-equality flag "because equality of
abstract values is not enough when a branch is taint".  This file is the direct
test of that sentence: it replaces the syntactic flag `Expr.eq` with equality
of the two abstract branch values.

Mutant `muxA_domeq` has no flag and only merges when `tA = fA` in `Dom`.

Refuting expression: `mux (lit X) (var 0) (var 1)` under `rho 0 = 0`,
`rho 1 = 1`.
  * Both branches abstract to `taint`, so domain equality fires and the mutant
    returns `taint`, which is not `top`: the mutant *accepts* the expression.
  * Concretely `eval4` is `mux4 X 0 1 = X`, which is not X-free.
So the soundness instance below is false and fails to compile.  The two
`taint`s denote different bits (`0` and `1`), which is exactly why the flag
must compare expressions, not abstract values.
-/
import SilicaMine.Spec.XOptimismCheck

set_option autoImplicit false

namespace SilicaMine.Spec

/-- Mutant `mux`: merges on equality of abstract values, with no syntactic
flag. -/
def muxA_domeq : Dom → Dom → Dom → Dom
  | .cst false, _, f => f
  | .cst true, t, _ => t
  | .taint, t, f => Dom.join t f
  | .top, t, f => if t = f then t else .top

/-- Mutant abstract evaluation: real transfers except `muxA_domeq`. -/
def absE_mut : Expr → (Nat → Dom) → Dom
  | .lit .zero, _ => .cst false
  | .lit .one, _ => .cst true
  | .lit _, _ => .top
  | .var n, ρA => ρA n
  | .and a b, ρA => andA (absE_mut a ρA) (absE_mut b ρA)
  | .or a b, ρA => orA (absE_mut a ρA) (absE_mut b ρA)
  | .not a, ρA => notA (absE_mut a ρA)
  | .mux c t f, ρA =>
      muxA_domeq (absE_mut c ρA) (absE_mut t ρA) (absE_mut f ρA)

/-- Mutant checker. -/
def taint_mut (e : Expr) : Dom := absE_mut e (fun _ => .taint)

/-- The refuting expression `mux X (var 0) (var 1)`. -/
def evil : Expr := .mux (.lit .x) (.var 0) (.var 1)

/-- The environment that makes the two `taint` branches differ: `0` and `1`. -/
def rho : Nat → FourState
  | 0 => .zero
  | 1 => .one
  | _ => .zero

/-- The mutant accepts `mux X (var 0) (var 1)` as `taint` (not `top`). -/
example : taint_mut evil = .taint := by decide

/-- Its concrete value is `X`. -/
example : eval4 evil rho = .x := by decide

/-- The kill: the mutant violates the contract's soundness statement. -/
theorem indep_mux_domain_eq (h : taint_mut evil ≠ Dom.top) :
    XFree (eval4 evil rho) := by
  simp [XFree, alpha, eval4, mux4, evil, rho]

end SilicaMine.Spec
