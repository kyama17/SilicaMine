import SilicaMine.Spec.XOptimismCheck

/-!
# Vacuity witnesses for `xoptimism-check`

Every hypothesis of `taint_sound` is instantiated concretely:

* an accepted and X-free expression (`lit .zero`, `x & 0`, a `taint`-accepted
  conjunction);
* a rejected and X-tainted expression (`lit .x`, and `var 0` at `rho 0 = .x`);
* a rejected but semantically X-free expression (the correlation witness
  `a | (x & a)` at both `a = 0` and `a = 1`).

The two masking cases that make the domain non-trivial are checked directly.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

/-! ## Accepted expressions are X-free -/

/-- `lit .zero` is accepted as the constant `false`. -/
example : taint (.lit .zero) = .cst false := by decide

/-- The soundness conclusion is non-vacuous on `lit .zero`. -/
example : XFree (eval4 (.lit .zero) (fun _ => .zero)) :=
  taint_sound _ _ (fun _ => ⟨false, rfl⟩) (by decide)

/-- `x & 0` is accepted: the masking rule `0 & X = 0` fires. -/
example : taint (.and (.lit .x) (.lit .zero)) = .cst false := by decide

/-- `x & 0` is X-free for every environment, not just X-free ones. -/
example : ∀ rho : Nat → FourState,
    XFree (eval4 (.and (.lit .x) (.lit .zero)) rho) := by
  intro rho
  exact ⟨false, rfl⟩

/-- `mux x 1 1` is accepted as `true`: only a *syntactically* equal branch is
returned under an X condition. -/
example : taint (.mux (.lit .x) (.lit .one) (.lit .one)) = .cst true := by decide

/-- The `taint` point is accepted and is not a constant: `a & b` is accepted. -/
example : taint (.and (.var 0) (.var 1)) = .taint := by decide

/-- Soundness on a `taint`-accepted expression under a concrete X-free env. -/
example : XFree (eval4 (.and (.var 0) (.var 1)) (fun _ => .zero)) :=
  taint_sound _ _ (fun _ => ⟨false, rfl⟩) (by decide)

/-! ## Rejected expressions can be X-tainted -/

/-- `lit .x` is rejected. -/
example : taint (.lit .x) = .top := by decide

/-- `lit .x` is not X-free. -/
example : ¬ XFree (FourState.x) := by
  simp [XFree, alpha]

/-- The environment hypothesis is mandatory: `var 0` is accepted, but the
result is X at `rho 0 = .x`. -/
example : taint (.var 0) ≠ .top := by decide

example : ¬ XFree (eval4 (.var 0) (fun n => if n = 0 then .x else .zero)) := by
  show ¬ XFree .x
  simp [XFree, alpha]

/-! ## The conservativeness witness -/

/-- The checker rejects `a | (x & a)`. -/
example : taint corrWitness = .top := taint_conservative.1

/-- Yet the expression is X-free at `a = 0`. -/
example : XFree (eval4 corrWitness (fun n => if n = 0 then ofBool false else .zero)) :=
  taint_conservative.2 false

/-- And at `a = 1`. -/
example : XFree (eval4 corrWitness (fun n => if n = 0 then ofBool true else .zero)) :=
  taint_conservative.2 true

/-- The concrete values: `0 | (X & 0) = 0` and `1 | (X & 1) = 1`. -/
example : eval4 corrWitness (fun n => if n = 0 then ofBool false else .zero) = .zero :=
  rfl

example : eval4 corrWitness (fun n => if n = 0 then ofBool true else .zero) = .one :=
  rfl

end SilicaMine.Spec
