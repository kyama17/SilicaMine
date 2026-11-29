import Mathlib

set_option autoImplicit false

/-!
# G2 skeleton: `anytime-refinement`

Frozen signatures for deadline-indexed anytime refinement.  Bodies are left
open; this file lives outside `SilicaMine/` so the production build never sees a
placeholder.  Typecheck with:

    lake env lean research/tasks/anytime-refinement/sketches/Skeleton.lean
-/

namespace SilicaMine.Approx

abbrev Budgeted (I O : Type) := Nat → I → O

def DeadlineRefines {I O : Type} (obs : O → ℝ) (F : I → O)
    (C : Budgeted I O) (ε : Nat → ℝ) : Prop :=
  ∀ (D : Nat) (inp : I), |obs (C D inp) - obs (F inp)| ≤ ε D

theorem deadlineRefines_mono {I O : Type} {obs : O → ℝ} {F : I → O}
    {C : Budgeted I O} {ε ε' : Nat → ℝ}
    (h : DeadlineRefines obs F C ε) (hε : ∀ D, ε D ≤ ε' D) :
    DeadlineRefines obs F C ε' := sorry

theorem deadlineRefines_weaken {I O : Type} {obs : O → ℝ} {F G : I → O}
    {C : Budgeted I O} {ε : Nat → ℝ} {δ : ℝ}
    (h : DeadlineRefines obs F C ε) (hFG : ∀ i, |obs (F i) - obs (G i)| ≤ δ) :
    DeadlineRefines obs G C (fun D => ε D + δ) := sorry

theorem deadlineRefines_seq {I M O : Type} {obsM : M → ℝ} {obsO : O → ℝ}
    {F₁ : I → M} {C₁ : Budgeted I M} {ε₁ : Nat → ℝ}
    {f₂ : M → O} {C₂ : Budgeted M O} {ε₂ : Nat → ℝ} {L : ℝ}
    (h₁ : DeadlineRefines obsM F₁ C₁ ε₁)
    (h₂ : ∀ (D : Nat) (m : M), |obsO (C₂ D m) - obsO (f₂ m)| ≤ ε₂ D)
    (hL : 0 ≤ L)
    (hlip : ∀ a b, |obsO (f₂ a) - obsO (f₂ b)| ≤ L * |obsM a - obsM b|)
    (D₁ D₂ : Nat) (inp : I) :
    |obsO (C₂ D₂ (C₁ D₁ inp)) - obsO (f₂ (F₁ inp))| ≤ L * ε₁ D₁ + ε₂ D₂ := sorry

structure Contraction (f : ℝ → ℝ) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  lt_one : α < 1
  lipschitz : ∀ a b, |f a - f b| ≤ α * |a - b|

def iterate (f : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0, x => x
  | k + 1, x => f (iterate f k x)

theorem iterate_error {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) (x : ℝ) :
    ∀ k, |iterate f k x - xstar| ≤ α ^ k * |x - xstar| := sorry

theorem residual_error {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) {x δ : ℝ}
    (hres : |f x - x| ≤ (1 - α) * δ) : |f x - xstar| ≤ δ := sorry

noncomputable def runResidual (f : ℝ → ℝ) (thr : ℝ) : Nat → ℝ → ℝ × Nat
  | 0, x => (f x, 1)
  | k + 1, x =>
      let y := f x
      if |y - x| ≤ thr then (y, 1)
      else
        let r := runResidual f thr k y
        (r.1, r.2 + 1)

theorem runResidual_snd_le (f : ℝ → ℝ) (thr : ℝ) (k : Nat) (x : ℝ) :
    (runResidual f thr k x).2 ≤ k + 1 := sorry

theorem runResidual_error {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) {thr δ : ℝ} (hthr : thr ≤ (1 - α) * δ)
    (k : Nat) (x : ℝ) :
    |(runResidual f thr k x).1 - xstar| ≤
      max (α ^ (k + 1) * |x - xstar|) δ := sorry

theorem earlyExit_deadline {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) {thr δ : ℝ} (hthr : thr ≤ (1 - α) * δ)
    (ε : Nat → ℝ) (k D c : Nat) (x : ℝ) (hD : c * (k + 1) ≤ D)
    (hε : max (α ^ (k + 1) * |x - xstar|) δ ≤ ε D) :
    c * (runResidual f thr k x).2 ≤ D ∧
      |(runResidual f thr k x).1 - xstar| ≤ ε D := sorry

def affine (α c : ℝ) (x : ℝ) : ℝ := α * x + c

theorem affine_contraction {α c : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    Contraction (affine α c) α := sorry

theorem affine_fixedPoint {α c : ℝ} (h1 : α < 1) :
    affine α c (c / (1 - α)) = c / (1 - α) := sorry

end SilicaMine.Approx
