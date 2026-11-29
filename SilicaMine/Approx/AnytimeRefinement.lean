import Mathlib

/-!
# Deadline-indexed anytime refinement

An *anytime* implementation can stop at any point and return its current
approximation; more budget buys more accuracy.  This is the natural model for
early-exit networks, iterative solvers and incremental refinement, and it is
different from the latency-indexed refinement of `Core.LatencyRefinement`:
there the latency is a fixed index, here it is **data dependent** (the loop
stops when a residual test fires).

The module has three layers.

1. `DeadlineRefines obs F C ε` says that the budget-`D` output of `C` is
   within `ε D` of the specification for every `D`.  It composes horizontally
   (`deadlineRefines_seq`), is monotone in the budget (`deadlineRefines_mono`)
   and in the specification (`deadlineRefines_weaken`).

2. For a contraction `f` with modulus `α`, `iterate_error` gives the classical
   geometric bound `|f^k x - x*| ≤ α^k |x - x*|`, and `residual_error` is the
   a posteriori certificate: if one step moves less than `(1 - α) δ`, the new
   iterate is within `δ` of the fixed point.

3. `runResidual` is the early-exit loop.  `runResidual_error` bounds its output
   by `max (α^{k+1} |x - x*|) δ` for any stopping time, and
   `earlyExit_deadline` combines that with the cost of the loop: if the full
   fuel fits the deadline, the early-exit output meets both the deadline and
   the deadline's error budget, whatever its data-dependent stopping time.

The concrete instance `affine α c` (with fixed point `c / (1 - α)`) shows that
the hypotheses are satisfiable; the audit file instantiates the contract with
`α = 1/2`, `c = 1`.

Scope: the iteration is over `ℝ`, the error is the observation error, and the
cost model is a uniform per-step cost `c`.  Memory hierarchies, floating-point
rounding and probabilistic deadlines are not modelled.
-/

set_option autoImplicit false

namespace SilicaMine.Approx

/-! ## Deadline-indexed refinement -/

/-- A budget-indexed implementation: `C D inp` is the output after at most `D`
units of work. -/
abbrev Budgeted (I O : Type) := Nat → I → O

/-- Deadline-indexed approximate refinement: for every budget `D` and every
input, the budget-`D` output is within `ε D` of the specification `F`. -/
def DeadlineRefines {I O : Type} (obs : O → ℝ) (F : I → O)
    (C : Budgeted I O) (ε : Nat → ℝ) : Prop :=
  ∀ (D : Nat) (inp : I), |obs (C D inp) - obs (F inp)| ≤ ε D

/-- A larger error budget is still valid. -/
theorem deadlineRefines_mono {I O : Type} {obs : O → ℝ} {F : I → O}
    {C : Budgeted I O} {ε ε' : Nat → ℝ}
    (h : DeadlineRefines obs F C ε) (hε : ∀ D, ε D ≤ ε' D) :
    DeadlineRefines obs F C ε' := by
  intro D inp
  exact le_trans (h D inp) (hε D)

/-- If the specification moves by at most `δ` in observation, the budget grows
by `δ`. -/
theorem deadlineRefines_weaken {I O : Type} {obs : O → ℝ} {F G : I → O}
    {C : Budgeted I O} {ε : Nat → ℝ} {δ : ℝ}
    (h : DeadlineRefines obs F C ε) (hFG : ∀ i, |obs (F i) - obs (G i)| ≤ δ) :
    DeadlineRefines obs G C (fun D => ε D + δ) := by
  intro D inp
  calc |obs (C D inp) - obs (G inp)|
      ≤ |obs (C D inp) - obs (F inp)| + |obs (F inp) - obs (G inp)| := by
        rw [show obs (C D inp) - obs (G inp) =
          (obs (C D inp) - obs (F inp)) + (obs (F inp) - obs (G inp)) by ring]
        exact abs_add_le _ _
    _ ≤ ε D + δ := add_le_add (h D inp) (hFG inp)

/-- Horizontal composition: the upstream budget `D₁` feeds the downstream
budget `D₂`, errors add through the Lipschitz constant `L` of the downstream
specification. -/
theorem deadlineRefines_seq {I M O : Type} {obsM : M → ℝ} {obsO : O → ℝ}
    {F₁ : I → M} {C₁ : Budgeted I M} {ε₁ : Nat → ℝ}
    {f₂ : M → O} {C₂ : Budgeted M O} {ε₂ : Nat → ℝ} {L : ℝ}
    (h₁ : DeadlineRefines obsM F₁ C₁ ε₁)
    (h₂ : ∀ (D : Nat) (m : M), |obsO (C₂ D m) - obsO (f₂ m)| ≤ ε₂ D)
    (hL : 0 ≤ L)
    (hlip : ∀ a b, |obsO (f₂ a) - obsO (f₂ b)| ≤ L * |obsM a - obsM b|)
    (D₁ D₂ : Nat) (inp : I) :
    |obsO (C₂ D₂ (C₁ D₁ inp)) - obsO (f₂ (F₁ inp))| ≤ L * ε₁ D₁ + ε₂ D₂ := by
  calc |obsO (C₂ D₂ (C₁ D₁ inp)) - obsO (f₂ (F₁ inp))|
      ≤ |obsO (C₂ D₂ (C₁ D₁ inp)) - obsO (f₂ (C₁ D₁ inp))| +
        |obsO (f₂ (C₁ D₁ inp)) - obsO (f₂ (F₁ inp))| := by
        rw [show obsO (C₂ D₂ (C₁ D₁ inp)) - obsO (f₂ (F₁ inp)) =
          (obsO (C₂ D₂ (C₁ D₁ inp)) - obsO (f₂ (C₁ D₁ inp))) +
          (obsO (f₂ (C₁ D₁ inp)) - obsO (f₂ (F₁ inp))) by ring]
        exact abs_add_le _ _
    _ ≤ ε₂ D₂ + L * |obsM (C₁ D₁ inp) - obsM (F₁ inp)| :=
        add_le_add (h₂ D₂ (C₁ D₁ inp)) (hlip (C₁ D₁ inp) (F₁ inp))
    _ ≤ ε₂ D₂ + L * ε₁ D₁ := by
        have := mul_le_mul_of_nonneg_left (h₁ D₁ inp) hL
        linarith
    _ = L * ε₁ D₁ + ε₂ D₂ := by ring

/-! ## Contractions and their iterates -/

/-- A contraction with modulus `α`. -/
structure Contraction (f : ℝ → ℝ) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  lt_one : α < 1
  lipschitz : ∀ a b, |f a - f b| ≤ α * |a - b|

/-- `k`-fold iteration of `f`. -/
def iterate (f : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0, x => x
  | k + 1, x => f (iterate f k x)

/-- The geometric error bound of a contraction. -/
theorem iterate_error {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) (x : ℝ) :
    ∀ k, |iterate f k x - xstar| ≤ α ^ k * |x - xstar| := by
  intro k
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
      have hstep : |iterate f (k + 1) x - xstar| ≤ α * |iterate f k x - xstar| := by
        have := h.lipschitz (iterate f k x) xstar
        simpa [iterate, hfix] using this
      calc |iterate f (k + 1) x - xstar|
          ≤ α * |iterate f k x - xstar| := hstep
        _ ≤ α * (α ^ k * |x - xstar|) :=
            mul_le_mul_of_nonneg_left ih h.nonneg
        _ = α ^ (k + 1) * |x - xstar| := by rw [pow_succ]; ring

/-- A posteriori error certificate: if one more step moves less than
`(1 - α) δ`, the new iterate is within `δ` of the fixed point.  This is the
soundness of the early-exit residual test. -/
theorem residual_error {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) {x δ : ℝ}
    (hres : |f x - x| ≤ (1 - α) * δ) : |f x - xstar| ≤ δ := by
  have h1 : |f x - xstar| ≤ α * |x - xstar| := by
    have := h.lipschitz x xstar
    simpa [hfix] using this
  have h2 : |x - xstar| ≤ |x - f x| + |f x - xstar| := by
    rw [show x - xstar = (x - f x) + (f x - xstar) by ring]
    exact abs_add_le _ _
  have h3 : |x - f x| = |f x - x| := abs_sub_comm x (f x)
  have h4 : |x - xstar| ≤ (1 - α) * δ + α * |x - xstar| := by
    calc |x - xstar| ≤ |x - f x| + |f x - xstar| := h2
      _ = |f x - x| + |f x - xstar| := by rw [h3]
      _ ≤ (1 - α) * δ + α * |x - xstar| := add_le_add hres h1
  have h5 : |x - xstar| ≤ δ := by
    have h6 : (1 - α) * |x - xstar| ≤ (1 - α) * δ := by
      have h7 : (1 - α) * |x - xstar| = |x - xstar| - α * |x - xstar| := by ring
      have h8 : (1 - α) * δ = δ - α * δ := by ring
      rw [h7, h8]
      linarith
    have hpos : 0 < 1 - α := by linarith [h.lt_one]
    exact le_of_mul_le_mul_left h6 hpos
  have hδ : 0 ≤ δ := by
    nlinarith [abs_nonneg (f x - x), hres, h.lt_one]
  calc |f x - xstar| ≤ α * |x - xstar| := h1
    _ ≤ α * δ := mul_le_mul_of_nonneg_left h5 h.nonneg
    _ ≤ δ := by nlinarith [h.nonneg, h.lt_one, hδ]

/-! ## Early exit -/

/-- The early-exit loop: compute `f x`; if the residual test passes, stop,
otherwise continue.  The second component is the number of steps actually
used, so the latency is data dependent. -/
noncomputable def runResidual (f : ℝ → ℝ) (thr : ℝ) : Nat → ℝ → ℝ × Nat
  | 0, x => (f x, 1)
  | k + 1, x =>
      let y := f x
      if |y - x| ≤ thr then (y, 1)
      else
        let r := runResidual f thr k y
        (r.1, r.2 + 1)

/-- The early-exit loop never exceeds its fuel. -/
theorem runResidual_snd_le (f : ℝ → ℝ) (thr : ℝ) (k : Nat) (x : ℝ) :
    (runResidual f thr k x).2 ≤ k + 1 := by
  induction k generalizing x with
  | zero => simp [runResidual]
  | succ k ih =>
      simp only [runResidual]
      split
      · omega
      · have := ih (f x)
        omega

/-- Whatever the stopping time, the early-exit output is either within the
fuel's geometric bound or within the certified tolerance `δ`. -/
theorem runResidual_error {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) {thr δ : ℝ} (hthr : thr ≤ (1 - α) * δ)
    (k : Nat) (x : ℝ) :
    |(runResidual f thr k x).1 - xstar| ≤
      max (α ^ (k + 1) * |x - xstar|) δ := by
  induction k generalizing x with
  | zero =>
      simp only [runResidual]
      have h1 : |f x - xstar| ≤ α * |x - xstar| := by
        have := h.lipschitz x xstar
        simpa [hfix] using this
      have : α * |x - xstar| ≤ max (α ^ 1 * |x - xstar|) δ := by
        rw [pow_one]
        exact le_max_left _ _
      exact le_trans h1 this
  | succ k ih =>
      simp only [runResidual]
      split
      · rename_i htest
        exact le_trans (residual_error h hfix (le_trans htest hthr)) (le_max_right _ _)
      · rename_i htest
        have h1 : |f x - xstar| ≤ α * |x - xstar| := by
          have := h.lipschitz x xstar
          simpa [hfix] using this
        have h2 := ih (f x)
        have h3 : α ^ (k + 1) * |f x - xstar| ≤ α ^ (k + 2) * |x - xstar| := by
          calc α ^ (k + 1) * |f x - xstar| ≤ α ^ (k + 1) * (α * |x - xstar|) :=
                mul_le_mul_of_nonneg_left h1 (pow_nonneg h.nonneg _)
            _ = α ^ (k + 2) * |x - xstar| := by ring
        have h4 : max (α ^ (k + 1) * |f x - xstar|) δ ≤
            max (α ^ (k + 2) * |x - xstar|) δ :=
          max_le_max h3 (le_refl δ)
        exact le_trans h2 h4

/-- **Early-exit deadline contract.**  If the full fuel `k + 1` fits in the
deadline `D` (at `c` cycles per step) and the certified tolerance is below the
deadline error `ε D`, then the early-exit loop both fits the deadline and meets
`ε D`, whatever its data-dependent stopping time. -/
theorem earlyExit_deadline {f : ℝ → ℝ} {α : ℝ} (h : Contraction f α) {xstar : ℝ}
    (hfix : f xstar = xstar) {thr δ : ℝ} (hthr : thr ≤ (1 - α) * δ)
    (ε : Nat → ℝ) (k D c : Nat) (x : ℝ) (hD : c * (k + 1) ≤ D)
    (hε : max (α ^ (k + 1) * |x - xstar|) δ ≤ ε D) :
    c * (runResidual f thr k x).2 ≤ D ∧
      |(runResidual f thr k x).1 - xstar| ≤ ε D := by
  constructor
  · have := runResidual_snd_le f thr k x
    nlinarith
  · exact le_trans (runResidual_error h hfix hthr k x) hε

/-! ## A concrete instance -/

/-- Affine map `x ↦ α x + c`. -/
def affine (α c : ℝ) (x : ℝ) : ℝ := α * x + c

theorem affine_contraction {α c : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    Contraction (affine α c) α := by
  refine ⟨h0, h1, ?_⟩
  intro a b
  unfold affine
  rw [show α * a + c - (α * b + c) = α * (a - b) by ring, abs_mul, abs_of_nonneg h0]

/-- The affine map has fixed point `c / (1 - α)`. -/
theorem affine_fixedPoint {α c : ℝ} (h1 : α < 1) :
    affine α c (c / (1 - α)) = c / (1 - α) := by
  unfold affine
  have hne : (1 - α) ≠ 0 := by linarith
  field_simp
  ring

end SilicaMine.Approx
