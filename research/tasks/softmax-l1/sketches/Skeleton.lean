import Mathlib
import SilicaMine.Approx.MXFP8Systolic

/-!
# G2 skeleton for `softmax-l1`

Frozen signatures (definitions and theorem statements) for the contract
`softmax_l1_lipschitz` and the companion lemmas of `blueprint.md`.
Every proof is `sorry`: this file exists only to check that the statements
elaborate and that the types are the intended ones.  It lives outside
`SilicaMine/` so `sorry` never reaches the production build.
-/

noncomputable section

open Filter
open scoped Topology

namespace SilicaMine.Approx

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Guard-free softmax. -/
noncomputable def softmax (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (x i) / ∑ j, Real.exp (x j)

/-- ℓ∞ norm of a finite real vector. -/
noncomputable def linfNorm (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |x i|)

/-- Log-sum-exp restricted to a set of coordinates. -/
noncomputable def lseOn (x : ι → ℝ) (A : Finset ι) : ℝ :=
  Real.log (∑ i ∈ A, Real.exp (x i))

/-! ### Layer 0 — API -/

theorem softmax_pos (x : ι → ℝ) (i : ι) : 0 < softmax x i := by sorry

theorem softmax_sum_one (x : ι → ℝ) : ∑ i, softmax x i = 1 := by sorry

theorem linfNorm_nonneg (x : ι → ℝ) : 0 ≤ linfNorm x := by sorry

theorem abs_le_linfNorm (x : ι → ℝ) (i : ι) : |x i| ≤ linfNorm x := by sorry

theorem linfNorm_le {x : ι → ℝ} {d : ℝ} (h : ∀ i, |x i| ≤ d) : linfNorm x ≤ d := by sorry

theorem sum_exp_pos {A : Finset ι} (hA : A.Nonempty) (x : ι → ℝ) :
    0 < ∑ i ∈ A, Real.exp (x i) := by sorry

/-! ### Layer 1 — the two analytic inputs -/

theorem lseOn_lipschitz {A : Finset ι} (hA : A.Nonempty) {x y : ι → ℝ} {d : ℝ}
    (h : ∀ i ∈ A, |y i - x i| ≤ d) : |lseOn y A - lseOn x A| ≤ d := by sorry

theorem sigmoid_lipschitz (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by sorry

/-! ### Layer 2 — the two structural lemmas -/

theorem subset_sum_softmax_eq_sigmoid [DecidableEq ι] {A : Finset ι} (hA : A.Nonempty)
    (hAc : (Finset.univ \ A).Nonempty) (x : ι → ℝ) :
    (∑ i ∈ A, softmax x i) = Real.sigmoid (lseOn x A - lseOn x (Finset.univ \ A)) := by
  sorry

theorem l1_eq_two_mul_posPart (p q : ι → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    (∑ i, |q i - p i|) =
      2 * ∑ i ∈ Finset.univ.filter (fun i => q i < p i), (p i - q i) := by
  sorry

/-! ### Layer 3 — the bound on a subset, and the contract theorem -/

theorem subset_mass_diff_le {A : Finset ι} (x δ : ι → ℝ) :
    |(∑ i ∈ A, softmax (x + δ) i) - (∑ i ∈ A, softmax x i)| ≤ linfNorm δ / 2 := by
  sorry

theorem softmax_l1_lipschitz (x δ : ι → ℝ) :
    ∑ i, |softmax (x + δ) i - softmax x i| ≤ linfNorm δ := by
  sorry

/-! ### Layer 4 — companions -/

theorem softmax_l1_lipschitz_ball (x δ : ι → ℝ) {d : ℝ} (h : ∀ i, |δ i| ≤ d) :
    ∑ i, |softmax (x + δ) i - softmax x i| ≤ d := by sorry

theorem attention_weights_l1_le_mxfp8 {s s' : ι → ℝ} {k : Nat}
    {Sa Sb Ma Mb εa εb εpe : ℝ}
    (h : ∀ i, |s' i - s i| ≤ peStepErr k Sa Sb Ma Mb εa εb εpe) :
    ∑ i, |softmax s' i - softmax s i| ≤ peStepErr k Sa Sb Ma Mb εa εb εpe := by
  sorry

/-! ### Layer 5 — sharpness -/

def xOf (r : ℝ) : Fin 2 → ℝ := ![-r / 2, r / 2]

def dOf (r : ℝ) : Fin 2 → ℝ := ![r, -r]

theorem linfNorm_dOf (r : ℝ) : linfNorm (dOf r) = |r| := by sorry

theorem softmax_l1_ratio_tendsto :
    Filter.Tendsto
      (fun r : ℝ =>
        (∑ i : Fin 2, |softmax (xOf r + dOf r) i - softmax (xOf r) i|) /
          linfNorm (dOf r))
      (𝓝[>] 0) (𝓝 1) := by
  sorry

theorem softmax_l1_bound_is_sharp (c : ℝ) (hc : c < 1) :
    ∃ (x δ : Fin 2 → ℝ), 0 < linfNorm δ ∧
      c * linfNorm δ < ∑ i, |softmax (x + δ) i - softmax x i| := by
  sorry

end SilicaMine.Approx
