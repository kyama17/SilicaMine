import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SilicaMine.Approx.MXFP8Systolic

/-!
# Sharp ℓ∞ → ℓ1 sensitivity of softmax

For a finite nonempty class set `ι` and arbitrary logits `x δ : ι → ℝ`,

`∑ i, |softmax (x + δ) i - softmax x i| ≤ ‖δ‖∞`

with constant `1`, which is sharp (a supremum, not a maximum).  This file also
contains the reusable `softmax` / `logSumExp` API, the closed-ball form, the
MXFP8 composition, and the `n = 2` extremal family showing optimality.

The proof route is the subset/sigmoid route: for any `A ⊆ ι`, the mass
`∑_{i∈A} softmax x i` equals `σ (lseOn x A - lseOn x Aᶜ)`, `lseOn` is
1-Lipschitz in the sup norm, and `σ` is `1/4`-Lipschitz.  Total variation is
twice the maximum positive mass difference.
-/

noncomputable section

set_option maxHeartbeats 1000000

namespace SilicaMine.Approx

open Finset Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Guard-free softmax.  `exp` is total on `ℝ`, so no max-shift is needed;
this is the mathematical map, not the stable algorithm. -/
noncomputable def softmax (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (x i) / ∑ j, Real.exp (x j)

/-- ℓ∞ norm of a finite real vector (finite supremum of absolute values). -/
noncomputable def linfNorm (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |x i|)

/-- Log-sum-exp restricted to a set of coordinates. -/
noncomputable def lseOn (x : ι → ℝ) (A : Finset ι) : ℝ :=
  Real.log (∑ i ∈ A, Real.exp (x i))

/-! ### Layer 0 — API -/

theorem softmax_pos (x : ι → ℝ) (i : ι) : 0 < softmax x i := by
  unfold softmax
  exact div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)

theorem softmax_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ softmax x i := (softmax_pos x i).le

theorem softmax_sum_one (x : ι → ℝ) : ∑ i, softmax x i = 1 := by
  have hpos : 0 < ∑ j, Real.exp (x j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  calc ∑ i, softmax x i = (∑ i, Real.exp (x i)) / ∑ j, Real.exp (x j) := by
        unfold softmax
        rw [Finset.sum_div]
    _ = 1 := div_self (ne_of_gt hpos)

theorem linfNorm_nonneg (x : ι → ℝ) : 0 ≤ linfNorm x := by
  classical
  unfold linfNorm
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |x i|) (Finset.mem_univ i))

theorem abs_le_linfNorm (x : ι → ℝ) (i : ι) : |x i| ≤ linfNorm x := by
  classical
  unfold linfNorm
  exact Finset.le_sup' (fun i => |x i|) (Finset.mem_univ i)

theorem linfNorm_le {x : ι → ℝ} {d : ℝ} (h : ∀ i, |x i| ≤ d) : linfNorm x ≤ d := by
  unfold linfNorm
  exact Finset.sup'_le Finset.univ_nonempty _ (fun i _ => h i)

omit [Fintype ι] [Nonempty ι] in
theorem sum_exp_pos {A : Finset ι} (hA : A.Nonempty) (x : ι → ℝ) :
    0 < ∑ i ∈ A, Real.exp (x i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) hA

/-! ### Layer 1 — the two analytic inputs -/

theorem lseOn_lipschitz {A : Finset ι} (hA : A.Nonempty) {x y : ι → ℝ} {d : ℝ}
    (h : ∀ i ∈ A, |y i - x i| ≤ d) : |lseOn y A - lseOn x A| ≤ d := by
  have hx : 0 < ∑ i ∈ A, Real.exp (x i) := sum_exp_pos hA x
  have hy : 0 < ∑ i ∈ A, Real.exp (y i) := sum_exp_pos hA y
  have hyx : ∑ i ∈ A, Real.exp (y i) ≤ Real.exp d * ∑ i ∈ A, Real.exp (x i) := by
    calc ∑ i ∈ A, Real.exp (y i)
        ≤ ∑ i ∈ A, Real.exp d * Real.exp (x i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : y i - x i ≤ d := (abs_le.mp (h i hi)).2
          calc Real.exp (y i) = Real.exp (x i) * Real.exp (y i - x i) := by
                rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (x i) * Real.exp d := by gcongr
            _ = Real.exp d * Real.exp (x i) := by ring
      _ = Real.exp d * ∑ i ∈ A, Real.exp (x i) := by rw [Finset.mul_sum]
  have hxy : ∑ i ∈ A, Real.exp (x i) ≤ Real.exp d * ∑ i ∈ A, Real.exp (y i) := by
    calc ∑ i ∈ A, Real.exp (x i)
        ≤ ∑ i ∈ A, Real.exp d * Real.exp (y i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hle : x i - y i ≤ d := by
            have := (abs_le.mp (h i hi)).1
            linarith
          calc Real.exp (x i) = Real.exp (y i) * Real.exp (x i - y i) := by
                rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (y i) * Real.exp d := by gcongr
            _ = Real.exp d * Real.exp (y i) := by ring
      _ = Real.exp d * ∑ i ∈ A, Real.exp (y i) := by rw [Finset.mul_sum]
  unfold lseOn
  have h1 : Real.log (∑ i ∈ A, Real.exp (y i)) - Real.log (∑ i ∈ A, Real.exp (x i)) ≤ d := by
    have hlog := Real.log_le_log hy hyx
    rw [Real.log_mul (Real.exp_ne_zero d) (ne_of_gt hx), Real.log_exp] at hlog
    linarith
  have h2 : Real.log (∑ i ∈ A, Real.exp (x i)) - Real.log (∑ i ∈ A, Real.exp (y i)) ≤ d := by
    have hlog := Real.log_le_log hx hxy
    rw [Real.log_mul (Real.exp_ne_zero d) (ne_of_gt hy), Real.log_exp] at hlog
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem sigmoid_lipschitz (a b : ℝ) :
    |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4 := by
  have hdiff : Differentiable ℝ Real.sigmoid := differentiable_sigmoid
  have hbound : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv Real.sigmoid x‖ ≤ 1 / 4 := by
    intro x _
    rw [Real.deriv_sigmoid]
    set s := Real.sigmoid x with hs
    have h0 : 0 < s := Real.sigmoid_pos x
    have h1 : s < 1 := Real.sigmoid_lt_one x
    have hnn : 0 ≤ s * (1 - s) := mul_nonneg h0.le (by linarith)
    have h2 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact h2
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sigmoid)
    (fun x _ => hdiff x) hbound convex_univ (Set.mem_univ b) (Set.mem_univ a)
  rw [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs] at h
  simpa [div_eq_mul_inv, mul_comm] using h



/-! ### Layer 2 — the two structural lemmas -/

omit [Nonempty ι] in
theorem subset_sum_softmax_eq_sigmoid [DecidableEq ι] {A : Finset ι} (hA : A.Nonempty)
    (hAc : (Finset.univ \ A).Nonempty) (x : ι → ℝ) :
    (∑ i ∈ A, softmax x i) = Real.sigmoid (lseOn x A - lseOn x (Finset.univ \ A)) := by
  classical
  set SA := ∑ i ∈ A, Real.exp (x i) with hSAdef
  set SB := ∑ i ∈ Finset.univ \ A, Real.exp (x i) with hSBdef
  have hSA : 0 < SA := sum_exp_pos hA x
  have hSB : 0 < SB := sum_exp_pos hAc x
  have hsplit : ∑ i, Real.exp (x i) = SA + SB := by
    have h := Finset.sum_add_sum_compl A (fun i => Real.exp (x i))
    rw [Finset.compl_eq_univ_sdiff] at h
    rw [← h, ← hSAdef, ← hSBdef]
  have hmass : (∑ i ∈ A, softmax x i) = SA / (SA + SB) := by
    calc ∑ i ∈ A, softmax x i = (∑ i ∈ A, Real.exp (x i)) / ∑ i, Real.exp (x i) := by
          unfold softmax
          rw [Finset.sum_div]
      _ = SA / (SA + SB) := by rw [hsplit, ← hSAdef]
  have hexp : Real.exp (-(lseOn x A - lseOn x (Finset.univ \ A))) = SB / SA := by
    have hlog : lseOn x A - lseOn x (Finset.univ \ A)
        = Real.log SA - Real.log SB := by
      simp only [lseOn, ← hSAdef, ← hSBdef]
    rw [hlog, show -(Real.log SA - Real.log SB) = Real.log SB - Real.log SA by ring,
      Real.exp_sub, Real.exp_log hSB, Real.exp_log hSA]
  rw [hmass]
  rw [Real.sigmoid_def, hexp]
  field_simp

theorem l1_eq_two_mul_posPart (p q : ι → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    (∑ i, |q i - p i|) =
      2 * ∑ i ∈ Finset.univ.filter (fun i => q i < p i), (p i - q i) := by
  classical
  set A := Finset.univ.filter (fun i => q i < p i) with hAdef
  have h1 : ∀ i ∈ A, |q i - p i| = p i - q i := by
    intro i hi
    have hlt : q i < p i := by
      have hmem := hi
      simp only [hAdef, Finset.mem_filter] at hmem
      exact hmem.2
    rw [abs_of_neg (by linarith)]
    ring
  have h2 : ∀ i ∈ Aᶜ, |q i - p i| = q i - p i := by
    intro i hi
    have hge : p i ≤ q i := by
      have hmem : i ∈ Finset.univ := Finset.mem_univ i
      have : ¬ q i < p i := by
        intro hlt
        have : i ∈ A := by simp only [hAdef, Finset.mem_filter]; exact ⟨hmem, hlt⟩
        exact (Finset.mem_compl.mp hi) this
      exact not_lt.mp this
    rw [abs_of_nonneg (by linarith)]
  have hzero : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq]; ring
  have heq : ∑ i ∈ Aᶜ, (q i - p i) = ∑ i ∈ A, (p i - q i) := by
    have hneg : ∑ i ∈ Aᶜ, (q i - p i) = -∑ i ∈ Aᶜ, (p i - q i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have htot : ∑ i ∈ A, (p i - q i) + ∑ i ∈ Aᶜ, (p i - q i) = 0 := by
      rw [Finset.sum_add_sum_compl]; exact hzero
    rw [hneg]; linarith
  calc ∑ i, |q i - p i|
      = ∑ i ∈ A, |q i - p i| + ∑ i ∈ Aᶜ, |q i - p i| := by
        rw [Finset.sum_add_sum_compl]
    _ = ∑ i ∈ A, (p i - q i) + ∑ i ∈ Aᶜ, (q i - p i) := by
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    _ = 2 * ∑ i ∈ A, (p i - q i) := by rw [heq]; ring



/-! ### Layer 3 — the bound on a subset, and the contract theorem -/

theorem subset_mass_diff_le {A : Finset ι} (x δ : ι → ℝ) :
    |(∑ i ∈ A, softmax (x + δ) i) - (∑ i ∈ A, softmax x i)| ≤ linfNorm δ / 2 := by
  classical
  have hd : 0 ≤ linfNorm δ := linfNorm_nonneg δ
  by_cases hA : A.Nonempty
  · by_cases hAc : (Finset.univ \ A).Nonempty
    · rw [subset_sum_softmax_eq_sigmoid hA hAc (x + δ),
          subset_sum_softmax_eq_sigmoid hA hAc x]
      have h1 : |lseOn (x + δ) A - lseOn x A| ≤ linfNorm δ := by
        apply lseOn_lipschitz hA
        intro i _
        simpa [Pi.add_apply] using abs_le_linfNorm δ i
      have h2 : |lseOn (x + δ) (Finset.univ \ A) - lseOn x (Finset.univ \ A)| ≤
          linfNorm δ := by
        apply lseOn_lipschitz hAc
        intro i _
        simpa [Pi.add_apply] using abs_le_linfNorm δ i
      have hab : |(lseOn (x + δ) A - lseOn (x + δ) (Finset.univ \ A)) -
            (lseOn x A - lseOn x (Finset.univ \ A))| ≤ 2 * linfNorm δ := by
        have hsub : (lseOn (x + δ) A - lseOn (x + δ) (Finset.univ \ A)) -
              (lseOn x A - lseOn x (Finset.univ \ A)) =
            (lseOn (x + δ) A - lseOn x A) -
              (lseOn (x + δ) (Finset.univ \ A) - lseOn x (Finset.univ \ A)) := by
          ring
        rw [hsub]
        calc |(lseOn (x + δ) A - lseOn x A) -
                (lseOn (x + δ) (Finset.univ \ A) - lseOn x (Finset.univ \ A))|
            ≤ |lseOn (x + δ) A - lseOn x A| +
                |lseOn (x + δ) (Finset.univ \ A) - lseOn x (Finset.univ \ A)| :=
              abs_sub _ _
          _ ≤ linfNorm δ + linfNorm δ := add_le_add h1 h2
          _ = 2 * linfNorm δ := by ring
      calc |Real.sigmoid (lseOn (x + δ) A - lseOn (x + δ) (Finset.univ \ A)) -
              Real.sigmoid (lseOn x A - lseOn x (Finset.univ \ A))|
          ≤ |(lseOn (x + δ) A - lseOn (x + δ) (Finset.univ \ A)) -
              (lseOn x A - lseOn x (Finset.univ \ A))| / 4 :=
            sigmoid_lipschitz _ _
        _ ≤ (2 * linfNorm δ) / 4 := by gcongr
        _ = linfNorm δ / 2 := by ring
    · have hAuniv : A = Finset.univ := by
        have hsub : (Finset.univ : Finset ι) ⊆ A :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hAc)
        exact Finset.eq_univ_of_forall (fun i => hsub (Finset.mem_univ i))
      subst hAuniv
      rw [softmax_sum_one, softmax_sum_one]
      simp only [sub_self, abs_zero]
      exact div_nonneg hd (by norm_num)
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst hAe
    simp only [Finset.sum_empty, sub_self, abs_zero]
    exact div_nonneg hd (by norm_num)

theorem softmax_l1_lipschitz (x δ : ι → ℝ) :
    ∑ i, |softmax (x + δ) i - softmax x i| ≤ linfNorm δ := by
  classical
  have hp : ∑ i, softmax (x + δ) i = 1 := softmax_sum_one _
  have hq : ∑ i, softmax x i = 1 := softmax_sum_one _
  have hflip : (∑ i, |softmax (x + δ) i - softmax x i|) =
      ∑ i, |softmax x i - softmax (x + δ) i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  rw [hflip, l1_eq_two_mul_posPart (softmax (x + δ)) (softmax x) hp hq]
  set A := Finset.univ.filter (fun i => softmax x i < softmax (x + δ) i) with hAdef
  have hmass := subset_mass_diff_le (A := A) x δ
  have hle : ∑ i ∈ A, (softmax (x + δ) i - softmax x i) ≤ linfNorm δ / 2 := by
    have h' := (abs_le.mp hmass).2
    rwa [← Finset.sum_sub_distrib] at h'
  have hnn : 0 ≤ ∑ i ∈ A, (softmax (x + δ) i - softmax x i) := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hmem := hi
    simp only [hAdef, Finset.mem_filter] at hmem
    linarith [hmem.2]
  nlinarith [linfNorm_nonneg δ]

/-! ### Layer 4 — companions -/

theorem softmax_l1_lipschitz_ball (x δ : ι → ℝ) {d : ℝ} (h : ∀ i, |δ i| ≤ d) :
    ∑ i, |softmax (x + δ) i - softmax x i| ≤ d :=
  le_trans (softmax_l1_lipschitz x δ) (linfNorm_le h)

theorem attention_weights_l1_le_mxfp8 {s s' : ι → ℝ} {k : Nat}
    {Sa Sb Ma Mb εa εb εpe : ℝ}
    (h : ∀ i, |s' i - s i| ≤ peStepErr k Sa Sb Ma Mb εa εb εpe) :
    ∑ i, |softmax s' i - softmax s i| ≤ peStepErr k Sa Sb Ma Mb εa εb εpe := by
  have hshift : s + (s' - s) = s' := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have := softmax_l1_lipschitz_ball s (s' - s) (fun i => by
    simpa [Pi.sub_apply] using h i)
  rwa [hshift] at this



/-! ### Layer 5 — sharpness: the constant is a supremum, not a maximum -/

/-- The extremal logit pair `(-r/2, r/2)`. -/
def xOf (r : ℝ) : Fin 2 → ℝ := ![-r / 2, r / 2]

/-- The extremal perturbation `(r, -r)`, whose ℓ∞ norm is `|r|`. -/
def dOf (r : ℝ) : Fin 2 → ℝ := ![r, -r]

theorem linfNorm_dOf (r : ℝ) : linfNorm (dOf r) = |r| := by
  apply le_antisymm
  · apply linfNorm_le
    intro i
    fin_cases i <;> simp [dOf]
  · have h := abs_le_linfNorm (dOf r) 0
    simpa [dOf] using h

theorem softmax_pair_zero (a b : ℝ) : softmax ![a, b] 0 = Real.sigmoid (a - b) := by
  unfold softmax
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sigmoid_def]
  have hexp : Real.exp (-(a - b)) = Real.exp b / Real.exp a := by
    rw [show -(a - b) = b - a by ring, Real.exp_sub]
  rw [hexp]
  field_simp

theorem softmax_pair_one (a b : ℝ) : softmax ![a, b] 1 = Real.sigmoid (b - a) := by
  unfold softmax
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sigmoid_def]
  have hexp : Real.exp (-(b - a)) = Real.exp a / Real.exp b := by
    rw [show -(b - a) = a - b by ring, Real.exp_sub]
  rw [hexp]
  field_simp
  ring

theorem softmax_xOf_zero (r : ℝ) : softmax (xOf r) 0 = Real.sigmoid (-r) := by
  have h := softmax_pair_zero (-r / 2) (r / 2)
  rw [show -r / 2 - r / 2 = -r by ring] at h
  simpa [xOf] using h

theorem softmax_xOf_one (r : ℝ) : softmax (xOf r) 1 = Real.sigmoid r := by
  have h := softmax_pair_one (-r / 2) (r / 2)
  rw [show r / 2 - -r / 2 = r by ring] at h
  simpa [xOf] using h

theorem softmax_xOfd_zero (r : ℝ) : softmax (xOf r + dOf r) 0 = Real.sigmoid r := by
  have hvec : xOf r + dOf r = ![-r / 2 + r, r / 2 + -r] := by
    funext i; fin_cases i <;> simp [xOf, dOf]
  have h := softmax_pair_zero (-r / 2 + r) (r / 2 + -r)
  rw [show -r / 2 + r - (r / 2 + -r) = r by ring] at h
  rw [hvec]
  exact h

theorem softmax_xOfd_one (r : ℝ) : softmax (xOf r + dOf r) 1 = Real.sigmoid (-r) := by
  have hvec : xOf r + dOf r = ![-r / 2 + r, r / 2 + -r] := by
    funext i; fin_cases i <;> simp [xOf, dOf]
  have h := softmax_pair_one (-r / 2 + r) (r / 2 + -r)
  rw [show r / 2 + -r - (-r / 2 + r) = -r by ring] at h
  rw [hvec]
  exact h

/-- On the extremal family the ℓ1 distance is `4 σ r - 2`. -/
theorem softmax_l1_pair (r : ℝ) (hr : 0 < r) :
    (∑ i : Fin 2, |softmax (xOf r + dOf r) i - softmax (xOf r) i|) =
      4 * Real.sigmoid r - 2 := by
  rw [Fin.sum_univ_two, softmax_xOfd_zero r, softmax_xOfd_one r,
    softmax_xOf_zero r, softmax_xOf_one r]
  rw [Real.sigmoid_neg r]
  have hgt : 1 / 2 < Real.sigmoid r := by
    have h := Real.sigmoid_lt hr
    rw [Real.sigmoid_zero] at h
    norm_num at h ⊢
    exact h
  have hpos : 0 < Real.sigmoid r - (1 - Real.sigmoid r) := by linarith
  have hneg : (1 - Real.sigmoid r) - Real.sigmoid r < 0 := by linarith
  rw [abs_of_pos hpos, abs_of_neg hneg]
  ring

/-- The ratio on the extremal family tends to `1` as `r → 0⁺`. -/
theorem softmax_l1_ratio_tendsto :
    Filter.Tendsto
      (fun r : ℝ =>
        (∑ i : Fin 2, |softmax (xOf r + dOf r) i - softmax (xOf r) i|) /
          linfNorm (dOf r))
      (𝓝[>] 0) (𝓝 1) := by
  have hderiv : HasDerivAt (fun r : ℝ => 4 * Real.sigmoid r - 2) 1 0 := by
    have h := ((Real.hasDerivAt_sigmoid 0).const_mul 4).sub_const 2
    have hval : 4 * (Real.sigmoid 0 * (1 - Real.sigmoid 0)) = (1 : ℝ) := by
      rw [Real.sigmoid_zero]; norm_num
    rwa [hval] at h
  have hslope := hderiv.tendsto_slope_zero_right
  refine Tendsto.congr' ?_ hslope
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  have hzero : 4 * Real.sigmoid 0 - 2 = 0 := by
    rw [Real.sigmoid_zero]; norm_num
  rw [softmax_l1_pair r hr0, linfNorm_dOf, abs_of_pos hr0, hzero, sub_zero,
    div_eq_mul_inv, smul_eq_mul]
  ring

/-- No constant below `1` works: the bound is sharp. -/
theorem softmax_l1_bound_is_sharp (c : ℝ) (hc : c < 1) :
    ∃ (x δ : Fin 2 → ℝ), 0 < linfNorm δ ∧
      c * linfNorm δ < ∑ i, |softmax (x + δ) i - softmax x i| := by
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      c < (∑ i : Fin 2, |softmax (xOf r + dOf r) i - softmax (xOf r) i|) /
        linfNorm (dOf r) :=
    softmax_l1_ratio_tendsto.eventually (isOpen_Ioi.mem_nhds hc)
  obtain ⟨r, hr⟩ := (hev.and self_mem_nhdsWithin).exists
  have hrpos : 0 < r := hr.2
  refine ⟨xOf r, dOf r, ?_, ?_⟩
  · rw [linfNorm_dOf, abs_of_pos hrpos]; exact hrpos
  · rw [linfNorm_dOf, abs_of_pos hrpos]
    have hr1 : c < (∑ i : Fin 2,
        |softmax (xOf r + dOf r) i - softmax (xOf r) i|) / r := by
      simpa [linfNorm_dOf, abs_of_pos hrpos] using hr.1
    have h := (lt_div_iff₀ hrpos).mp hr1
    exact h

end SilicaMine.Approx
