import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SilicaMine.Approx.UniformQuant

/-!
# 2:4 structured-sparsity masks are optimal under unit-metric squared error

A 2:4 group is `w : Fin 4 → ℝ`; the hardware keeps two coordinates and zeroes
the other two.  This file freezes the group as **already sorted by
non-increasing magnitude**, `|w 3| ≤ |w 2| ≤ |w 1| ≤ |w 0|`, supplied as
hypotheses `h23 h12 h01` (nothing is sorted here), and writes `M` for the set of
**pruned (dropped)** coordinates with `M.card = 2`; the retained mask is `Mᶜ`.

The reconstruction error of a mask is the dropped squared mass
`pruneError w M = ∑ i ∈ M, w i ^ 2`, the `H = 1` corner of the OBS saliency
`w_q ^ 2` (Hassibi & Stork, 1993).

## Results

* `top2_mask_optimal` — every 2-of-4 pruning drops at least `w 2 ^ 2 + w 3 ^ 2`,
  the sum of the two smallest squared magnitudes.  Ties are allowed and the
  statement is a universal lower bound over the six masks: no uniqueness is
  claimed.
* `top2_attained` — the bound is realised by `M = {2, 3}`, so the value is the
  minimum and deserves the name "optimal value".
* `top2_kept_le` — the complement (retained) reading with the opposite
  inequality; keeping `M` as the *kept* set in the headline formula would be a
  different and much weaker statement (`w = (4,3,2,1)`, `M = {2,3}` satisfies it
  with equality even though that is the worst mask).
* `exchange_strict` — swapping a dropped coordinate for a strictly larger
  surviving magnitude strictly lowers the error.
* `top2_mask_optimal_iff` — the tie-correct separator: a mask attains the value
  **iff** every dropped magnitude is at most every retained one.  This is an
  `=`-valued `iff`, closed in magnitude, so tied masks are optimal together.
* `top2_error_le_two_thirdsq` — the value is at most `2 * w 2 ^ 2`, sharp when
  the two smallest magnitudes are equal.
* `argmin_not_unique`, `roundToInt_asym`, `tiebreak_matters` — the tie witness
  and the quantisation counterexample: round-to-nearest-ties-up is
  sign-asymmetric, so mask selection does **not** commute with quantisation
  (`w = (2, 3/2, -3/2, 0)`, step `1` gives quantised dropped masses `1` vs `4`).
  The contract records this as a counterexample only, never as a composition
  theorem.

The scope is unit-metric squared error for one group of four reals: no
Hessian-weighted OBS/SparseGPT objective, no N:M beyond 2 of 4, no transposable
masks, no training or hardware claim.
-/

namespace SilicaMine.Approx

/-- Squared mass of the pruned (dropped) coordinates of a 2:4 group.  `M` is the
**dropped** set; the retained mask is `Mᶜ` (2 of 4 kept). -/
def pruneError (w : Fin 4 → ℝ) (M : Finset (Fin 4)) : ℝ := ∑ i ∈ M, w i ^ 2

/-- **Headline.** For a group sorted by non-increasing magnitude, every 2:4
pruning discards at least the two smallest squared magnitudes.  This is a lower
bound over *all* two-element dropped sets: it makes no uniqueness claim, and it
is attained by `M = {2, 3}` (`top2_attained`). -/
theorem top2_mask_optimal (w : Fin 4 → ℝ)
    (h01 : |w 1| ≤ |w 0|) (h12 : |w 2| ≤ |w 1|) (h23 : |w 3| ≤ |w 2|)
    (M : Finset (Fin 4)) (hM : M.card = 2) :
    w 2 ^ 2 + w 3 ^ 2 ≤ pruneError w M := by
  have h20 : w 2 ^ 2 ≤ w 0 ^ 2 := by rw [sq_le_sq]; exact h12.trans h01
  have h21 : w 2 ^ 2 ≤ w 1 ^ 2 := by rw [sq_le_sq]; exact h12
  have h30 : w 3 ^ 2 ≤ w 0 ^ 2 := by rw [sq_le_sq]; exact h23.trans (h12.trans h01)
  have h31 : w 3 ^ 2 ≤ w 1 ^ 2 := by rw [sq_le_sq]; exact h23.trans h12
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hM
  fin_cases a <;> fin_cases b <;> simp_all [pruneError] <;> nlinarith

/-- Attainment: dropping `{2, 3}` realises the universal lower bound exactly. -/
theorem top2_attained (w : Fin 4 → ℝ) :
    pruneError w ({2, 3} : Finset (Fin 4)) = w 2 ^ 2 + w 3 ^ 2 := by
  simp [pruneError]

/-- Complement (kept) form of the headline: any retained two-set has kept
squared mass at most the top-2 mass.  This is the form in which the statement
is an optimality claim; the headline formula with `M` read as the kept set is
*not* (see the module docstring). -/
theorem top2_kept_le (w : Fin 4 → ℝ)
    (h01 : |w 1| ≤ |w 0|) (h12 : |w 2| ≤ |w 1|) (h23 : |w 3| ≤ |w 2|)
    (K : Finset (Fin 4)) (hK : K.card = 2) :
    ∑ i ∈ K, w i ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 := by
  have h20 : w 2 ^ 2 ≤ w 0 ^ 2 := by rw [sq_le_sq]; exact h12.trans h01
  have h21 : w 2 ^ 2 ≤ w 1 ^ 2 := by rw [sq_le_sq]; exact h12
  have h30 : w 3 ^ 2 ≤ w 0 ^ 2 := by rw [sq_le_sq]; exact h23.trans (h12.trans h01)
  have h31 : w 3 ^ 2 ≤ w 1 ^ 2 := by rw [sq_le_sq]; exact h23.trans h12
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hK
  fin_cases a <;> fin_cases b <;> simp_all <;> nlinarith

/-- **Exchange.** If the dropped set keeps a smaller magnitude while a strictly
larger one survives, swapping the two strictly lowers the error.  No well-order
or sorting is used: this is a single `Finset.sum_erase_add` rewrite. -/
theorem exchange_strict (w : Fin 4 → ℝ) (M : Finset (Fin 4))
    {i j : Fin 4} (hi : i ∈ M) (hij : |w i| < |w j|) :
    ∑ k ∈ M, w k ^ 2 < ∑ k ∈ M.erase i, w k ^ 2 + w j ^ 2 := by
  have hsq : w i ^ 2 < w j ^ 2 := by rw [sq_lt_sq]; exact hij
  calc ∑ k ∈ M, w k ^ 2
      = ∑ k ∈ M.erase i, w k ^ 2 + w i ^ 2 :=
        (Finset.sum_erase_add (s := M) (f := fun k => w k ^ 2) hi).symm
    _ < ∑ k ∈ M.erase i, w k ^ 2 + w j ^ 2 := by linarith

/-- **Tie-correct characterisation.**  A dropped set attains the minimum value
iff every dropped magnitude is at most every kept one.  This is an `=`-valued
`iff`, not a uniqueness statement: several masks may satisfy the right-hand
side, and then all of them attain the same value. -/
theorem top2_mask_optimal_iff (w : Fin 4 → ℝ)
    (h01 : |w 1| ≤ |w 0|) (h12 : |w 2| ≤ |w 1|) (h23 : |w 3| ≤ |w 2|)
    (M : Finset (Fin 4)) (hM : M.card = 2) :
    pruneError w M = w 2 ^ 2 + w 3 ^ 2 ↔
      ∀ i ∈ M, ∀ j, j ∉ M → |w i| ≤ |w j| := by
  constructor
  · -- a violated separator admits a strictly cheaper exchange
    intro h i hi j hj
    by_contra hcon
    rw [not_le] at hcon
    have hdisj : Disjoint (M.erase i) ({j} : Finset (Fin 4)) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_erase]
      exact fun h => hj h.2
    have hcard : (M.erase i ∪ {j}).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hi, hM,
        Finset.card_singleton]
    have hlow := top2_mask_optimal w h01 h12 h23 (M.erase i ∪ {j}) hcard
    have hsplit : pruneError w (M.erase i ∪ {j}) =
        ∑ k ∈ M.erase i, w k ^ 2 + w j ^ 2 := by
      rw [pruneError, Finset.sum_union hdisj, Finset.sum_singleton]
    have hMsum : pruneError w M = ∑ k ∈ M.erase i, w k ^ 2 + w i ^ 2 := by
      rw [pruneError, ← Finset.sum_erase_add (s := M) (f := fun k => w k ^ 2) hi]
    have hsq : w j ^ 2 < w i ^ 2 := by rw [sq_lt_sq]; exact hcon
    rw [hsplit] at hlow
    rw [hMsum] at h
    linarith
  · -- the separator forces the dropped pair to be the two smallest
    intro hsep
    have hle : w 2 ^ 2 + w 3 ^ 2 ≤ pruneError w M :=
      top2_mask_optimal w h01 h12 h23 M hM
    have hsq : ∀ i ∈ M, ∀ j, j ∉ M → w i ^ 2 ≤ w j ^ 2 := by
      intro i hi j hj
      rw [sq_le_sq]
      exact hsep i hi j hj
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hM
    fin_cases a <;> fin_cases b <;>
      simp only [pruneError, Fin.isValue] at hle hsq ⊢ <;>
      simp_all [Fin.forall_fin_succ, Finset.mem_insert, Finset.mem_singleton] <;>
      linarith

/-- Sharp worst case: the value is at most twice the third-largest squared
magnitude, with equality iff the two smallest are equal (`{2,3}` exhausted). -/
theorem top2_error_le_two_thirdsq (w : Fin 4 → ℝ)
    (h23 : |w 3| ≤ |w 2|) :
    w 2 ^ 2 + w 3 ^ 2 ≤ 2 * w 2 ^ 2 := by
  have h : w 3 ^ 2 ≤ w 2 ^ 2 := by rw [sq_le_sq]; exact h23
  linarith

/-- Ties are real: with all four magnitudes equal every 2:4 mask is optimal, so
the theorem must not claim uniqueness. -/
theorem argmin_not_unique :
    pruneError (fun _ => (1 : ℝ)) ({0, 1} : Finset (Fin 4)) =
      pruneError (fun _ => (1 : ℝ)) ({2, 3} : Finset (Fin 4)) := by
  simp [pruneError]

/-- Quantisation does not commute with mask selection: `roundToInt` (ties go up)
is sign-asymmetric, so a magnitude tie is broken by the quantiser. -/
theorem roundToInt_asym :
    (roundToInt (3 / 2) : ℝ) = 2 ∧ (roundToInt (-(3 / 2)) : ℝ) = -1 := by
  constructor
  · unfold roundToInt; norm_num
  · unfold roundToInt; norm_num

/-- Concrete tie-break counterexample: `w = (2, 3/2, -3/2, 0)` with step `1`.
Dropping `{-3/2, 0}` costs `1`; dropping `{3/2, 0}` costs `4`.  Hence "top-2 of
the original weights" does not survive quantisation, and the contract does not
claim that it does. -/
theorem tiebreak_matters :
    |quantize 1 (-(3 / 2))| ^ 2 + |quantize 1 0| ^ 2 = 1 ∧
      |quantize 1 (3 / 2)| ^ 2 + |quantize 1 0| ^ 2 = 4 := by
  constructor
  · unfold quantize roundToInt; norm_num
  · unfold quantize roundToInt; norm_num

end SilicaMine.Approx
