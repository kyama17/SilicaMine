import SilicaMine.Approx.SoftmaxSensitivity

/-!
# Vacuity witness for `softmax-l1`

A concrete, non-degenerate instantiation of the sharp ℓ∞ → ℓ1 softmax bound.

* `∑ i : Fin 2, |softmax (log 2, -log 2) i - softmax (0, 0) i| = 3 / 5`,
  so the left-hand side of the contract theorem is strictly positive (the
  theorem is not applied to `0 = 0`);
* `linfNorm (log 2, -log 2) = log 2 > 0`, so the right-hand side is not `0`
  either;
* the contract theorem therefore instantiates to the non-trivial numeric
  inequality `3/5 ≤ log 2`;
* the extremal `n = 2` family `xOf r`, `dOf r` has `linfNorm (dOf r) = r` and
  `softmax (xOf r + dOf r) = ![σ r, σ (-r)]` for `r > 0`, and its ℓ1 distance
  is `4 σ r - 2 = 2 tanh (r/2)`, so the sharpness limit is about a real family.
-/

namespace SoftmaxL1Audit

open SilicaMine.Approx

/-- The vacuity test point `(log 2, -log 2)`. -/
noncomputable def v : Fin 2 → ℝ := ![Real.log 2, -Real.log 2]

theorem exp_log_two : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)

theorem exp_neg_log_two : Real.exp (-Real.log 2) = 1 / 2 := by
  rw [Real.exp_neg, exp_log_two]; norm_num

/-- The softmax of the test point, coordinate `0`. -/
theorem softmax_v_zero : softmax v 0 = 4 / 5 := by
  simp only [softmax, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [exp_log_two, exp_neg_log_two]; norm_num

/-- The softmax of the test point, coordinate `1`. -/
theorem softmax_v_one : softmax v 1 = 1 / 5 := by
  simp only [softmax, v, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  rw [exp_log_two, exp_neg_log_two]; norm_num

/-- The softmax of the zero vector, coordinate `0`. -/
theorem softmax_zero_zero : softmax (0 : Fin 2 → ℝ) 0 = 1 / 2 := by
  simp only [softmax, Pi.zero_apply, Fin.sum_univ_two]
  norm_num

/-- The softmax of the zero vector, coordinate `1`. -/
theorem softmax_zero_one : softmax (0 : Fin 2 → ℝ) 1 = 1 / 2 := by
  simp only [softmax, Pi.zero_apply, Fin.sum_univ_two]
  norm_num

/-- A concrete positive ℓ1 distance: `3/5`. -/
theorem l1_v_zero :
    (∑ i : Fin 2, |softmax v i - softmax (0 : Fin 2 → ℝ) i|) = 3 / 5 := by
  rw [Fin.sum_univ_two, softmax_v_zero, softmax_v_one, softmax_zero_zero,
    softmax_zero_one]
  norm_num

/-- The norm at the test point is `log 2`, strictly positive. -/
theorem linfNorm_v : linfNorm v = Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  apply le_antisymm
  · apply linfNorm_le
    intro i
    fin_cases i <;> simp [v, abs_of_pos hlog]
  · have h := abs_le_linfNorm v 0
    simpa [v, abs_of_pos hlog] using h

/-- The contract theorem instantiates non-trivially: `3/5 ≤ log 2`. -/
theorem contract_at_v : (3 / 5 : ℝ) ≤ Real.log 2 := by
  have h := softmax_l1_lipschitz (0 : Fin 2 → ℝ) v
  have hz : (0 : Fin 2 → ℝ) + v = v := by funext i; simp
  rw [hz, l1_v_zero, linfNorm_v] at h
  exact h

/-- The extremal family is a real instance: `softmax (xOf r + dOf r) = ![σ r, σ (-r)]`. -/
theorem extremal_softmax (r : ℝ) :
    softmax (xOf r + dOf r) = ![Real.sigmoid r, Real.sigmoid (-r)] := by
  funext i
  fin_cases i
  · simpa using softmax_xOfd_zero r
  · simpa using softmax_xOfd_one r

/-- The extremal perturbation has ℓ∞ norm `r` for `r > 0`. -/
theorem extremal_norm (r : ℝ) (hr : 0 < r) : linfNorm (dOf r) = r := by
  rw [linfNorm_dOf, abs_of_pos hr]

/-- The extremal ℓ1 distance is `4 σ r - 2 = 2 tanh (r/2)`. -/
theorem extremal_l1 (r : ℝ) (hr : 0 < r) :
    (∑ i : Fin 2, |softmax (xOf r + dOf r) i - softmax (xOf r) i|) =
      4 * Real.sigmoid r - 2 :=
  softmax_l1_pair r hr

end SoftmaxL1Audit
