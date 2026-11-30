import SilicaMine.Approx.DeadlinePolicy

/-!
# Vacuity witness for `deadline-policy`

Concrete, non-degenerate instantiations of the frozen crossover contract.  The
witness parameters are `v = 1/2`, `η = 2 e^{-10}`, `n = 1`, `m = 1/2`; then
`crossoverBudget v η n = 10` and `maskConst · m² = 1.5 + √2 ≈ 2.914`.

Covered obligations from `contract.json`:

* the hypotheses are inhabited (`eta_pos`, `eta_lt_one`, `hv`, `hn`, `hm`, `hT`);
* `sparse_witness` at `T = 1` (`√5 + 1/2 < √10`);
* `dense_witness` at `T = 10` (`1 < √(1/2) + 1/2`);
* `both_sides`: `Is24Optimal` holds at `T = 1` and fails at `T = 10` at the same
  `(v, η, n, m)`, so it is neither always true nor always false;
* `roundsByDeadline_witness`: the two witnesses are realised by deadlines
  `Bnd = 2` and `Bnd = 11` with `k = c = 1`;
* `scoreRadius_witness_pos`: the radius is not identically zero;
* `maskConst_eq` / `maskConst_pos`: the constant is `6 + 4√2`, not a placeholder;
* `mask_attained`: the mask bound is attained at `w = (3,1,1,1)`,
  `x = (0,0,1,1)/√2`, so the `√2` is sharp;
* `top2_attained_at_sharp`: the frozen 2:4 value is attained at `w = (3,1,1,1)`;
* `e2e_zero` / `e2e_nontrivial`: the ℓ1 composition holds at `ε = 0` for
  `s' = s` and gives a strictly positive ℓ1 distance for a concrete pair.

All inequalities are discharged by `norm_num`, `nlinarith`, `field_simp` or
`Real.sqrt` lemmas; none is a definitional `rfl`.
-/

namespace DeadlinePolicyAudit

open scoped NNReal
open SilicaMine.Approx

/-! ### Hypothesis inhabitation -/

theorem hv : (0 : ℝ≥0) < 1 / 2 := by norm_num

theorem eta_pos : (0 : ℝ) < 2 * Real.exp (-10) := by positivity

/-- The other half of `0 < η < 1` at the witness parameter: the headline's
`hη1` is inhabited, not assumed away. -/
theorem eta_lt_one_w : (2 : ℝ) * Real.exp (-10) < 1 := eta_lt_one

theorem hm : (0 : ℝ) < 1 / 2 := by norm_num

theorem hn : 0 < (1 : ℕ) := by norm_num

theorem hT : 0 < (1 : ℕ) := by norm_num

/-! ### The two strict regimes -/

theorem sparse : scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 (2 * 1) + 1 / 2
    < scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 1 :=
  sparse_witness

theorem dense : scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 10
    < scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 (2 * 10) + 1 / 2 :=
  dense_witness

/-- Both sides at the same `(v, η, n, m)`: `Is24Optimal` holds at `T = 1` and
fails at `T = 10`. -/
theorem both_sides :
    Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 1 ∧
      ¬ Is24Optimal (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) (1 / 2) 1 10 := by
  constructor
  · exact le_of_lt sparse_witness
  · intro h
    exact absurd h (not_le.mpr dense_witness)

/-! ### Deadline feasibility -/

theorem feasible : roundsByDeadline 1 1 2 = 1 ∧ roundsByDeadline 1 1 11 = 10 :=
  roundsByDeadline_witness

/-! ### Non-zero radius and the constant -/

theorem radius_pos :
    0 < scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 1 := by
  rw [scoreRadius_witness 1]
  norm_num only [Nat.cast_one]
  rw [Real.sqrt_pos]
  norm_num

theorem const_eq : maskConst = 2 * (1 + Real.sqrt 2) ^ 2 := maskConst_eq

theorem const_pos : 0 < maskConst := maskConst_pos

/-! ### Sharpness of the mask and of the 2:4 value -/

/-- The sorted-by-magnitude group `w = (3,1,1,1)`. -/
noncomputable def wSharp : Fin 4 → ℝ := ![3, 1, 1, 1]

/-- The sharp unit vector `x = (0,0,1,1)/√2`. -/
noncomputable def xSharp : Fin 4 → ℝ := ![0, 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]

theorem xSharp_sq : (∑ i, xSharp i ^ 2) = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := by rw [Real.sqrt_pos]; norm_num
  simp only [xSharp, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Matrix.empty_val', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  field_simp
  nlinarith [hsq]

/-- `mask_score_le` is attained at `w = (3,1,1,1)`, `x = (0,0,1,1)/√2`. -/
theorem mask_attained :
    |wSharp 2 * xSharp 2 + wSharp 3 * xSharp 3| =
      maskScoreBound |wSharp 2| (Real.sqrt (∑ i, xSharp i ^ 2)) := by
  rw [xSharp_sq]
  simpa [wSharp, xSharp, maskScoreBound] using mask_score_sharp

/-- `top2_error_le_two_thirdsq` is attained at `w = (3,1,1,1)`. -/
theorem top2_attained_at_sharp :
    wSharp 2 ^ 2 + wSharp 3 ^ 2 = 2 * wSharp 2 ^ 2 := by
  norm_num [wSharp]

/-! ### The ℓ1 composition is not an empty implication -/

theorem e2e_zero (s : Fin 2 → ℝ) :
    (∑ j, |softmax s j - softmax s j|) ≤ 0 :=
  e2e_l1_le s s 0 (fun _ => by simp)

theorem softmax_zero_fin2 :
    softmax (0 : Fin 2 → ℝ) 0 = 1 / 2 ∧ softmax (0 : Fin 2 → ℝ) 1 = 1 / 2 := by
  constructor <;>
    norm_num [softmax, Fin.sum_univ_two, Real.exp_zero]

theorem softmax_log2_fin2 :
    softmax ![Real.log 2, (0 : ℝ)] 0 = 2 / 3 ∧
      softmax ![Real.log 2, (0 : ℝ)] 1 = 1 / 3 := by
  have hexp : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  constructor <;>
    norm_num [softmax, Fin.sum_univ_two, Real.exp_zero, hexp]

/-- The concrete perturbed pair has ℓ1 distance `1/3`. -/
theorem e2e_positive :
    (∑ j : Fin 2,
        |softmax (0 : Fin 2 → ℝ) j - softmax ![Real.log 2, (0 : ℝ)] j|) = 1 / 3 := by
  rw [Fin.sum_univ_two, softmax_zero_fin2.1, softmax_zero_fin2.2,
    softmax_log2_fin2.1, softmax_log2_fin2.2]
  norm_num

/-- The composition applies both at `ε = 0` and at a positive `ε` with a
strictly positive ℓ1 distance. -/
theorem e2e_nontrivial :
    (∑ j : Fin 2,
        |softmax (0 : Fin 2 → ℝ) j - softmax ![Real.log 2, (0 : ℝ)] j|) ≤ 1 ∧
      0 < (∑ j : Fin 2,
        |softmax (0 : Fin 2 → ℝ) j - softmax ![Real.log 2, (0 : ℝ)] j|) := by
  constructor
  · have h : ∀ j : Fin 2, |(0 : Fin 2 → ℝ) j - ![Real.log 2, (0 : ℝ)] j| ≤ 1 := by
      intro j
      fin_cases j <;> simp
      have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      rw [abs_of_pos hlog]
      have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
      linarith
    simpa using e2e_l1_le ![Real.log 2, (0 : ℝ)] (0 : Fin 2 → ℝ) 1 h
  · rw [e2e_positive]; norm_num

end DeadlinePolicyAudit
