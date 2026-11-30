import Mathlib
/-
# Reference probe for `deadline-policy` (G0, 2026-12-01)

Self-contained Mathlib-only probe of the whole headline chain.  It **cannot
import** `SilicaMine.Approx.StochasticDeadline` on this host (the project oleans
are not built), so `srRadius` below is a local copy that is byte-identical to the
frozen definition; `roundsByDeadline` is copied for the deadline witness.

Run with:

    export PATH="$HOME/.elan/bin:$PATH"
    lake env lean research/tasks/deadline-policy/sketches/Probe.lean

Last run: exit 0, axioms `[propext, Classical.choice, Quot.sound]` on
`policy_crossover_iff`, `sparse_witness`, `dense_witness`.

This file is evidence for G0/G2 feasibility, not the G3 deliverable: Stage 3
proves the same statements inside `SilicaMine/Approx/DeadlinePolicy.lean`
against the real frozen imports.
-/

namespace Probe

open scoped NNReal

noncomputable def srRadius (v : ℝ≥0) (η : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (2 * (v : ℝ) * Real.log (2 / η) / (T : ℝ))

theorem A {η : ℝ} {n : ℕ} (hη0 : 0 < η) (hn : 0 < n) :
    Real.log (2 / (η / (n : ℝ))) = Real.log (2 * (n : ℝ) / η) := by
  have hn' : ((n : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  have hη' : η ≠ 0 := ne_of_gt hη0
  congr 1
  field_simp

/-- Abstract crossover kernel keyed on `K = 2 v log(2n/η)`. -/
theorem crossover {K m : ℝ} {T : ℕ} (hK : 0 < K) (hm : 0 < m) (hT : 0 < T) :
    (Real.sqrt (K / (2 * (T : ℝ))) + m ≤ Real.sqrt (K / (T : ℝ))) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2) ≤ K := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by rw [Real.sqrt_pos]; norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set b : ℝ := Real.sqrt (K / (2 * (T : ℝ))) with hbdef
  set a : ℝ := Real.sqrt (K / (T : ℝ)) with hadef
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = K / (2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
  have haeq : a = Real.sqrt 2 * b := by
    rw [hadef, hbdef,
      show K / (T : ℝ) = 2 * (K / (2 * (T : ℝ))) by field_simp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hkey : ((1 + Real.sqrt 2) * m) ^ 2 = (3 + 2 * Real.sqrt 2) * m ^ 2 := by
    nlinarith [hsq2]
  have hpos : (0 : ℝ) < (1 + Real.sqrt 2) * m := by
    nlinarith [Real.sqrt_nonneg 2, hm]
  have step1 : (b + m ≤ a) ↔ ((1 + Real.sqrt 2) * m ≤ b) := by
    constructor
    · intro h
      have hc : (0:ℝ) ≤ 1 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      have hmul := mul_le_mul_of_nonneg_left h hc
      have hb1 : (1 + Real.sqrt 2) * a = (1 + Real.sqrt 2) * b + b := by
        rw [haeq]; nlinarith [hsq2]
      nlinarith [hmul, hb1]
    · intro h
      have hs2 : (1:ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ Real.sqrt 2 - 1)
      have hid : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith [hsq2]
      have h1 : m ≤ (Real.sqrt 2 - 1) * b := by nlinarith [hmul, hid]
      nlinarith [h1, haeq, hsq2, hsqrt2]
  have step2 : ((1 + Real.sqrt 2) * m ≤ b) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2) ≤ K := by
    constructor
    · intro h
      have h2 : ((1 + Real.sqrt 2) * m) ^ 2 ≤ b ^ 2 := by nlinarith [h, hb0, hpos]
      rw [hkey, hb2] at h2
      have hmul : (2 * (T : ℝ)) * ((3 + 2 * Real.sqrt 2) * m ^ 2)
          ≤ (2 * (T : ℝ)) * (K / (2 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hrhs : (2 * (T : ℝ)) * (K / (2 * (T : ℝ))) = K := by field_simp
      rw [hrhs] at hmul
      nlinarith [hmul, hsq2]
    · intro h
      have hstep : (3 + 2 * Real.sqrt 2) * m ^ 2 ≤ K / (2 * (T : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [h, hsq2]
      have h2 : ((1 + Real.sqrt 2) * m) ^ 2 ≤ b ^ 2 := by rw [hkey, hb2]; exact hstep
      have habs : |(1 + Real.sqrt 2) * m| ≤ |b| := by
        rw [← sq_le_sq]; exact h2
      have hx : |(1 + Real.sqrt 2) * m| = (1 + Real.sqrt 2) * m := abs_of_nonneg (le_of_lt hpos)
      rwa [hx, abs_of_nonneg hb0] at habs
  exact step1.trans step2

/-- **Headline shape**, with `K` as a local definition. -/
theorem policy_crossover_iff {v : ℝ≥0} {η m : ℝ} {n T : ℕ}
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) (hn : 0 < n) (hm : 0 < m) (hT : 0 < T) :
    (srRadius v (η / n) (2 * T) + m ≤ srRadius v (η / n) T) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2)
        ≤ 2 * (v : ℝ) * Real.log (2 * (n : ℝ) / η) := by
  have hlog := A (η := η) (n := n) hη0 hn
  have hnR : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set K : ℝ := 2 * (v : ℝ) * Real.log (2 * (n : ℝ) / η) with hKdef
  have hKpos : 0 < K := by
    have hv' : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
    have h1 : (1:ℝ) < 2 * (n : ℝ) / η := by
      rw [lt_div_iff₀ hη0]
      nlinarith
    have := Real.log_pos h1
    rw [hKdef]; nlinarith
  have hval : ∀ T : ℕ, srRadius v (η / n) T = Real.sqrt (K / (T : ℝ)) := by
    intro T
    unfold srRadius
    rw [hlog, ← hKdef]
  have h2T : srRadius v (η / n) (2 * T) = Real.sqrt (K / (2 * (T : ℝ))) := by
    have := hval (2 * T)
    rwa [show ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]] at this
  rw [h2T, hval T]
  exact crossover hKpos hm hT



/-- Witness parameters: `n = 1`, `η = 2e^{−10}` gives `log(2n/η) = 10`. -/
theorem log_witness : Real.log (2 * (1 : ℝ) / (2 * Real.exp (-10))) = 10 := by
  have h : 2 * (1 : ℝ) / (2 * Real.exp (-10)) = Real.exp 10 := by
    rw [Real.exp_neg]
    field_simp
  rw [h, Real.log_exp]

theorem eta_lt_one : (2:ℝ) * Real.exp (-10) < 1 := by
  have hpos : (0:ℝ) < 2 * Real.exp (-10) := by positivity
  have hlog : Real.log (2 * Real.exp (-10)) < 0 := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero (-10)), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc (2:ℝ) * Real.exp (-10) = Real.exp (Real.log (2 * Real.exp (-10))) :=
        (Real.exp_log hpos).symm
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog
    _ = 1 := Real.exp_zero

theorem srRadius_witness (T : ℕ) :
    srRadius (1/2 : ℝ≥0) (2 * Real.exp (-10) / 1) T = Real.sqrt (10 / (T : ℝ)) := by
  unfold srRadius
  rw [show (2:ℝ) / (2 * Real.exp (-10) / (1:ℝ)) = 2 * (1:ℝ) / (2 * Real.exp (-10)) by
    norm_num]
  rw [log_witness]
  norm_num

/-- **Sparse wins under a tight deadline** (`T = 1`, `m = 1/2`). -/
theorem sparse_witness :
    srRadius (1/2 : ℝ≥0) (2 * Real.exp (-10) / 1) 2 + 1/2
      < srRadius (1/2 : ℝ≥0) (2 * Real.exp (-10) / 1) 1 := by
  rw [srRadius_witness 2, srRadius_witness 1]
  norm_num only [Nat.cast_ofNat]
  have h5 : Real.sqrt 5 < 5/2 := by
    rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 5/2)]; norm_num
  have h10 : (3:ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num
  linarith

/-- **Dense wins under a loose deadline** (`T = 10`, `m = 1/2`), via the iff. -/
theorem dense_witness :
    srRadius (1/2 : ℝ≥0) (2 * Real.exp (-10) / 1) 10
      < srRadius (1/2 : ℝ≥0) (2 * Real.exp (-10) / 1) 20 + 1/2 := by
  have hnot : ¬ ((10 : ℝ) * ((6 + 4 * Real.sqrt 2) * ((1:ℝ)/2) ^ 2)
      ≤ 2 * ((1/2 : ℝ≥0) : ℝ) * Real.log (2 * (1 : ℝ) / (2 * Real.exp (-10)))) := by
    rw [log_witness]
    push_cast
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : (0:ℝ) < Real.sqrt 2 := by rw [Real.sqrt_pos]; norm_num
    nlinarith
  have hiff := policy_crossover_iff (v := (1/2 : ℝ≥0)) (η := 2 * Real.exp (-10))
    (m := 1/2) (n := 1) (T := 10) (by norm_num) (by positivity) eta_lt_one
    (by norm_num) (by norm_num) (by norm_num)
  refine lt_of_not_ge (fun h => hnot (hiff.1 h))

#print axioms Probe.policy_crossover_iff
#print axioms Probe.sparse_witness
#print axioms Probe.dense_witness

end Probe
