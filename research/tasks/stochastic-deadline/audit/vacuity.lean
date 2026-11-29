import SilicaMine.Approx.StochasticDeadline

/-!
# Vacuity witnesses for the deadline-indexed stochastic-rounding contract

Concrete instance: an infinite stream of fair coins, each round error `±1/2`.
The horizon is `T = 100` with `k = 3`, `c = 2`, so `D = 203` gives
`⌊(203−3)/2⌋ = 100`; the confidence is `η = 1/10` and the proxy is `v = 1/4`.
The radius is `r = √(log 20 / 200) ≈ 0.1224`.

The file exhibits three facts:

* the tail event is **non-empty**: the all-true coin stream has mean `1/2 ≥ r`;
* its complement is **non-empty**: the balanced stream (first 50 true) has mean `0`;
* the same contract at `T = 1` is true but weaker than the deterministic range
  bound `|mean| ≤ 1/2`, because `r(1) ≈ 1.224 > 1/2` (small-`T` vacuity).

No proof is weakened: the module is imported unchanged and the hypotheses
`0 < T`, `0 < v`, `0 < η < 1`, `iIndepFun` and the per-round sub-Gaussian proxy
are all discharged concretely.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SilicaMine.Approx

/-- One round error: `+1/2` on `true`, `-1/2` on `false`. -/
noncomputable def step (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (⟨1 / 2, by norm_num⟩ : unitInterval)

/-- The product space model: a stream of independent fair coins. -/
noncomputable def streamModel : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => fairCoin)

instance fairCoin_isProbability : IsProbabilityMeasure fairCoin := by
  unfold fairCoin
  infer_instance

instance streamModel_isProbability : IsProbabilityMeasure streamModel := by
  unfold streamModel
  infer_instance

/-- The stochastic-rounding error of round `i` reads coin `i`. -/
noncomputable def err (i : ℕ) (ω : ℕ → Bool) : ℝ := step (ω i)

/-- The all-true stream. -/
def allTrue : ℕ → Bool := fun _ => true

/-- The balanced stream: the first 50 coins are true, the rest false. -/
def balanced : ℕ → Bool := fun i => decide (i < 50)

lemma measurable_step : Measurable step := measurable_of_finite _

lemma measurable_err (i : ℕ) : Measurable (err i) := by
  unfold err
  exact measurable_step.comp (measurable_pi_apply i)

lemma integral_err (i : ℕ) : ∫ ω, err i ω ∂streamModel = 0 := by
  have hmarg : streamModel.map (fun ω => ω i) = fairCoin :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => fairCoin) i
  have hstep : AEStronglyMeasurable step (streamModel.map (fun ω => ω i)) :=
    measurable_step.aestronglyMeasurable
  calc ∫ ω, err i ω ∂streamModel
      = ∫ b, step b ∂(streamModel.map (fun ω => ω i)) := by
        rw [integral_map (measurable_pi_apply i).aemeasurable hstep]
        rfl
    _ = ∫ b, step b ∂fairCoin := by rw [hmarg]
    _ = 0 := by
        unfold fairCoin
        rw [ProbabilityTheory.integral_bernoulliMeasure]
        norm_num [step]

/-- Each round error is sub-Gaussian with proxy `1/4 = ((1/2 − (−1/2))/2)²`. -/
lemma hasSubgaussian_err (i : ℕ) :
    HasSubgaussianMGF (err i) (1 / 4 : ℝ≥0) streamModel := by
  have hm : AEMeasurable (err i) streamModel := (measurable_err i).aemeasurable
  have hb : ∀ᵐ ω ∂streamModel, err i ω ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    filter_upwards with ω
    unfold err step
    split_ifs <;> norm_num
  have hc : streamModel[err i] = 0 := integral_err i
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -(1 / 2)) (b := 1 / 2) hm hb hc
  convert h using 2
  have h1 : (1 / 2 : ℝ) - (-(1 / 2)) = 1 := by norm_num
  rw [h1, nnNorm_one]
  norm_num

/-- The round errors are independent because they read independent coins. -/
lemma iIndepFun_err : iIndepFun err streamModel := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => fairCoin) (X := fun _ : ℕ => step)
    (fun _ => measurable_step)
  show iIndepFun (fun i ω => step (ω i)) streamModel
  exact h

/-- The concrete deadline contract at `T = 100`, `D = 203`, `v = 1/4`, `η = 1/10`. -/
theorem contract_100 :
    streamModel.real {ω | srRadius (1 / 4) (1 / 10) 100 ≤
      |(∑ i ∈ Finset.range 100, err i ω) / (100 : ℝ)|} ≤ 1 / 10 :=
  sr_deadline_mean_tail err (1 / 4) 3 2 203 100 (by norm_num [roundsByDeadline]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun i _ => hasSubgaussian_err i) iIndepFun_err

/-- The all-true stream sums to `100 · 1/2`, so its normalized mean is `1/2`. -/
lemma mean_allTrue :
    (∑ i ∈ Finset.range 100, err i allTrue) / (100 : ℝ) = 1 / 2 := by
  have hsum : ∑ i ∈ Finset.range 100, err i allTrue = 100 * (1 / 2) := by
    have hconst : ∀ i ∈ Finset.range 100, err i allTrue = 1 / 2 := by
      intro i _
      simp [err, step, allTrue]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    norm_num
  rw [hsum]
  norm_num

/-- The balanced stream cancels: 50 rounds of `+1/2` and 50 of `−1/2`. -/
lemma mean_balanced :
    (∑ i ∈ Finset.range 100, err i balanced) / (100 : ℝ) = 0 := by
  have hfirst : ∑ i ∈ Finset.range 50, err i balanced = 50 * (1 / 2) := by
    have hconst : ∀ i ∈ Finset.range 50, err i balanced = 1 / 2 := by
      intro i hi
      have hi' : i < 50 := Finset.mem_range.1 hi
      simp [err, step, balanced, hi']
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    norm_num
  have hsecond : ∑ i ∈ Finset.range 50, err (50 + i) balanced = 50 * (-(1 / 2)) := by
    have hconst : ∀ i ∈ Finset.range 50, err (50 + i) balanced = -(1 / 2) := by
      intro i hi
      have hi' : i < 50 := Finset.mem_range.1 hi
      have hge : ¬ 50 + i < 50 := by omega
      simp [err, step, balanced, hge]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    norm_num
  have hsplit := Finset.sum_range_add (fun i => err i balanced) 50 50
  have htotal : ∑ i ∈ Finset.range 100, err i balanced = 0 := by
    rw [show 50 + 50 = 100 by norm_num] at hsplit
    rw [hsplit, hfirst, hsecond]
    norm_num
  rw [htotal]
  norm_num

/-- The radius at `T = 100` is at most `1/2`; the slack is huge
(`log 20 < 50`), so the all-true mean `1/2` lies in the tail event. -/
lemma radius_100_le_half : srRadius (1 / 4) (1 / 10) 100 ≤ 1 / 2 := by
  unfold srRadius
  rw [show (2 : ℝ) / (1 / 10) = 20 by norm_num]
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hlog : Real.log 20 < 50 := by
    have h := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num) (by norm_num)
    linarith
  push_cast
  nlinarith

/-- The radius at `T = 100` is positive, so the balanced mean `0` lies outside
the tail event. -/
lemma radius_100_pos : 0 < srRadius (1 / 4) (1 / 10) 100 := by
  unfold srRadius
  rw [show (2 : ℝ) / (1 / 10) = 20 by norm_num]
  apply Real.sqrt_pos.2
  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num)
  push_cast
  nlinarith

/-- Witness 1: the all-true stream is in the tail event. -/
theorem tail_event_nonempty :
    allTrue ∈ {ω : ℕ → Bool | srRadius (1 / 4) (1 / 10) 100 ≤
      |(∑ i ∈ Finset.range 100, err i ω) / (100 : ℝ)|} := by
  simp only [Set.mem_ofPred_eq, mean_allTrue]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact radius_100_le_half

/-- Witness 2: the balanced stream is outside the tail event, so the event is
not the whole space. -/
theorem tail_complement_nonempty :
    balanced ∉ {ω : ℕ → Bool | srRadius (1 / 4) (1 / 10) 100 ≤
      |(∑ i ∈ Finset.range 100, err i ω) / (100 : ℝ)|} := by
  simp only [Set.mem_ofPred_eq, mean_balanced, abs_zero]
  exact not_le.2 radius_100_pos

/- The counterexample to a naive "radii always grow" reading: the raw sum's
radius at `T = 100` would be `10` times the mean radius.  Recorded as a comment
only; the Lean statement below is the deadline contract itself. -/

/-- Small-`T` witness: the same contract at `T = 1` (`D = 5`) is true, but its
radius `≈ 1.224` exceeds the deterministic range bound `1/2`. -/
theorem contract_small_T :
    streamModel.real {ω | srRadius (1 / 4) (1 / 10) 1 ≤
      |(∑ i ∈ Finset.range 1, err i ω) / (1 : ℝ)|} ≤ 1 / 10 :=
  sr_deadline_mean_tail err (1 / 4) 3 2 5 1 (by norm_num [roundsByDeadline]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun i _ => hasSubgaussian_err i) iIndepFun_err

/-- At `T = 1` the radius is larger than the whole deterministic range `1/2`:
the bound is true but non-informative. -/
theorem radius_one_gt_half : (1 / 2 : ℝ) < srRadius (1 / 4) (1 / 10) 1 := by
  unfold srRadius
  rw [show (2 : ℝ) / (1 / 10) = 20 by norm_num]
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hexp : Real.exp (1 / 2) < 20 := by
    have h1 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
    exact h1.trans (Real.exp_one_lt_three.trans (by norm_num))
  have hlog : (1 / 2 : ℝ) < Real.log 20 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
  push_cast
  nlinarith

/-- The invariants of the witnesses, packaged for the audit log. -/
theorem vacuity_summary :
    (srRadius (1 / 4) (1 / 10) 100 ≤ 1 / 2) ∧
      (0 < srRadius (1 / 4) (1 / 10) 100) ∧
      (1 / 2 : ℝ) < srRadius (1 / 4) (1 / 10) 1 :=
  ⟨radius_100_le_half, radius_100_pos, radius_one_gt_half⟩

#print axioms SilicaMine.Approx.sr_deadline_mean_tail
#print axioms SilicaMine.Approx.sr_deadline_latency
#print axioms SilicaMine.Approx.sr_deadline_contract
#print axioms SilicaMine.Approx.srRadius_antitone
#print axioms SilicaMine.Approx.sr_deadline_epsilon
#print axioms SilicaMine.Approx.sr_deadline_of_tail

end SilicaMine.Approx
