import SilicaMine.Approx.SaturatingAccum

/-!
# Vacuity witnesses for the `sat-accum-sr` task

This audit file checks that the hypotheses of the main theorems of
`SilicaMine.Approx.SaturatingAccum` are satisfiable and that the conclusions
are non-trivial facts, not vacuous ones.  Every statement below is a concrete
instance or an explicit computation.

Covered:

* the clamp really clamps, is bounded, and its overflow penalty is exact;
* the saturating accumulator with `valid`/`ready` stall control: a concrete
  input stream shows that stalls leave the state untouched, that the
  no-overflow condition is satisfiable, and that the error bound is attained
  with equality (so it is tight, hence not vacuous);
* stochastic rounding: concrete fractional parts, the up/down branches really
  differ, the expectation is exact, and the variance is `3 / 16 ≤ 1 / 4`.
-/

namespace SilicaMine.Approx

open scoped BigOperators
open SilicaMine.Core

noncomputable section

/-! ## The symmetric saturation clamp -/

/-- The clamp really limits values above the range. -/
example : satClamp 2 3 = 2 := by norm_num [satClamp]

/-- The clamp really limits values below the range. -/
example : satClamp 2 (-3) = -2 := by norm_num [satClamp]

/-- Inside the range the clamp does nothing. -/
example : satClamp 2 (1 / 2) = 1 / 2 := by norm_num [satClamp]

/-- The clamp is bounded, instantiated at `M = 2`, `x = 5`. -/
example : -2 ≤ satClamp 2 5 ∧ satClamp 2 5 ≤ 2 :=
  satClamp_bounded 2 5 (by norm_num)

/-- The overflow penalty is exactly `3` for `M = 2`, `x = 5`. -/
example : |satClamp 2 5 - 5| = 3 := by
  rw [satClamp_overflow_penalty 2 5 (by norm_num)]
  norm_num

/-- The clamp is genuinely contractive: it shortens a distance of `3` to `1`. -/
example : |satClamp 1 0 - satClamp 1 3| = 1 ∧ (1 : ℝ) < |0 - 3| := by
  constructor
  · norm_num [satClamp]
  · norm_num

/-! ## A concrete accumulator run -/

/-- Two firing beats (addend `1`, rounding perturbation `1 / 2`), then stalls. -/
def witInp : Nat → SatBeat := fun k =>
  if k = 0 then ⟨true, true, 1, 1 / 2⟩
  else if k = 1 then ⟨true, true, 1, 1 / 2⟩
  else ⟨false, false, 0, 0⟩

/-- The addends of `witInp` are bounded by `B = 1`. -/
theorem witInp_x_bound : ∀ k, |(witInp k).x| ≤ 1 := by
  intro k
  by_cases h0 : k = 0
  · simp [witInp, h0]
  · by_cases h1 : k = 1
    · simp [witInp, h1]
    · simp [witInp, h0, h1]

/-- The rounding perturbations of `witInp` are bounded by `ε_r = 1 / 2`. -/
theorem witInp_r_bound : ∀ k, |(witInp k).r| ≤ 1 / 2 := by
  intro k
  by_cases h0 : k = 0
  · simp [witInp, h0]
  · by_cases h1 : k = 1
    · simp [witInp, h1]
    · simp [witInp, h0, h1]

/-- After two firing beats the hardware accumulator holds `3`. -/
theorem wit_sat_run_two : satAccRun 10 witInp 2 = 3 := by
  simp [satAccRun, satAccCircuit, satAccStep, SeqCircuit.run_succ, witInp,
    satBeatFire, SilicaMine.Protocol.fire, satClamp]
  norm_num

/-- After two firing beats the exact reference accumulator holds `2`. -/
theorem wit_exact_run_two : exactAccRun witInp 2 = 2 := by
  simp [exactAccRun, exactAccCircuit, exactAccStep, SeqCircuit.run_succ, witInp,
    satBeatFire, SilicaMine.Protocol.fire]
  norm_num

/-- Two firing cycles out of the first two cycles. -/
theorem wit_active_two : activeFires witInp 2 = 2 := by
  unfold activeFires
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [witInp, satBeatFire, SilicaMine.Protocol.fire]
  norm_num

/-- No saturation penalty is paid on the witness run. -/
theorem wit_penalty_two : overflowPenalty 10 witInp 2 = 0 := by
  unfold overflowPenalty
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [witInp, satBeatFire, SilicaMine.Protocol.fire, satAccRun, satAccCircuit,
    satAccStep, SeqCircuit.run_succ, satClamp]
  norm_num

/-- The no-overflow hypothesis `activeFires * (B + ε_r) ≤ M` is satisfiable. -/
example : activeFires witInp 2 * (1 + 1 / 2) ≤ 10 := by
  rw [wit_active_two]
  norm_num

/-- Consequently the clamp is inactive during the first two cycles of the
witness run, exactly as `satAcc_no_overflow` predicts. -/
example : ∀ k ≤ 2, (satAccCircuit 10).run witInp k = (rawAccCircuit).run witInp k :=
  satAcc_no_overflow 10 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    witInp 2 witInp_x_bound witInp_r_bound (by rw [wit_active_two]; norm_num)

/-- The unclamped trajectory is bounded by the number of firing cycles times the
per-cycle magnitude; on the witness run this reads `|3| ≤ 2 * (1 + 1 / 2)`. -/
example : |rawAccRun witInp 2| ≤ activeFires witInp 2 * (1 + 1 / 2) :=
  rawAccRun_abs_le_fires 1 (1 / 2) (by norm_num) (by norm_num) witInp
    witInp_x_bound witInp_r_bound 2

/-- The third cycle is a stall, so the state is frozen. -/
example : satAccRun 10 witInp 3 = satAccRun 10 witInp 2 :=
  (satAcc_run_stall 10 witInp 2 (by
    simp [witInp, satBeatFire, SilicaMine.Protocol.fire])).1

/-- The error bound is attained with equality on the witness run: the error is
`1 = 2 * (1 / 2) + 0`, so the bound is tight and the theorem is not vacuous. -/
example :
    |satAccRun 10 witInp 2 - exactAccRun witInp 2|
      = activeFires witInp 2 * (1 / 2) + overflowPenalty 10 witInp 2 := by
  rw [wit_sat_run_two, wit_exact_run_two, wit_active_two, wit_penalty_two]
  norm_num

/-- The general bound applies to the witness run and yields the non-trivial
inequality `1 ≤ 1`. -/
example :
    |satAccRun 10 witInp 2 - exactAccRun witInp 2|
      ≤ activeFires witInp 2 * (1 / 2) + overflowPenalty 10 witInp 2 :=
  satAcc_error_bound 10 (1 / 2) (by norm_num) witInp witInp_r_bound 2

/-- A genuinely overflowing stream: one beat with addend `5` at `M = 1`. -/
def ovfInp : Nat → SatBeat := fun k =>
  if k = 0 then ⟨true, true, 5, 0⟩ else ⟨false, false, 0, 0⟩

/-- On the overflowing stream the clamp takes effect: the hardware holds `1`. -/
theorem ovf_sat_run : satAccRun 1 ovfInp 1 = 1 := by
  simp [satAccRun, satAccCircuit, satAccStep, SeqCircuit.run_succ, ovfInp,
    satBeatFire, SilicaMine.Protocol.fire, satClamp]

/-- The reference accumulator holds `5`. -/
theorem ovf_exact_run : exactAccRun ovfInp 1 = 5 := by
  simp [exactAccRun, exactAccCircuit, exactAccStep, SeqCircuit.run_succ, ovfInp,
    satBeatFire, SilicaMine.Protocol.fire]

/-- The overflow penalty is `4`, so the error bound `4 ≤ 0 + 4` is attained. -/
theorem ovf_penalty : overflowPenalty 1 ovfInp 1 = 4 := by
  unfold overflowPenalty
  rw [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [ovfInp, satBeatFire, SilicaMine.Protocol.fire, satAccRun, satAccCircuit]
  norm_num

/-- The no-overflow hypothesis really fails in this overflowing case, so the
hypothesis of `satAcc_no_overflow` is a genuine restriction. -/
example : ¬ ((1 : ℝ) * (5 + 0) ≤ 1) := by norm_num

/-- The error bound holds and is attained on the overflowing stream. -/
example :
    |satAccRun 1 ovfInp 1 - exactAccRun ovfInp 1|
      = activeFires ovfInp 1 * 0 + overflowPenalty 1 ovfInp 1 := by
  rw [ovf_sat_run, ovf_exact_run, ovf_penalty]
  unfold activeFires
  rw [Finset.sum_range_succ, Finset.sum_range_zero]
  simp [ovfInp, satBeatFire, SilicaMine.Protocol.fire]
  norm_num

/-! ## Stochastic rounding -/

/-- `3 / 4` has fractional part `3 / 4`. -/
example : frac ((3 : ℝ) / 4) = 3 / 4 := by
  unfold frac
  norm_num

/-- The two rounding branches of `3 / 4` really differ: `1` versus `0`. -/
theorem sr_branches_differ :
    stochasticRound true ((3 : ℝ) / 4) = 1 ∧ stochasticRound false ((3 : ℝ) / 4) = 0 := by
  constructor <;> · unfold stochasticRound; norm_num

/-- Stochastic rounding of `3 / 4` is unbiased: the weighted average of the two
branches is `(3 / 4) * 1 + (1 / 4) * 0 = 3 / 4`. -/
example : bernoulliExpect (frac ((3 : ℝ) / 4))
    (fun u => stochasticRound u ((3 : ℝ) / 4)) = 3 / 4 :=
  stochastic_round_unbiased ((3 : ℝ) / 4)

/-- The variance of the stochastic rounding of `3 / 4` is `3 / 16`, well below
the `1 / 4` bound. -/
example : bernoulliVariance (frac ((3 : ℝ) / 4))
    (fun u => stochasticRound u ((3 : ℝ) / 4)) = 3 / 16 := by
  rw [stochastic_round_variance_eq]
  unfold frac
  norm_num

/-- The variance bound is attained at a fractional part of `1 / 2`, so it is
not a vacuous estimate. -/
example : bernoulliVariance (frac ((1 : ℝ) / 2))
    (fun u => stochasticRound u ((1 : ℝ) / 2)) = 1 / 4 := by
  rw [stochastic_round_variance_eq]
  unfold frac
  norm_num

/-- A two-element input vector for the unbounded-length sum theorem. -/
def twoVec : Fin 2 → ℝ := fun i => if i = 0 then 1 / 4 else 3 / 4

/-- Summing two independent stochastic roundings is unbiased. -/
example : piExpect 2 (fun i => frac (twoVec i))
    (fun u => ∑ i : Fin 2, stochasticRound (u i) (twoVec i)) = 1 := by
  have h := stochastic_round_sum_unbiased twoVec
  have hsum : (∑ i : Fin 2, twoVec i) = 1 := by
    simp [Fin.sum_univ_two, twoVec]
    norm_num
  rw [hsum] at h
  exact h

/-- The joint expectation is a genuine weighted average: expanding it for the
two-element vector gives `1`, matching the sum of the entries. -/
example : piExpect 2 (fun i => frac (twoVec i))
    (fun u => ∑ i : Fin 2, stochasticRound (u i) (twoVec i)) = 1 := by
  simp [piExpect, stochasticRound, twoVec, frac, Fin.sum_univ_two]
  norm_num

end

end SilicaMine.Approx
