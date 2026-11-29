import Mathlib

/-!
# G2 skeleton: deadline-indexed stochastic-rounding mean-error contract

Stage-2/Stage-3 reference copy of the frozen signatures in
`SilicaMine/Approx/StochasticDeadline.lean`.  It is typechecked with
`lake env lean research/tasks/stochastic-deadline/sketches/Skeleton.lean` and is
kept outside `SilicaMine/` so it can be audited in isolation.

## Original module documentation

A `k + c·T` pipeline performs `T` stochastic-rounding accumulation steps after
`k` startup cycles, with `c` cycles per step.  Given a deadline `D`, the number
of steps that fit is `T(D) = ⌊(D − k) / c⌋`, and the end-to-end latency is
`k + c·T(D)`.

This module freezes the **normalized** error contract for such a pipeline: if
each round error `X i` is mean-zero sub-Gaussian with proxy `v`, the normalized
accumulator output `(∑_{i<T} X i) / T` exceeds the radius

`r(T) = √(2 v log(2/η) / T)`

with probability at most `η`.  The deadline enters through `T(D)`, so `r` is a
**decreasing** function of the deadline (`srRadius_antitone`), and its exact
inversion is `2 v log(2/η) ≤ ε² T` (`sr_deadline_epsilon`).  The deterministic
latency half is the companion `sr_deadline_latency`; the explicit conjunction
`sr_deadline_contract` is a corollary, deliberately **not** the headline.

The tail inequality itself is not new: it is Mathlib's sub-Gaussian Chernoff
bound, already packaged by FloatLib `Certificate.confidence` / `tail_delta` at
budget `T v`.  It is re-derived here only to keep the artifact self-contained
and auditable; `sr_deadline_of_tail` exposes the FloatLib-compatible shape
without importing FloatLib.

The normalization is load-bearing.  The raw sum has proxy `T v`, so its radius
`√(2 T v log(2/η))` **grows** like `√T`; for fixed `ε` the raw tail bound tends
to `1` as `T → ∞`.  "Longer deadline buys better accuracy" is false before
normalization and true after it.  The raw form is the negative result, not the
headline.

Scope: the model is a deterministic affine cost `k + c·T`; there is no random
latency, no entropy coupling between rounding and cycle count, no RTL or
cycle-accurate semantics, no bit-level SR law, and no sharp constant.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SilicaMine.Approx

/-- Rounds completed by deadline `D` in a `k + c·T` latency model. -/
noncomputable def roundsByDeadline (k c D : ℕ) : ℕ := (D - k) / c

/-- End-to-end latency of a `k`-stage pipeline with `c` cycles per round. -/
def pipelineLatency (k c T : ℕ) : ℕ := k + c * T

/-- Normalized error radius at confidence `1 - η` after `T` rounds with
per-round sub-Gaussian proxy `v`. -/
noncomputable def srRadius (v : ℝ≥0) (η : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (2 * (v : ℝ) * Real.log (2 / η) / (T : ℝ))

/-- The normalized, `T`-indexed tail hypothesis.  This is the shape supplied by
FloatLib `Certificate.confidence` at budget `T * v`, divided by `T`; it can be
assumed without importing FloatLib. -/
def TailBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (v : ℝ≥0) (η : ℝ) : Prop :=
  ∀ T : ℕ, 0 < T →
    μ.real {ω | srRadius v η T ≤
      |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η

/-! ## Deterministic latency -/

/-- The largest round count that fits the deadline still fits it: the latency
`k + c·⌊(D−k)/c⌋` never exceeds `D`. -/
theorem latency_le (k c D : ℕ) (hk : k ≤ D) :
    pipelineLatency k c (roundsByDeadline k c D) ≤ D := by
  unfold pipelineLatency roundsByDeadline
  have h' : c * ((D - k) / c) ≤ D - k := by
    simpa [mul_comm] using Nat.div_mul_le_self (D - k) c
  omega

/-- The deadline companion: the affine cost of the rounds selected by the
deadline is itself within the deadline. -/
theorem sr_deadline_latency (k c D : ℕ) (hk : k ≤ D) :
    pipelineLatency k c (roundsByDeadline k c D) ≤ D :=
  latency_le k c D hk

/-! ## The two-sided sub-Gaussian tail -/

/-- Two-sided Chernoff bound: a mean-zero sub-Gaussian `Y` with proxy `c`
exceeds `√(2 c log(2/η))` in absolute value with probability at most `η`. -/
theorem abs_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) {c : ℝ≥0} (hY : HasSubgaussianMGF Y c μ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hc : 0 < c) :
    μ.real {ω | Real.sqrt (2 * (c : ℝ) * Real.log (2 / η)) ≤ |Y ω|} ≤ η := by
  set L : ℝ := Real.log (2 / η) with hLdef
  have h2η : (0 : ℝ) < 2 / η := by positivity
  have hLpos : 0 < L := by
    rw [hLdef]
    apply Real.log_pos
    rw [one_lt_div hη0]
    linarith
  have hsq : (Real.sqrt (2 * (c : ℝ) * L)) ^ 2 = 2 * (c : ℝ) * L :=
    Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(Real.sqrt (2 * (c : ℝ) * L)) ^ 2 / (2 * (c : ℝ))) = η / 2 := by
    rw [hsq]
    have hdiv : -(2 * (c : ℝ) * L) / (2 * (c : ℝ)) = -L := by
      rw [neg_div]
      field_simp
    rw [hdiv, hLdef, Real.exp_neg, Real.exp_log h2η]
    field_simp
  have hsub : {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ |Y ω|} ⊆
      {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ Y ω} ∪
      {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ -Y ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.1 hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc μ.real {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ |Y ω|}
      ≤ μ.real ({ω | Real.sqrt (2 * (c : ℝ) * L) ≤ Y ω} ∪
          {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ -Y ω}) :=
        MeasureTheory.measureReal_mono hsub
    _ ≤ μ.real {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ Y ω} +
        μ.real {ω | Real.sqrt (2 * (c : ℝ) * L) ≤ -Y ω} :=
        measureReal_union_le _ _
    _ ≤ η / 2 + η / 2 := by
        gcongr
        · exact (hY.measure_ge_le (Real.sqrt_nonneg _)).trans_eq hexp
        · exact (hY.neg.measure_ge_le (Real.sqrt_nonneg _)).trans_eq hexp
    _ = η := by ring

/-! ## The mean is sub-Gaussian with proxy `v / T` -/

/-- The normalized sum of `T` independent sub-Gaussian round errors has proxy
`v / T`: independence sums the proxies, and dividing by `T` scales the proxy by
`(1/T)²`. -/
theorem mean_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (v : ℝ≥0) (T : ℕ) (hT : 0 < T)
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ) (hindep : iIndepFun X μ) :
    HasSubgaussianMGF (fun ω ↦ (∑ i ∈ Finset.range T, X i ω) / (T : ℝ))
      (v / (T : ℝ≥0)) μ := by
  have hsum : HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range T, X i ω)
      (∑ i ∈ Finset.range T, v) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun (μ := μ) hindep (c := fun _ ↦ v)
      (s := Finset.range T) (fun i hi => hsub i (Finset.mem_range.1 hi))
  have hTV : (∑ i ∈ Finset.range T, v) = (T : ℝ≥0) * v := by simp
  rw [hTV] at hsum
  have hc := hsum.const_mul (1 / (T : ℝ))
  have hproxy : NNReal.mk ((1 / (T : ℝ)) ^ 2) (sq_nonneg _) * ((T : ℝ≥0) * v)
      = v / (T : ℝ≥0) := by
    ext
    push_cast
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    field_simp
  have hthis : HasSubgaussianMGF
      (fun ω ↦ 1 / (T : ℝ) * ∑ i ∈ Finset.range T, X i ω)
      (NNReal.mk ((1 / (T : ℝ)) ^ 2) (sq_nonneg _) * ((T : ℝ≥0) * v)) μ := hc
  rw [hproxy] at hthis
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hthis

/-! ## Headline: the deadline-indexed mean tail -/

/-- **Deadline-indexed stochastic-rounding contract.**  At deadline `D`, with
`T = ⌊(D−k)/c⌋ > 0` rounds, the normalized accumulation error exceeds
`r = √(2 v log(2/η)/T)` with probability at most `η`.

The deadline is not a free parameter: it fixes the number of summands and hence
the exponent through `T(D)`. -/
theorem sr_deadline_mean_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η : ℝ}
    (hT : T = roundsByDeadline k c D) (hT0 : 0 < T) (hv : 0 < v)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | srRadius v η T ≤
      |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η := by
  subst hT
  have hmean := mean_subgaussian X v (roundsByDeadline k c D) hT0 hsub hindep
  have hc' : 0 < v / (roundsByDeadline k c D : ℝ≥0) := by
    exact div_pos hv (by exact_mod_cast hT0)
  have htail := abs_tail _ hmean hη0 hη1 hc'
  simpa [srRadius, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using htail

/-- The explicit conjunction corollary: tail and latency together.  This is a
convenience packaging, not the headline — a bare conjunction hides that the
tail exponent is deadline-indexed. -/
theorem sr_deadline_contract {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η : ℝ}
    (hk : k ≤ D) (hT : T = roundsByDeadline k c D) (hT0 : 0 < T) (hv : 0 < v)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | srRadius v η T ≤
        |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η ∧
      pipelineLatency k c T ≤ D := by
  refine ⟨sr_deadline_mean_tail X v k c D T hT hT0 hv hη0 hη1 hsub hindep, ?_⟩
  rw [hT]
  exact latency_le k c D hk

/-! ## The deadline curve: monotonicity and inversion -/

/-- The confidence radius is **antitone in the deadline**: a later deadline
buys at least as many rounds and hence a radius no larger. -/
theorem srRadius_antitone {v : ℝ≥0} {η : ℝ} (hv : 0 < v) (hη0 : 0 < η)
    (hη1 : η < 1) {k c : ℕ} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (h1 : 0 < roundsByDeadline k c D₁) :
    srRadius v η (roundsByDeadline k c D₂) ≤ srRadius v η (roundsByDeadline k c D₁) := by
  have hmono : roundsByDeadline k c D₁ ≤ roundsByDeadline k c D₂ := by
    unfold roundsByDeadline
    exact Nat.div_le_div_right (Nat.sub_le_sub_right hD k)
  have hT2 : 0 < roundsByDeadline k c D₂ := lt_of_lt_of_le h1 hmono
  unfold srRadius
  apply Real.sqrt_le_sqrt
  have hL : 0 < Real.log (2 / η) := by
    apply Real.log_pos
    rw [one_lt_div hη0]
    linarith
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have h1' : (0 : ℝ) < (roundsByDeadline k c D₁ : ℝ) := by exact_mod_cast h1
  have h2' : (0 : ℝ) < (roundsByDeadline k c D₂ : ℝ) := by exact_mod_cast hT2
  exact div_le_div_of_nonneg_left (by positivity) h1'
    (by exact_mod_cast hmono)

/-- Exact inversion of the radius: `r(T) ≤ ε` iff `2 v log(2/η) ≤ ε² T`. -/
theorem srRadius_le_of {v : ℝ≥0} {η ε : ℝ} {T : ℕ}
    (hT : 0 < T) (hε : 0 < ε)
    (hreq : 2 * (v : ℝ) * Real.log (2 / η) ≤ ε ^ 2 * (T : ℝ)) :
    srRadius v η T ≤ ε := by
  unfold srRadius
  rw [Real.sqrt_le_left (le_of_lt hε)]
  rw [div_le_iff₀ (by exact_mod_cast hT)]
  exact hreq

/-- The ε-version of the contract: the sufficient budget condition
`2 v log(2/η) ≤ ε² T` implies the target tail `Pr[ε ≤ |mean|] ≤ η`. -/
theorem sr_deadline_epsilon {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η ε : ℝ}
    (hT : T = roundsByDeadline k c D) (hT0 : 0 < T) (hv : 0 < v)
    (hη0 : 0 < η) (hη1 : η < 1) (hε : 0 < ε)
    (hreq : 2 * (v : ℝ) * Real.log (2 / η) ≤ ε ^ 2 * (T : ℝ))
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | ε ≤ |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η := by
  have htail := sr_deadline_mean_tail X v k c D T hT hT0 hv hη0 hη1 hsub hindep
  have hr : srRadius v η T ≤ ε := srRadius_le_of hT0 hε hreq
  have hsub_set : {ω | ε ≤ |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ⊆
      {ω | srRadius v η T ≤ |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} := by
    intro ω hω
    exact le_trans hr hω
  exact (MeasureTheory.measureReal_mono hsub_set).trans htail

/-- FloatLib-compatible entry point: if a fixed-horizon normalized tail bound is
available as a hypothesis (as `Certificate.confidence` supplies it at budget
`T * v`), the deadline-indexed statement follows immediately. -/
theorem sr_deadline_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η : ℝ}
    (h : TailBound μ X v η) (hT : T = roundsByDeadline k c D) (hT0 : 0 < T) :
    μ.real {ω | srRadius v η T ≤
      |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η := by
  subst hT
  exact h _ hT0

end SilicaMine.Approx
