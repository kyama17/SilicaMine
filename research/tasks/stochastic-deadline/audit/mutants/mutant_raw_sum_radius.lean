import SilicaMine.Approx.StochasticDeadline

/-!
Mutant: state the headline for the **raw sum** `|∑ X_i|` while keeping the
mean-scale radius `srRadius v η T`.  This is false: the sum has proxy `T v`, so
its fluctuations are `√T` times larger.  For the fair-coin model of the audit
at `T = 100`, the all-true stream has `|∑| = 50` while the mean radius is
`≈ 0.122`.  The proof cannot transfer the normalized bound to the raw sum, so
Lean must reject the file.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SilicaMine.Approx

/-- Wrong raw-sum claim, using the mean-scale radius. -/
theorem mutant_raw_sum_radius {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η : ℝ}
    (hT : T = roundsByDeadline k c D) (hT0 : 0 < T) (hv : 0 < v)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | srRadius v η T ≤ |∑ i ∈ Finset.range T, X i ω|} ≤ η := by
  have h := sr_deadline_mean_tail X v k c D T hT hT0 hv hη0 hη1 hsub hindep
  simpa using h

end SilicaMine.Approx
