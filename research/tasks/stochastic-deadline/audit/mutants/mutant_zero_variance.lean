import SilicaMine.Approx.StochasticDeadline

/-!
Mutant: drop the positive-variance premise `0 < v` and keep the headline.  At
`v = 0` the radius collapses to `0`, the tail event becomes the whole space, and
the bound would assert `1 ≤ η`, which is false for `0 < η < 1`.  The concrete
computation below shows the event has measure one; the attempted proof of the
general statement cannot supply `0 < v` and must be rejected.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SilicaMine.Approx

/-- The `v = 0`, deterministic-zero instance: the event is the whole space. -/
example :
    (Measure.dirac ()).real
      {_ω : Unit | srRadius 0 (1 / 10) 100 ≤ |(0 : ℝ)|} = 1 := by
  simp [srRadius]

/-- Wrong headline without the positive-proxy hypothesis. -/
theorem mutant_zero_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η : ℝ}
    (hT : T = roundsByDeadline k c D) (hT0 : 0 < T)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | srRadius v η T ≤
      |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η := by
  exact sr_deadline_mean_tail X v k c D T hT hT0 (by positivity) hη0 hη1 hsub hindep

end SilicaMine.Approx
