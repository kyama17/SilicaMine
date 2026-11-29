import SilicaMine.Approx.SoftmaxSensitivity

/-!
# Mutant 2: route A's covariance bound with the factor `2` dropped

For `p = (1/2, 1/2)` and `δ = (1, -1)` the covariance
`∑ i, p i * δ i * (δ i - ∑ j, p j * δ j)` equals `1`, so the buggy bound
`≤ ‖δ‖∞ / 2 = 1/2` is false.

This file MUST fail to typecheck (a pure `norm_num` refutation), which is what
kills the mutant.
-/

open SilicaMine.Approx

namespace SoftmaxMutantCovariance

/-- Buggy claim: the mean-absolute-deviation/covariance bound loses its factor 2. -/
theorem mutant_covariance_without_two :
    |∑ i : Fin 2, (1 / 2 : ℝ) * (![1, -1] : Fin 2 → ℝ) i *
        ((![1, -1] : Fin 2 → ℝ) i -
          ∑ j : Fin 2, (1 / 2 : ℝ) * (![1, -1] : Fin 2 → ℝ) j)| ≤
      linfNorm (![1, -1] : Fin 2 → ℝ) / 2 := by
  norm_num [Fin.sum_univ_two, linfNorm_dOf]

end SoftmaxMutantCovariance
