import SilicaMine.Approx.SoftmaxSensitivity

/-!
# Mutant 3: the total-variation identity without the normalisation hypothesis

`∑ i, |q i - p i| = 2 ∑_{q < p} (p i - q i)` needs `∑ p = ∑ q` (both `1`).
Without it the identity is false: for `p = (1, 0)`, `q = (0, 2)` the left side
is `3` while the right side is `2`.

This file MUST fail to typecheck (a pure `norm_num` refutation), which is what
kills the mutant.
-/

open SilicaMine.Approx

namespace SoftmaxMutantTV

/-- Buggy claim: the TV identity without `∑ p = ∑ q`. -/
theorem mutant_tv_identity_unnormalized :
    (∑ i : Fin 2, |(![0, 2] : Fin 2 → ℝ) i - (![1, 0] : Fin 2 → ℝ) i|) =
      2 * ∑ i ∈ Finset.univ.filter
        (fun i : Fin 2 => (![0, 2] : Fin 2 → ℝ) i < (![1, 0] : Fin 2 → ℝ) i),
        ((![1, 0] : Fin 2 → ℝ) i - (![0, 2] : Fin 2 → ℝ) i) := by
  norm_num [Fin.sum_univ_two]

end SoftmaxMutantTV
