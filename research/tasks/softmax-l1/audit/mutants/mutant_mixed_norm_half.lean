import SilicaMine.Approx.SoftmaxSensitivity

/-!
# Mutant 1: transplanting the `1/2` matched-norm constant to the mixed norm

Nair's theorem is `‖softmax‖` is `1/2`-Lipschitz for *matched* `ℓp → ℓp` norms.
The mutant transfers this to `ℓ∞ → ℓ1`, which is false: at `n = 2`,
`x = (-1/2, 1/2)`, `δ = (1, -1)` the true ratio is
`2 tanh(1/2) = 0.9242… > 1/2`.

This file MUST fail to typecheck (the constant is impossible), which is what
kills the mutant.
-/

open SilicaMine.Approx

namespace SoftmaxMutantHalf

/-- Buggy claim: the mixed-norm constant is `1/2`. -/
theorem mutant_mixed_norm_half (x δ : Fin 2 → ℝ) :
    (∑ i, |softmax (x + δ) i - softmax x i|) ≤ linfNorm δ / 2 := by
  have h := softmax_l1_lipschitz x δ
  linarith

end SoftmaxMutantHalf
