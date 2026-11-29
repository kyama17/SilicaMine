import SilicaMine.Approx.SoftmaxSensitivity

/-!
# Independent mutant 2: normalised logits supposedly buy a factor two

Written at Stage 4 from `research/tasks/softmax-l1/contract.json` alone.
Marked `indep_` so `audit_runner.py` counts it as reviewer-authored.

A natural misreading is that the bound improves to `‖δ‖∞ / 2` once the logits
are normalised (`∑ x = 0`, `∑ δ = 0`), by analogy with Nair's `1/2` constant for
*matched* norms.  The contract makes no normalisation assumption because it
does not help: the extremal family `xOf r`, `dOf r` is normalised for every `r`
(averaged logits, zero-sum perturbation) and its ℓ1 distance is
`4 σ r - 2 = 2 tanh (r/2)`, while `‖dOf r‖∞ = r`.

At `r = 2`: `2 tanh 1 = 1.523…` against `‖δ‖∞ / 2 = 1`, so the halved constant
is false even under normalisation.

This file MUST fail to typecheck; the failing goal is the numeric inequality
`4 σ 2 - 2 ≤ 1`, which is false (`4 σ 2 - 2 = 2 tanh 1 ≈ 1.523`).
-/

open SilicaMine.Approx

namespace SoftmaxIndepMutantHalf

/-- Buggy instance: the halved constant at the normalised extremal pair. -/
theorem indep_half_extremal :
    (∑ i : Fin 2, |softmax (xOf 2 + dOf 2) i - softmax (xOf 2) i|) ≤
      linfNorm (dOf 2) / 2 := by
  rw [softmax_l1_pair 2 (by norm_num), linfNorm_dOf]
  norm_num

end SoftmaxIndepMutantHalf
