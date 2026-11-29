import SilicaMine.Approx.SoftmaxSensitivity

/-!
# Independent mutant 1: the sharp bound read as strict

Written at Stage 4 from `research/tasks/softmax-l1/contract.json` alone (the
`nl_spec` and `formal.statement`), without reading the Miner's proof, so that a
shared misreading of the contract cannot pass unnoticed.  Marked `indep_` so
`audit_runner.py` counts it as reviewer-authored.

The contract is `∑ i, |q i - p i| ≤ ‖δ‖∞`, and it is *attained*: at `δ = 0`
both sides are `0`.  Reading `≤` as `<` therefore gives a false statement, and
the refuting instance is the concrete goal below.

This file MUST fail to typecheck; the failure is the numeric goal `0 < 0`.
-/

open SilicaMine.Approx

namespace SoftmaxIndepMutantStrict

/-- Buggy instance: the contract at `x = 0`, `δ = 0`, with `<` for `≤`. -/
theorem indep_strict_zero :
    (∑ i : Fin 2,
        |softmax ((0 : Fin 2 → ℝ) + 0) i - softmax (0 : Fin 2 → ℝ) i|) <
      linfNorm (0 : Fin 2 → ℝ) := by
  have hlinf : linfNorm (0 : Fin 2 → ℝ) = 0 := by
    refine le_antisymm ?_ (linfNorm_nonneg _)
    apply linfNorm_le
    intro i
    simp
  have hsum :
      (∑ i : Fin 2,
        |softmax ((0 : Fin 2 → ℝ) + 0) i - softmax (0 : Fin 2 → ℝ) i|) = 0 := by
    simp [Fin.sum_univ_two]
  rw [hsum, hlinf]
  norm_num

end SoftmaxIndepMutantStrict
