import SilicaMine.Approx.SaturatingAccum

/-!
# Mutant 2 (MUST FAIL): a "stochastic" rounding that always rounds up

A plausible implementation bug (or a broken RNG that always returns `true`):
the rounding stage deterministically rounds up instead of rounding up with
probability `frac x`.

The mutant asserts unbiasedness of that deterministic rounding.  The claim is
false (the error is `1 - frac x`, which is nonzero for every non-integral `x`),
so this file must be rejected by the type checker: the unbiasedness theorem
really depends on the Bernoulli weighting.
-/

namespace SilicaMine.Approx

noncomputable section

/-- Buggy "stochastic" rounding that always rounds up. -/
def biasedRound (x : ℝ) : ℝ := ((Int.floor x : ℤ) : ℝ) + 1

/-- Mutant claim: always rounding up is unbiased.  (FALSE) -/
theorem biased_round_unbiased (x : ℝ) :
    bernoulliExpect (frac x) (fun _ => biasedRound x) = x := by
  unfold bernoulliExpect biasedRound
  -- Both branches agree, so this reduces to `⌊x⌋ + 1 = x`, i.e. `frac x = 1`.
  simp [frac]
  ring

end SilicaMine.Approx
