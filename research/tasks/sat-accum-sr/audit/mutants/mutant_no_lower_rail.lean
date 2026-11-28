import SilicaMine.Approx.SaturatingAccum

/-!
# Mutant 1 (MUST FAIL): saturation with only the upper rail

A classic hardware bug: the accumulator saturates positive overflow but lets
negative overflow wrap or grow without bound, i.e. the clamp is `min M x`
instead of `max (-M) (min M x)`.

The mutant asserts the lower half of `satClamp_bounded`.  The claim is false
(for `M = 1`, `x = -5` it reads `-1 ≤ -5`), so this file must be rejected by
the type checker: the specification genuinely requires the symmetric clamp.
-/

namespace SilicaMine.Approx

/-- Buggy clamp that forgets the negative saturation rail. -/
def buggyClamp (M x : ℝ) : ℝ := min M x

/-- Mutant claim: the one-sided clamp stays above `-M`.  (FALSE) -/
theorem buggyClamp_bounded (M x : ℝ) (_hM : 0 ≤ M) :
    -M ≤ buggyClamp M x ∧ buggyClamp M x ≤ M := by
  constructor
  · unfold buggyClamp
    -- At `x = -2 * M` the goal reads `-M ≤ -2 * M`, which is false.
    linarith [min_le_right M x]
  · unfold buggyClamp
    exact min_le_left M x

end SilicaMine.Approx
