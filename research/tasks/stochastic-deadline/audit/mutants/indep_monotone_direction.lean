import SilicaMine.Approx.StochasticDeadline

/-!
# Independent Stage-4 mutant: the radius monotone in the *wrong* direction

Written by the Stage-4 reviewer from `research/tasks/stochastic-deadline/contract.json`
only (frozen definition `srRadius`, companion `srRadius_antitone`), not from the
proof.

**Misreading targeted.** The contract states that the radius is *antitone* in
the deadline: `D₁ ≤ D₂ → r(D₂) ≤ r(D₁)`, because a later deadline buys at least
as many rounds and `r = √(2 v log(2/η) / T)` decreases in `T`.  A plausible
reader instead reasons "a longer pipeline accumulates more rounding error" and
claims the radius is monotone *increasing* in the deadline.  This is the single
most plausible wrong reading of the tradeoff the artifact is about.

**Refuting numbers** (`v = 1/4`, `η = 1/10`, `k = 3`, `c = 2`):

| deadline | `T = ⌊(D−k)/c⌋` | radius `√(2·(1/4)·log 20 / T)` |
| --- | --- | --- |
| `D₁ = 203` | `100` | `√(log 20 / 200) ≈ 0.1224` |
| `D₂ = 403` | `200` | `√(log 20 / 400) ≈ 0.0866` |

So `r(200) < r(100)`: the increasing reading is false exactly where the
contract's antitone statement holds.  The checked `example` below records this
instance; the theorem after it states the false general claim, so
`lake env lean` must reject this file.
-/

set_option autoImplicit false

open scoped NNReal

namespace SilicaMine.Approx

/-- Checked refuting instance for the mutant below: `r(200) < r(100)`. -/
example : ¬ (srRadius (1 / 4) (1 / 10) 100 ≤ srRadius (1 / 4) (1 / 10) 200) := by
  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num)
  rw [not_le]
  unfold srRadius
  rw [show (2 : ℝ) / (1 / 10) = 20 by norm_num]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have e1 : 2 * (1 / 4 : ℝ) * Real.log 20 / 200 = Real.log 20 / 400 := by ring
  have e2 : 2 * (1 / 4 : ℝ) * Real.log 20 / 100 = Real.log 20 / 200 := by ring
  rw [e1, e2]
  linarith

/-- Mutant: the radius is monotone *increasing* in the deadline. -/
theorem indep_monotone_direction {v : ℝ≥0} {η : ℝ} (hv : 0 < v) (hη0 : 0 < η)
    (hη1 : η < 1) {k c D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (h1 : 0 < roundsByDeadline k c D₁) :
    srRadius v η (roundsByDeadline k c D₁) ≤ srRadius v η (roundsByDeadline k c D₂) := by
  have hanti := srRadius_antitone hv hη0 hη1 hD h1
  linarith

end SilicaMine.Approx
