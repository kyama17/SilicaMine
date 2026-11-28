import SilicaMine.Approx.SaturatingAccum

/-!
# Mutant 3 (MUST FAIL): a datapath that ignores the `ready` line

A classic valid/ready protocol bug: the accumulator advances whenever `valid`
is high, ignoring downstream backpressure (`ready`).  On a stalled cycle
(`valid && ready = false` with `valid = true`) the state then changes, which
breaks the stall invariance required by the specification.

The mutant asserts stall invariance for that buggy datapath.  The claim is
false, so this file must be rejected by the type checker.
-/

namespace SilicaMine.Approx

/-- Buggy saturating step that triggers on `valid` alone, ignoring `ready`. -/
def buggyStep (M : ℝ) (s : SatAccState) (b : SatBeat) : SatAccState :=
  if b.valid then ⟨satClamp M (s.acc + b.x + b.r)⟩ else s

/-- Mutant claim: a stalled beat leaves the buggy datapath unchanged.  (FALSE) -/
theorem buggy_stall_invariance (M : ℝ) (s : SatAccState) (b : SatBeat)
    (hstall : satBeatFire b = false) :
    buggyStep M s b = s := by
  unfold satBeatFire SilicaMine.Protocol.fire at hstall
  unfold buggyStep
  -- `valid && ready = false` does not imply `valid = false`; this case split
  -- exposes the counter-example `valid = true`, `ready = false`.
  cases b with
  | mk valid ready x r =>
      cases valid <;> cases ready <;> simp_all

end SilicaMine.Approx
