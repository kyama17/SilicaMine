/-
MUTANT (must be rejected): the claim that polling adds no quantisation, i.e.
that the wait equals the busy window itself.

With a poll period of 8 and a 41-cycle busy window the controller finishes at
cycle 48, not 41.  The mutant is refuted by evaluation.
-/
import SilicaMine.Spec.OnfiTiming

namespace SilicaMine.Spec

theorem mutant_poll_no_quantisation : pollWait 41 8 = 41 := by
  decide

end SilicaMine.Spec
