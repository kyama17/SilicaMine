/-
MUTANT (must be rejected): the claim that a timeout never fires, i.e. that a
timed-out poll still finishes at the polling instant.

When the busy window (100) exceeds the timeout (40) the controller aborts at
cycle 40, while the polling instant is 104.  The claimed equality is false.
-/
import SilicaMine.Spec.OnfiTiming

namespace SilicaMine.Spec

theorem mutant_timeout_never_fires : timeoutWait 100 8 40 = pollWait 100 8 := by
  decide

end SilicaMine.Spec
