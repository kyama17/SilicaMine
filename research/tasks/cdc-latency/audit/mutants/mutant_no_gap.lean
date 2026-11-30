import SilicaMine.Protocol.CdcLatency

/-!
# Mutant `no_gap` — MUST FAIL

The headline with the `ReaderGap` hypothesis deleted.  A delay bound is *not* a
consequence of the safety invariant alone: on the prefix schedule below the item
accepted at step 0 is emitted at step 6, so its delay is 6, not 1.

`lake env lean` must exit non-zero on this file; if it ever compiles, the
headline would be a restatement of `no_overflow` and the task's kill criterion
(iii) would be triggered.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

/-- Writer on steps `0..5`, reader afterwards. -/
def noGapSched : Nat → Clock := fun t => if t ≤ 5 then Clock.writer else Clock.reader

/-- Deliberately false: delay 1 claimed for the item accepted at step 0. -/
example : DelayLe 1 noGapSched (fun _ => ()) 0 0 1 := by decide

end SilicaMine.Protocol
