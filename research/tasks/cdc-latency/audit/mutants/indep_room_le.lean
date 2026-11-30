import SilicaMine.Protocol.CdcLatency

/-!
# Independent mutant `indep_room_le` — MUST FAIL

Authored at Stage 4 by the reviewer from `contract.json` alone (not from the
proof).

Misreading under test: the headline's acceptance precondition

```
hroom : occupancy (cdcRun depth sched inp t) < depth
```

read as `occupancy ... ≤ depth`.  The frozen `cdcStep` pushes iff
`pushed.length - pops.length < depth`, so `occupancy = depth` at a writer tick
means the write is *blocked*: item `k` never enters the queue, "pending" is
false, and no delay bound applies to it.

Refuting schedule/state (all values are the frozen `cdcRun`):

```
step : 0 1 2 3 4 5 6 7 ...
clock: W R W W R R R R ...
depth = 1, P = 3   (so the claimed bound is depth*P-1 = 2)
```

At `t = 3`: `pushed.length = 2 = k`, `pops.length = 1`, `occupancy = 1 = depth`.
`ReaderGap sched 3` holds (step 1 is a reader tick in every window starting at
0, and every window from 2 on contains step 4).  The write at `t = 3` is blocked
(item `2` is never accepted; inputs are indexed by the acceptance count), and
every later step is a reader tick, so only item `1` is drained:
`pops.length` at state `t + 2 + 1 = 6` is `2 < 3 = k + 1`.  Hence
`DelayLe 1 sched inp 3 2 2` is false, and the `≤ depth` reading is refuted.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

/-- Writer on steps `0, 2, 3`, reader elsewhere (and forever after step `3`). -/
def roomLeSched : Nat → Clock :=
  fun t => if t = 1 ∨ 3 < t then Clock.reader else Clock.writer

/-- The state at `t = 3` is admissible under the `≤ depth` misreading. -/
example : occupancy (cdcRun 1 roomLeSched (fun _ => ()) 3) ≤ 1 := by decide

/-- Item `2` is the next one the writer *wants* to accept (`pushed.length = 2`). -/
example : (cdcRun 1 roomLeSched (fun _ => ()) 3).pushed.length = 2 := by decide

/-- Only item `0` has been emitted when the blocked write happens. -/
example : (cdcRun 1 roomLeSched (fun _ => ()) 3).pops.length = 1 := by decide

/-- Deliberately false: the headline's conclusion asserted for the blocked write
under the misread hypothesis `occupancy ≤ depth`. -/
example : DelayLe 1 roomLeSched (fun _ => ()) 3 2 2 := by decide

end SilicaMine.Protocol
