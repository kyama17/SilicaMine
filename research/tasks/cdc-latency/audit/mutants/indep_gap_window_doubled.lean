import SilicaMine.Protocol.CdcLatency

/-!
# Independent mutant `indep_gap_window_doubled` — MUST FAIL

Authored at Stage 4 by the reviewer from `contract.json` alone (not from the
proof).

Misreading under test: `ReaderGap sched P` (``every `P` consecutive global
steps contain a reader tick'') read as ``at least one reader tick per `P` ticks
*of the reader clock*'', i.e. the admissible gap between reader ticks is
`2 * P` global steps when the writer ticks at the same rate.  The headline is
then claimed with the constant `depth * P - 1` evaluated at the *smaller*
window `P`, which is unsound: a plausible-sounding "P cycles of one domain"
reading does not bound global time.

Refuting schedule/state (all values are the frozen `cdcRun`):

```
step : 0 1 2 3 4 5 6 7 ...
clock: W W W R W W W R ...
depth = 1, P = 2   (so the claimed bound is depth*P-1 = 1)
```

`wwrSched` is periodic `WWWR`, so every `4 = 2 * P` consecutive steps contain
a reader tick, while `ReaderGap wwrSched 2` is false.  Item `0` is accepted at
`t = 0` (`sched 0 = writer`, `pushed.length = 0`, `occupancy = 0 < 1`).  Steps
`1` and `2` are writers with a full queue (blocked), step `3` is the first
reader tick, so `pops.length` at state `t + 1 + 1 = 2` is still `0`: the delay
is `3`, not `1`, and `DelayLe 1 wwrSched inp 0 0 1` is false.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

/-- Three writer ticks then one reader tick: `ReaderGap` holds for `4`, not `2`. -/
def wwrSched : Nat → Clock := fun t => if t % 4 = 3 then Clock.reader else Clock.writer

/-- `t = 0` is a writer tick. -/
example : wwrSched 0 = Clock.writer := rfl

/-- Item `0` is accepted at `t = 0`. -/
example : (cdcRun 1 wwrSched (fun _ => ()) 0).pushed.length = 0 := by decide

/-- Deliberately false: the bound `depth * P - 1 = 1` claimed for the window
`2 * P = 4` that the misreading actually assumes. -/
example : DelayLe 1 wwrSched (fun _ => ()) 0 0 1 := by decide

end SilicaMine.Protocol
