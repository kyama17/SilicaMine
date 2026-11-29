import SilicaMine.Protocol.CdcLatency

set_option autoImplicit false

/-!
# Vacuity witnesses for `cdc-latency`

Concrete, non-trivial instances of the frozen statements.  Every instance
satisfies the hypotheses (the `ReaderGap`, `1 ≤ depth`, `2 ≤ P`, acceptance and
pending preconditions) and exercises a non-trivial conclusion:

| instance | schedule | depth, P | claim |
| --- | --- | --- | --- |
| sharp (1,2) | `blockSched 1` | 1, 2 | delay exactly 1 |
| sharp (2,3) | `blockSched 2` | 2, 3 | delay exactly 5 |
| occupancy = depth | `blockSched 2` | 2, — | `occupancy 5 = 2` |
| non-tight at P = 2 | `blockSched 1` | 2, 2 | headline bound 3 holds, actual delay 1 |
| gap-free prefix | `W` on `0..3`, `R` after | 3, gap 5 | delay 4 > 3, `cdc_delay_unbounded` |
| depth sizing | `blockSched 2` | 2, — | `pushed 9 = 4 ≤ 2 + rTime 9 = 5` |

The headline `cdc_delay_bound` is instantiated directly at both sharp points and
at the `P = 2` non-tight point, so the hypotheses are inhabited with equality in
`hroom` (not only vacuously).
-/

namespace SilicaMine.Protocol

/-- Sharp `(1, 2)`: item 0 accepted at step 0 is emitted at step 1, so the delay
is exactly 1 (and not 0). -/
example : DelayLe 1 (blockSched 1) (fun _ => ()) 0 0 1 ∧
    ¬ DelayLe 1 (blockSched 1) (fun _ => ()) 0 0 0 := by
  constructor <;> decide

/-- The headline at `depth = 1, P = 2`: the frozen constant is `1 * 2 - 1 = 1`. -/
example : DelayLe 1 (blockSched 1) (fun _ => ()) 0 0 (1 * 2 - 1) :=
  cdc_delay_bound 1 2 (blockSched 1) (fun _ => ()) (by norm_num) (by norm_num)
    (blockSched_gap 1) 0 0 (by decide) rfl (by decide)

/-- Sharp `(2, 3)`: item 2 accepted at step 3 is emitted at step 8, so the delay
is exactly `5 = 2 * 3 - 1` (and not 4). -/
example : DelayLe 2 (blockSched 2) (fun _ => ()) 3 2 5 ∧
    ¬ DelayLe 2 (blockSched 2) (fun _ => ()) 3 2 4 := by
  constructor <;> decide

/-- The accepting step of the `(2, 3)` witness: the item really enters the
queue (`pushed.length = 2`) and there is room (`occupancy = 1 < 2`). -/
example : (cdcRun 2 (blockSched 2) (fun _ => ()) 3).pushed.length = 2 ∧
    occupancy (cdcRun 2 (blockSched 2) (fun _ => ()) 3) < 2 := by
  constructor <;> decide

/-- The depth is actually reached (equality, not `<`): two pending items after
step 4 of the `(2, 3)` schedule. -/
example : occupancy (cdcRun 2 (blockSched 2) (fun _ => ()) 5) = 2 := by decide

/-- The headline at `(2, 3)`: the frozen constant is `2 * 3 - 1 = 5`. -/
example : DelayLe 2 (blockSched 2) (fun _ => ()) 3 2 (2 * 3 - 1) :=
  cdc_delay_bound 2 3 (blockSched 2) (fun _ => ()) (by norm_num) (by norm_num)
    (blockSched_gap 2) 3 2 (by decide) (by decide) (by decide)

/-- Non-tight corner: at `P = 2` the headline bound `3` holds for `depth = 2`,
but the sharp value is `1` (`cdc_delay_P2`), so the constant is not sharp. -/
example : DelayLe 2 (blockSched 1) (fun _ => ()) 0 0 3 ∧
    DelayLe 2 (blockSched 1) (fun _ => ()) 0 0 1 ∧
    ¬ DelayLe 2 (blockSched 1) (fun _ => ()) 0 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact cdc_delay_bound 2 2 (blockSched 1) (fun _ => ()) (by norm_num)
      (by norm_num) (blockSched_gap 1) 0 0 (by decide) rfl (by decide)
  · exact cdc_delay_P2 2 (blockSched 1) (fun _ => ()) (by norm_num)
      (blockSched_gap 1) 0 0 (by decide) rfl (by decide)
  · decide

/-- Gap-free prefix schedule: `W` on steps `0..3`, `R` afterwards. -/
def prefixSched : Nat → Clock := fun t => if t ≤ 3 then Clock.writer else Clock.reader

/-- Item 0 accepted at step 0 is not emitted by state 4 (one step per global
step is not enough), but is emitted by state 5: delay exactly 4 > 3. -/
example : ¬ DelayLe 1 prefixSched (fun _ => ()) 0 0 3 ∧
    DelayLe 1 prefixSched (fun _ => ()) 0 0 4 := by
  constructor <;> decide

/-- `cdc_delay_unbounded` at `depth = 3, B = 3` produces a genuine schedule with
`ReaderGap sched 5` that still violates the depth-only bound `DelayLe … 3`. -/
example : ∃ (sched : Nat → Clock) (inp : Nat → Unit),
    ReaderGap sched 5 ∧ ¬ DelayLe 3 sched inp 0 0 3 := by
  obtain ⟨sched, inp, hgap, -, -, hnot⟩ := cdc_delay_unbounded 3 (by norm_num) 3
  exact ⟨sched, inp, hgap, hnot⟩

/-- Service companion: at `t = 1` the queue holds one item and the next reader
tick pops it within the window `P = 2`. -/
example : (cdcRun 1 (blockSched 1) (fun _ => ()) 1).pops.length + 1 ≤
    (cdcRun 1 (blockSched 1) (fun _ => ()) (1 + 2)).pops.length :=
  service_within_window 1 2 (blockSched 1) (fun _ => ()) (by norm_num)
    (blockSched_gap 1) 1 (by decide)

/-- Sharp first window: a writer tick at `t = 3` gives a pop by state `3 + 3`. -/
example : (cdcRun 2 (blockSched 2) (fun _ => ()) 3).pops.length + 1 ≤
    (cdcRun 2 (blockSched 2) (fun _ => ()) (3 + 3)).pops.length :=
  first_pop_within 2 3 (blockSched 2) (fun _ => ()) (by norm_num) (by norm_num)
    (blockSched_gap 2) 3 2 (by decide) (by decide)

/-- `j = 2` pops within `2 * 3 = 6` steps from the accepting step. -/
example : (cdcRun 2 (blockSched 2) (fun _ => ()) 3).pops.length + 2 ≤
    (cdcRun 2 (blockSched 2) (fun _ => ()) (3 + 2 * 3)).pops.length :=
  pops_advance_while_pending 2 3 (blockSched 2) (fun _ => ()) (by norm_num)
    (by norm_num) (blockSched_gap 2) 3 2 (by decide) (by decide) (by decide) 2
    (by decide)

/-- Depth sizing: `4` accepted writes by state 9, and `4 ≤ 2 + 3` reader ticks. -/
example : (cdcRun 2 (blockSched 2) (fun _ => ()) 9).pushed.length = 4 ∧
    4 ≤ 2 + rTime (blockSched 2) 9 := by
  constructor
  · decide
  · exact cdc_depth_sizing 2 (blockSched 2) (fun _ => ()) 4 9 (by decide)

/-- The `Nat.find` interface for the sharp `(1, 2)` witness. -/
example : delay 1 (blockSched 1) (fun _ => ()) 0 0
    ⟨1, by decide⟩ ≤ 1 :=
  delay_eq_natFind 1 (blockSched 1) (fun _ => ()) 0 0 1 (by decide)

/-- Zero sampling lag: one reader tick drains the accepted item, so the model has
no two-flop synchroniser stage (`no_sync_stage`). -/
example : (cdcRun 1 (blockSched 1) (fun _ => ()) 2).pops.length = 1 :=
  no_sync_stage.1

end SilicaMine.Protocol
