import SilicaMine.Protocol.CdcFifo

set_option autoImplicit false

/-!
# Vacuity witnesses for `cdc-fifo`

Concrete, non-trivial instances: Gray codes differ in one bit, a corrupted
sample decodes to a real pointer, an interleaved two-clock run moves data, and
a depth-zero FIFO truly stores nothing.  The last two examples are the
non-vacuity controls: a run with data, and a run where the guard matters.
-/

namespace SilicaMine.Protocol

/-- Gray codes are concrete and non-trivial. -/
example : gray 5 = 7 ∧ gray 6 = 5 ∧ gray 7 = 4 := by decide

/-- Consecutive codes differ in exactly one bit (`5 -> 6` flips bit 1). -/
example : gray 6 ^^^ gray 5 = 2 ^ 1 := by decide

/-- A sample equal to the new code decodes to the new pointer, not the old. -/
example : grayDecode 4 (gray 6) = 6 := by
  have h := grayDecode_sample (W := 4) (n := 5) (k := 1) (s := gray 6)
    (by norm_num) (by decide) (sample_bit_agree (by decide))
  rcases h with h | h
  · rw [grayDecode_gray (W := 4) (n := 6) (by norm_num)] at h
    exact absurd h (by decide)
  · exact h

/-- The conservative bound is attained, so it is not vacuous. -/
example : grayDecode 4 (gray 6) ≤ 6 :=
  sampled_pointer_conservative (W := 4) (n := 5) (r := 6) (k := 1) (s := gray 6)
    (by norm_num) (by decide) (sample_bit_agree (by decide)) (by norm_num)

/-- Writer, writer, reader, writer: an arbitrary interleaving. -/
def wrw : Nat → Clock := fun t => if t = 2 then Clock.reader else Clock.writer

/-- The interleaved run actually moves one value: `[0]` is emitted. -/
example : (cdcRun 2 wrw (fun k => 10 * k) 4).pops = [0] := by decide

/-- The same run has three accepted writes and one occupied slot. -/
example : (cdcRun 2 wrw (fun k => 10 * k) 4).pushed = [0, 10, 20] ∧
    (cdcRun 2 wrw (fun k => 10 * k) 4).pushed.length -
      (cdcRun 2 wrw (fun k => 10 * k) 4).pops.length = 2 := by decide

/-- The contract theorem has a concrete instance: the first pop is `inp 0`. -/
example : (cdcRun 2 wrw (fun k => 10 * k) 4).pops[0] = 0 :=
  kth_pop 2 wrw (fun k => 10 * k) 4 0 (by decide)

/-- No pop is emitted from an empty depth-zero queue. -/
example : (cdcRun 0 wrw (fun k => 10 * k) 4).pops = [] := by decide

/-- A full writer stalls: two writes at depth one keep one value. -/
example : (cdcRun 1 (fun _ => Clock.writer) (fun k => 10 * k) 4).pushed = [0] :=
  by decide

/-- The two local times of an alternating schedule partition global time. -/
example : wTime (fun t => if t % 2 = 0 then Clock.writer else Clock.reader) 7 +
    rTime (fun t => if t % 2 = 0 then Clock.writer else Clock.reader) 7 = 7 :=
  time_split _ 7

end SilicaMine.Protocol
