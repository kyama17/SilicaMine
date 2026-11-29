import SilicaMine.Spec.RtlSkid

set_option autoImplicit false

/-!
# Vacuity witnesses for `rtl-skid-link`

Concrete RTL/abstract instances: the reset abstraction, a two-beat backpressured
stream, the one-cycle latency instance, and the transferred stability, data
integrity and occupancy theorems.  The stream is
`7` (accepted), `9` (accepted into skid), then drain.
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Concrete input stream: beat 7, beat 9 under backpressure, then drain. -/
def demoStream : Nat → SkidInput Nat
  | 0 => { inValid := true, inData := 7, outReady := false }
  | 1 => { inValid := true, inData := 9, outReady := false }
  | 2 => { inValid := false, inData := 0, outReady := true }
  | _ => { inValid := false, inData := 0, outReady := true }

/-- Reset abstracts to the abstract reset. -/
example : rtlSkidAbs (rtlSkidInit (α := Nat)) = SkidState.init :=
  rtlSkidAbs_init

/-- At reset the output is invalid and the input is ready. -/
example : rtlSkidOut (rtlSkidRun demoStream 0) =
    { outValid := false, outData := none, inReady := true } := by
  decide

/-- One-cycle latency: the beat accepted at cycle 0 is presented at cycle 1. -/
example : rtlSkidOut (rtlSkidRun demoStream 1) =
    { outValid := true, outData := some 7, inReady := true } := by
  have hempty : rtlSkidAbs (rtlSkidRun demoStream 0) = SkidState.init := by
    simpa [rtlSkidRun] using rtlSkidAbs_init (α := Nat)
  exact rtlSkid_latency_one demoStream 0 hempty rfl

/-- After a backpressured beat, `main = 7` and `skid = 9`. -/
example : rtlSkidOut (rtlSkidRun demoStream 2) =
    { outValid := true, outData := some 7, inReady := false } := by
  decide

/-- Backpressure stability at cycle 1 (out is valid, downstream is not ready). -/
example : (rtlSkidOut (rtlSkidRun demoStream 2)).outValid = true ∧
    (rtlSkidOut (rtlSkidRun demoStream 2)).outData =
      (rtlSkidOut (rtlSkidRun demoStream 1)).outData := by
  exact rtlSkid_output_stable demoStream 1 (by decide) (by decide)

/-- Data integrity on the concrete stream. -/
example : rtlEmittedTrace demoStream 3 ++
      (rtlSkidAbs (rtlSkidRun demoStream 3)).queue = rtlAcceptedTrace demoStream 3 :=
  rtlSkid_data_integrity demoStream 3

/-- The concrete buffered contents after cycle 2 are `[7, 9]`. -/
example : (rtlSkidAbs (rtlSkidRun demoStream 2)).queue = [7, 9] := by
  decide

/-- Occupancy never exceeds two beats. -/
example : (rtlSkidAbs (rtlSkidRun demoStream 4)).queue.length ≤ 2 :=
  rtlSkid_bounded_occupancy demoStream 4

/-- The RTL trace is the abstract trace, at a concrete cycle. -/
example : rtlSkidAbs (rtlSkidRun demoStream 3) = (skidCircuit Nat).run demoStream 3 :=
  rtlSkid_trace demoStream 3

end SilicaMine.Spec
