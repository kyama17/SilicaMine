/-
MUTANT (must be rejected): `HsStepMut` adds a second `capture` constructor
`captureFlip` with the same source/event/guards but `rxData := !s.data`, so a
fixed source and event have two distinct targets.  Violates transition
determinism and capture safety.  Killed by `hs_step_deterministic` and
`hs_trace_ack_captured`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation with a nondeterministic second `capture` target. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | captureFlip {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := !s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: the determinism proof (`cases h1 <;> cases h2 <;> rfl`) that
closes the frozen contract fails on the cross `capture`/`captureFlip` case,
whose targets differ in `rxData`. -/
theorem mutant_determinism_two_targets {s s1 s2 : HsState} {e : HsEvent}
    (h1 : HsStepMut s e s1) (h2 : HsStepMut s e s2) : s1 = s2 := by
  cases h1 <;> cases h2 <;> rfl

end SilicaMine.Protocol.AsyncHandshake.Mutants
