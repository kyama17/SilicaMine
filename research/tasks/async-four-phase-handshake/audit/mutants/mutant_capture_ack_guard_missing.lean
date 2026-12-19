/-
MUTANT (must be rejected): `HsStepMut.capture` omits the `ack = false` guard,
enabling `capture` in phase 2 (`req = true ∧ ack = true`) where the contract's
phase/event correspondence permits only `lowerReq`.  Killed by
`hs_step_phase` and the headline phase clause.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation: `capture` requires only `req = true`. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: phase 2 (`req = true`, `ack = true`) permits only `lowerReq` in
the contract; the missing-guard mutant enables `capture` there. -/
theorem mutant_capture_ack_guard_missing :
    ¬ ∃ s' : HsState,
      HsStepMut { req := true, ack := true, data := false, rxData := false }
        HsEvent.capture s' := by
  rintro ⟨s', h⟩
  cases h

end SilicaMine.Protocol.AsyncHandshake.Mutants
