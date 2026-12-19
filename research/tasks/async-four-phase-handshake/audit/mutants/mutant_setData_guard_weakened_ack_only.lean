/-
MUTANT (must be rejected): `HsStepMut.setData` checks only `req = false`,
omitting the `ack = false` conjunct.  This enables `setData` in phase 3
(`ack = true`, `req = false`) after `lowerReq`, violating the phase/event
correspondence (phase 3 permits only `lowerAck`) and allowing a payload change
while `ack = true`.  Killed by `hs_step_phase`, `hs_trace_ack_captured` and
`hs_inv_iff_reachable`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation: `setData` requires only `req = false`. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: the contract phase 3 (`req = false`, `ack = true`) enables only
`lowerAck`; the mutant enables `setData` there. -/
theorem mutant_setData_guard_weakened_ack_only :
    ¬ ∃ s' : HsState,
      HsStepMut { req := false, ack := true, data := false, rxData := false }
        (HsEvent.setData true) s' := by
  rintro ⟨s', h⟩
  cases h

end SilicaMine.Protocol.AsyncHandshake.Mutants
