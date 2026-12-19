/-
MUTANT (must be rejected): `HsStepMut` removes the `setData` quiescent guard
(`req = false ∧ ack = false`), allowing bundled data to change while the
transaction is in flight.  The contract's capture-safety/phase guard property
forbids any `setData` transition from an active state; under the mutant such a
transition exists.  Killed by `hs_weakened_setData_guard_breaks_capture_safety`,
`hs_trace_ack_captured`, `hs_step_phase` and `hs_inv_iff_reachable`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation: `setData` is unguarded. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: under the contract, no `setData` step is enabled from a pending
`req = true` state (`hs_step_phase`/`hs_rejects_data_change_during_req`); the
unguarded mutant enables it, so the negation is unprovable. -/
theorem mutant_setData_guard_removed :
    ¬ ∃ s' : HsState,
      HsStepMut { req := true, ack := false, data := false, rxData := false }
        (HsEvent.setData true) s' := by
  rintro ⟨s', h⟩
  cases h

end SilicaMine.Protocol.AsyncHandshake.Mutants
