/-
MUTANT (must be rejected): `HsStepMut` swaps/incorrectly assigns the lowering
guards: `lowerReq` accepts `req = false ∧ ack = true` (phase 3) and `lowerAck`
accepts `req = true ∧ ack = true` (phase 2), enabling out-of-order phase
lowering.  Killed by `hs_step_phase` (phase 2→3 / 3→0 correspondence) and the
headline phase/determinism clauses.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation: swapped lowering guard preconditions. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: phase 3 (`req = false`, `ack = true`) permits only `lowerAck`;
the mutant's swapped `lowerReq` guard enables `lowerReq` there. -/
theorem mutant_lowerReq_lowerAck_guard_swap :
    ¬ ∃ s' : HsState,
      HsStepMut { req := false, ack := true, data := false, rxData := false }
        HsEvent.lowerReq s' := by
  rintro ⟨s', h⟩
  cases h

end SilicaMine.Protocol.AsyncHandshake.Mutants
