/-
MUTANT (must be rejected): `HsStepMut.capture` sets `rxData := !s.data`
instead of `rxData := s.data`.  This breaks the non-vacuous `ack = true`
endpoint witness `(true,true,true,true)` (the endpoint would have
`rxData = false`) and the capture safety invariant.  Killed by
`hs_ack_endpoint_witness`, `hs_trace_ack_captured` and
`hs_inv_iff_reachable`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation: `capture` inverts the captured payload. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := !s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: the contract's `capture` sets `rxData := s.data`; the mutant
target satisfies `rxData = !s.data`, so the expected equality is unprovable. -/
theorem mutant_capture_assignment_inverted {s s' : HsState}
    (h : HsStepMut s HsEvent.capture s') : s'.rxData = s.data := by
  cases h with
  | capture hreq hack =>
      simp

end SilicaMine.Protocol.AsyncHandshake.Mutants
