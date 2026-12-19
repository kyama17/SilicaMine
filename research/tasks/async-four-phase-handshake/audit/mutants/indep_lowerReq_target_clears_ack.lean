/-
INDEPENDENT REVIEWER MUTANT (must be rejected), authored from
`contract.json` semantics only.

Mutation: `HsStepMut.lowerReq` clears both `req` and `ack` (`ack := false`),
whereas the frozen contract defines `lowerReq` as setting only `req := false`.
From the phase-2 source `(req = true, ack = true)` the mutated target would be
phase 0 `(false, false)` instead of phase 3 `(false, true)`, breaking contract
clause (3) (`hs_step_phase`): `lowerReq` must realize `2 → 3` in
`HsPhaseStep`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant step relation: `lowerReq` also drops `ack`. -/
inductive HsStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerReq { s with req := false, ack := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStepMut s HsEvent.lowerAck { s with ack := false }

/-- The kill: the contract's `HsPhaseStep` requires a `lowerReq` step to go
from phase 2 to phase 3; the mutated target lands in phase 0, so replaying the
contract's phase theorem's `simp` case split leaves an unclosable goal. -/
theorem indep_lowerReq_target_clears_ack
    {s s' : HsState} (h : HsStepMut s HsEvent.lowerReq s') :
    HsPhaseStep HsEvent.lowerReq (HsPhase s) (HsPhase s') := by
  cases h with
  | lowerReq hreq hack =>
      simp [HsPhaseStep, HsPhase, hreq, hack]

end SilicaMine.Protocol.AsyncHandshake.Mutants
