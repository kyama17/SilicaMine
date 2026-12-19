/-
INDEPENDENT REVIEWER MUTANT (must be rejected), authored from
`contract.json` semantics only.

Mutation: `HsWeakStep.setData` retains the quiescent guard
`req = false ∧ ack = false`, violating the frozen contract definition that
`HsWeakStep`/`HsWeakTrace` are identical to `HsStep`/`HsTrace` except that the
`setData` constructor carries no guard.  Contract clause (7)
(`hs_weakened_setData_guard_breaks_capture_safety`) freezes the counterexample
`[raiseReq, capture, setData true]` from `hsInit`; under the re-guarded
mutant that third step is disabled (source has `req = true ∧ ack = true`), so
the contract's constructive witness cannot be replayed.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant weakened relation: `setData` is still guarded by `req = false ∧ ack = false`. -/
inductive HsWeakStepMut : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsWeakStepMut s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsWeakStepMut s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsWeakStepMut s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsWeakStepMut s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsWeakStepMut s HsEvent.lowerAck { s with ack := false }

/-- Mutant weakened traces. -/
inductive HsWeakTraceMut : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsWeakTraceMut s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsWeakStepMut s e s' → HsWeakTraceMut s' es s'' →
      HsWeakTraceMut s (e :: es) s''

/-- The kill: replaying the frozen weakened-guard counterexample trace fails at
the final `setData true` step because the mutated constructor still demands
`req = false`, while the step source has `req = true`. -/
theorem indep_weak_relation_retains_setData_guard :
    HsWeakTraceMut hsInit
      [HsEvent.raiseReq, HsEvent.capture, HsEvent.setData true]
      { req := true, ack := true, data := true, rxData := false } := by
  exact HsWeakTraceMut.cons
    (HsWeakStepMut.raiseReq
      (s := { req := false, ack := false, data := false, rxData := false }) rfl rfl)
    (HsWeakTraceMut.cons
      (HsWeakStepMut.capture
        (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
      (HsWeakTraceMut.cons
        (HsWeakStepMut.setData
          (s := { req := true, ack := true, data := false, rxData := false })
          (b := true) rfl rfl)
        (HsWeakTraceMut.nil
          { req := true, ack := true, data := true, rxData := false })))

end SilicaMine.Protocol.AsyncHandshake.Mutants
