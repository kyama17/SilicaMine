/-
INDEPENDENT MUTANT (Stage 4, authored from contract.json `nl_spec` /
`frozen_definitions` only; not copied from the implementer mutants): the
contract's `latchGrant` must map a selected known `.one` request to a known
`.one` grant and any selected unknown (`.x`/`.z`) request to an unknown-owner
`.x` grant.  This mutant maps every selected request to a known `.one` grant,
so a selected `.x` request is never latched as `.x`.  On a concrete idle
N = 2 state with requester 0 driving `.x` and requester 1 `.zero`, the
contract's idle scan/latch requires grant cell 0 to be `.x`; the mutant
produces `.one`, so the contract assertion below cannot elaborate.
-/
import SilicaMine.Spec.XBusArbiter

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant grant latch: every selected request yields a known `.one` grant,
ignoring that a selected `.x`/`.z` request is unknown. -/
def latchGrantMut (N : Nat) (sel : Option (Fin N)) (req : Fin N → FourState) :
    XStateW N :=
  fun k =>
    match sel with
    | none => { reg := .zero, underRst := false, muxX := false }
    | some j =>
        if k = j then
          { reg := .one, underRst := false, muxX := false }
        else { reg := .zero, underRst := false, muxX := false }

/-- Mutant bus step: identical to contract except the grant latch. -/
def busStepMut (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one ∧ grantUnknownB s.grant = false then
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := i.req, grant := taintGrant s.grant i.req, inFlight := true,
        ptr := s.ptr }
  else
    let sel := busFindGrant N s.ptr i.req
    { reqLatch := i.req
      grant := latchGrantMut N sel i.req
      inFlight := sel.isSome
      ptr := match sel with
             | some _ => busNextPtr N s.ptr sel
             | none => s.ptr }

/-- Concrete idle N = 2 state at pointer 0. -/
def indepIdleState : BusState 2 where
  reqLatch := fun _ => .zero
  grant := zeroGrantX 2
  inFlight := false
  ptr := 0

/-- All-known control plus one unknown request at requester 0. -/
def indepUnknownReqInput : BusInput 2 where
  req := fun k => if k = 0 then .x else .zero
  ready := .one

/-- Contract kill: a selected unknown `.x` request must latch an unknown-owner
`.x` grant, not a known `.one` grant. -/
theorem indep_bus_latch_unknown_as_known_kill :
    ((busStepMut 2 indepIdleState indepUnknownReqInput).grant 0).reg = .x := by
  simp [busStepMut, indepIdleState, indepUnknownReqInput, latchGrantMut,
    busFindGrant, scanReq]

end SilicaMine.Spec.Mutants
