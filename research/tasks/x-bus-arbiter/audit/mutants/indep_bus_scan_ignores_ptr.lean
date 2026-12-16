/-
INDEPENDENT MUTANT (Stage 4, authored from contract.json `nl_spec` /
`frozen_definitions` only; not copied from the implementer mutants): the
contract's idle branch scans requests cyclically starting from `ptr`
(`busFindGrant N p req` starting at `p`) and grants the first non-zero
requester.  This mutant always scans from pointer 0, ignoring the stored
round-robin `ptr`.  On a concrete idle N = 2 state with `ptr = 1` and both
requesters driving `.one`, the contract requires requester 1 to be selected
and grant cell 1 to be known `.one`; the mutant selects requester 0, so the
contract assertion below cannot elaborate.
-/
import SilicaMine.Spec.XBusArbiter

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant bus step: idle branch scans from pointer 0 regardless of `s.ptr`. -/
def busStepMut (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one ∧ grantUnknownB s.grant = false then
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := i.req, grant := taintGrant s.grant i.req, inFlight := true,
        ptr := s.ptr }
  else
    let sel := busFindGrant N 0 i.req
    { reqLatch := i.req
      grant := latchGrant N sel i.req
      inFlight := sel.isSome
      ptr := match sel with
             | some _ => busNextPtr N s.ptr sel
             | none => s.ptr }

/-- Concrete idle N = 2 state whose round-robin pointer is 1. -/
def indepPtrOneState : BusState 2 where
  reqLatch := fun _ => .zero
  grant := zeroGrantX 2
  inFlight := false
  ptr := 1

/-- Both requesters assert known `.one`, downstream ready `.one`. -/
def indepBothReqInput : BusInput 2 where
  req := fun _ => .one
  ready := .one

/-- Contract kill: scanning from `ptr = 1` must select requester 1 first. -/
theorem indep_bus_scan_ignores_ptr_kill :
    ((busStepMut 2 indepPtrOneState indepBothReqInput).grant 1).reg = .one := by
  simp [busStepMut, indepPtrOneState, indepBothReqInput, busFindGrant, scanReq,
    latchGrant, busNextPtr]

end SilicaMine.Spec.Mutants
