/-
MUTANT (must be rejected): the in-flight non-retiring branch clears the grant
to known zero instead of holding/tainting via `taintGrant`, so backpressure
does not preserve the grant vector.  Killed by `bus_backpressure_holds_grant`
(grant equality conjunct), `bus_x_sticky_persistence`, `bus_x_nonvacuous` and
`busArbiter_blocks_latencyRefines`: on a known `.one` in-flight grant with a
stable granted request and ready `.zero`, the held grant cell 0 must stay
`.one`, while the mutant overwrites it with `.zero`.
-/
import SilicaMine.Spec.XBusArbiter

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant bus step: in-flight non-retiring branch overwrites the grant with
known zeros instead of holding the grant vector. -/
def busStepMut (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one ∧ grantUnknownB s.grant = false then
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := true, ptr := s.ptr }
  else
    let sel := busFindGrant N s.ptr i.req
    { reqLatch := i.req
      grant := latchGrant N sel i.req
      inFlight := sel.isSome
      ptr := match sel with
             | some _ => busNextPtr N s.ptr sel
             | none => s.ptr }

/-- Concrete known `.one` in-flight state at N = 2. -/
def mutInFlightState : BusState 2 where
  reqLatch := fun _ => .zero
  grant := fun k =>
    if k = 0 then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }
  inFlight := true
  ptr := 0

/-- All-known backpressure with the granted requester stable. -/
def mutBackpressureInput : BusInput 2 where
  req := fun _ => .one
  ready := .zero

/-- The kill: under backpressure the held grant cell 0 must stay `.one`. -/
theorem mutant_bus_backpressure_overwrites_grant :
    ((busStepMut 2 mutInFlightState mutBackpressureInput).grant 0).reg = .one := by
  simp [busStepMut, mutInFlightState, mutBackpressureInput, zeroGrantX]

end SilicaMine.Spec.Mutants
