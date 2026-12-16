/-
MUTANT (must be rejected): the in-flight branch leaves `reqLatch` unchanged
instead of updating `reqLatch := i.req`, removing the independent
request-register update and request/grant state separation.  Killed by
`bus_backpressure_holds_grant` (`reqLatch = i.req` conjunct) and
`bus_x_nonvacuous` (`reqLatch 0 = .zero` at cycle 2 after sampling the
withdrawal input): on an in-flight state with `reqLatch = .zero`, an
all-known backpressure input driving `.one` must update `reqLatch`, while
the mutant keeps the stale zero.
-/
import SilicaMine.Spec.XBusArbiter

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant bus step: in-flight branches keep the old `reqLatch` instead of
sampling `i.req`. -/
def busStepMut (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one ∧ grantUnknownB s.grant = false then
      { reqLatch := s.reqLatch, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := s.reqLatch, grant := taintGrant s.grant i.req, inFlight := true,
        ptr := s.ptr }
  else
    let sel := busFindGrant N s.ptr i.req
    { reqLatch := i.req
      grant := latchGrant N sel i.req
      inFlight := sel.isSome
      ptr := match sel with
             | some _ => busNextPtr N s.ptr sel
             | none => s.ptr }

/-- Concrete in-flight state at N = 2 with stale zero request latch. -/
def mutInFlightState : BusState 2 where
  reqLatch := fun _ => .zero
  grant := fun k =>
    if k = 0 then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }
  inFlight := true
  ptr := 0

/-- All-known backpressure input with both requests `.one`. -/
def mutBackpressureInput : BusInput 2 where
  req := fun _ => .one
  ready := .zero

/-- The kill: in flight, `reqLatch` must independently sample the input. -/
theorem mutant_bus_reqLatch_frozen :
    (busStepMut 2 mutInFlightState mutBackpressureInput).reqLatch 0 = .one := by
  simp [busStepMut, mutInFlightState, mutBackpressureInput]

end SilicaMine.Spec.Mutants
