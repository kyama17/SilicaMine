/-
MUTANT (must be rejected): the retire condition checks only `i.ready = .one`
and ignores `grantUnknownB s.grant`, so a grant containing `.x` can retire to
a known-zero idle state and clear `.x`.  Killed by `bus_x_sticky_persistence`,
`busAbortStream_x_at_eval` (at `l >= 1` where ready = `.one`),
`bus_x_unbounded_persistence` and `busArbiter_blocks_latencyRefines`
(at `l >= 1`): a tainted in-flight grant cell 0 must stay `.x` even when
ready is `.one`, while the mutant retires and outputs `.zero`.
-/
import SilicaMine.Spec.XBusArbiter

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant bus step: in-flight retire ignores whether the grant contains an
unknown `.x`/`.z` entry. -/
def busStepMut (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one then
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := i.req, grant := taintGrant s.grant i.req, inFlight := true,
        ptr := s.ptr }
  else
    let sel := busFindGrant N s.ptr i.req
    { reqLatch := i.req
      grant := latchGrant N sel i.req
      inFlight := sel.isSome
      ptr := match sel with
             | some _ => busNextPtr N s.ptr sel
             | none => s.ptr }

/-- Concrete tainted in-flight state at N = 2 (cell 0 is `.x`). -/
def mutTaintedState : BusState 2 where
  reqLatch := fun _ => .zero
  grant := fun k =>
    if k = 0 then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }
  inFlight := true
  ptr := 0

/-- All-known ready input (all requests `.zero`). -/
def mutReadyInput : BusInput 2 where
  req := fun _ => .zero
  ready := .one

/-- The kill: an `.x` grant cell cannot be cleared by retiring on ready. -/
theorem mutant_bus_retire_unknown_grant :
    ((busStepMut 2 mutTaintedState mutReadyInput).grant 0).reg = .x := by
  simp [busStepMut, mutTaintedState, mutReadyInput, zeroGrantX]

end SilicaMine.Spec.Mutants
