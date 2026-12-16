/-
MUTANT (must be rejected): `taintGrantMut` returns the grant unchanged for
the known `.one` branch even when the granted requester withdraws/changes
(`req j != .one`), removing the stalled-withdrawal known -> `.x` transition.
Killed by `bus_request_withdrawal_taints_inflight`, `busAbortStream_x_at_eval`,
`bus_x_nonvacuous` and `busArbiter_blocks_latencyRefines`: starting from a
known `.one` in-flight grant whose requester withdraws while stalled, the
contract requires `.x` after the step, which the mutant (keeping `.one`)
cannot produce.
-/
import SilicaMine.Spec.XBusArbiter

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant taint: preserves `.x`, but never taints known `.one` when the
requester withdraws/changes. -/
def taintGrantMut {N : Nat} (g : XStateW N) (req : Fin N → FourState) : XStateW N :=
  fun j =>
    match (g j).reg with
    | .x => g j
    | .one => g j
    | .zero => g j
    | .z => g j

/-- Mutant bus step: identical to contract except the taint update. -/
def busStepMut (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one ∧ grantUnknownB s.grant = false then
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := i.req, grant := taintGrantMut s.grant i.req, inFlight := true,
        ptr := s.ptr }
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

/-- All-known stalled withdrawal at cell 0. -/
def mutWithdrawalInput : BusInput 2 where
  req := fun _ => .zero
  ready := .zero

/-- The kill: contract requires known `.one` -> `.x` on stalled withdrawal. -/
theorem mutant_bus_withdrawal_no_taint :
    ((busStepMut 2 mutInFlightState mutWithdrawalInput).grant 0).reg = .x := by
  simp [busStepMut, taintGrantMut, mutInFlightState, mutWithdrawalInput]

end SilicaMine.Spec.Mutants
