/-
# G2 skeleton for `xbar-liveness` (issue #147)

Stage 2 typecheck sketch only — no Stage 3 proof exists yet.  The frozen
signatures from `contract.json` are reproduced verbatim with open `by sorry`
bodies.  This file lives outside `SilicaMine/`; the closed production module
will be `SilicaMine.Protocol.Axi4LiteCrossbarLiveness` in
`SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean` at Stage 3.

Additive liveness extension of frozen `SilicaMine.Protocol.Axi4LiteCrossbar`
(#126, safety/routing/owner-lock only) and `SilicaMine.Protocol.RoundRobinArbiter`
(scan/findGrant).  No frozen definition, theorem or generated file is edited.
Scope is arbitrary N > 0 transaction-level single-slave crossbar liveness under
an explicit fair-slave assumption: busy transactions eventually respond, and a
persistently requesting in-range master eventually receives `mresp`.  Fixed
cycle bounds are not claimed (slave response delay is unbounded under
fairness); full AXI4 bursts/IDs/multi-slave/backpressure/X/RTL link and
mathematical novelty are non-claims.
-/

import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

/-- Fair-slave environment assumption: every busy state has some later cycle
(with no claim of a fixed bound) where the slave asserts `slaveResp`. -/
def XbarFairSlave (N : Nat) (inp : Nat → XbarInput) : Prop :=
  ∀ t, (xbarRun N inp t).busy = true →
    ∃ u, t ≤ u ∧ (inp u).slaveResp = true

/-- A master `i` keeps its request asserted forever. -/
def XbarPersistentReq (inp : Nat → XbarInput) (i : Nat) : Prop :=
  ∀ t, (inp t).req i = true

/-- Concrete fair-slave witness stream for N = 2: all masters request every
cycle and slaveResp alternates (asserted on odd cycles while busy). -/
def xbarFairWitnessInput (t : Nat) : XbarInput :=
  { req := fun _ => true, slaveResp := decide (t % 2 = 1) }

/-- Concrete unfair-slave witness stream: all masters request forever and
slaveResp is always false. -/
def xbarUnfairInput : Nat → XbarInput :=
  fun _ => { req := fun _ => true, slaveResp := false }

theorem xbar_busy_eventually_response (N : Nat) (inp : Nat → XbarInput)
    (hfair : XbarFairSlave N inp) (t : Nat)
    (hbusy : (xbarRun N inp t).busy = true) :
    ∃ v, t ≤ v ∧ (xbarRun N inp v).resp = true := by
  sorry

theorem xbar_persistent_eventually_served (N : Nat) (hN : 0 < N)
    (inp : Nat → XbarInput) (i : Nat) (hi : i < N)
    (hreq : XbarPersistentReq inp i) (hfair : XbarFairSlave N inp) :
    ∃ t, (xbarOut (xbarRun N inp t)).mresp i = true := by
  sorry

theorem xbar_fair_witness_is_fair :
    XbarFairSlave 2 xbarFairWitnessInput := by
  sorry

theorem xbar_fair_witness_serves_both :
    (∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 0 = true) ∧
      (∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 1 = true) := by
  sorry

theorem xbar_unfair_not_fair :
    ¬ XbarFairSlave 2 xbarUnfairInput := by
  sorry

theorem xbar_unfair_slave_no_mresp0 :
    ∀ t, (xbarOut (xbarRun 2 xbarUnfairInput t)).mresp 0 = false := by
  sorry

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness
