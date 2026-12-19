import SilicaMine.Protocol.Axi4LiteCrossbar

/-!
# Vacuity witnesses for `axi4lite-crossbar-routing` (issue #126)

Concrete, non-vacuous instantiations of the frozen contract witnesses:

* (a) the explicit `N = 2` non-preemption witness assertions (cycle 1 master 1
  requests with `slaveResp = false`; cycle 2 is busy with owner 0; cycle 3 has
  `resp = true`, `respOwner = 0`, `busy = false`, `mresp 0 = true`,
  `mresp 1 = false`, `mresp 2 = false`, and `XbarInv 2`);
* (b) explicit instantiations/consumptions of the headline conjuncts: run
  invariant at cycles 0..3, owner lock at `t = 1, k = 1`, completed-owner
  response at `t = 2`, combined non-preempt response to the locked owner at
  `t = 1, k = 1`, idle grant specification at cycle 0 (with `findGrant` result
  `some 0`, `ownerReq = true`, `ptr = (0 + 1) % 2 = 1`), exactly-one routing at
  cycle 3, and idle no-request stays idle on a concrete idle state;
* (c) a concrete preempting mutant (busy branch overwriting the owner with
  requesting master 1 at cycle 1) that fails the non-preemption/witness
  properties at cycles 2/3 (`owner = 1`, cycle-3 response routed to master 1,
  `mresp 0 = false`);
* (d) concrete `N = 1` and `N = 3` traces showing pointer wrap
  (`(0 + 1) % 1 = 0`), round-robin rotation, reset wrap and response routing;
* (e) the explicit `N = 0` edge (`¬ XbarInv 0 xbarInit`, `findGrant 0 p req =
  none`, and no idle grant from `xbarInit`), confirming that `0 < N` is
  essential;
* (f) `ownerReq = true` non-vacuity on a busy locked state and the
  `resp = false` all-`mresp`-false instance.

All hypotheses are concrete/satisfiable; there are no empty or `False`
hypotheses, and the request stream is asserted in the witness.  This file
contains concrete instantiations, not replacements for the proofs, and adds or
weakens no frozen definition.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.Vacuity

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

/-! ## (a) Explicit `N = 2` non-preemption witness assertions -/

example : (xbar_witness_input 1).req 1 = true := by decide

example : (xbar_witness_input 1).slaveResp = false := by decide

example : (xbar_witness_input 2).slaveResp = true := by decide

example : (xbarRun 2 xbar_witness_input 1).owner = 0 := by decide

example : (xbarRun 2 xbar_witness_input 2).busy = true := by decide

example : (xbarRun 2 xbar_witness_input 2).owner = 0 := by decide

example : (xbarRun 2 xbar_witness_input 3).busy = false := by decide

example : (xbarRun 2 xbar_witness_input 3).resp = true := by decide

example : (xbarRun 2 xbar_witness_input 3).respOwner = 0 := by decide

example : (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 0 = true := by decide

example : (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 1 = false := by decide

example : (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 2 = false := by decide

example : XbarInv 2 (xbarRun 2 xbar_witness_input 3) :=
  xbar_run_inv (by decide : 0 < 2) xbar_witness_input 3

/-- The full concrete `N = 2` conjunction consumed directly from `xbar_witness`. -/
example :
    (xbar_witness_input 1).req 1 = true ∧
    (xbar_witness_input 1).slaveResp = false ∧
    (xbar_witness_input 2).slaveResp = true ∧
    (xbarRun 2 xbar_witness_input 1).owner = 0 ∧
    (xbarRun 2 xbar_witness_input 2).busy = true ∧
    (xbarRun 2 xbar_witness_input 2).owner = 0 ∧
    (xbarRun 2 xbar_witness_input 3).busy = false ∧
    (xbarRun 2 xbar_witness_input 3).resp = true ∧
    (xbarRun 2 xbar_witness_input 3).respOwner = 0 ∧
    (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 0 = true ∧
    (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 1 = false ∧
    (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 2 = false ∧
    XbarInv 2 (xbarRun 2 xbar_witness_input 3) :=
  xbar_witness

/-! ## (b) Explicit headline-conjunct instantiations -/

/-- Run invariant at cycles 0, 1, 2, 3 of the concrete `N = 2` witness. -/
example :
    XbarInv 2 (xbarRun 2 xbar_witness_input 0) ∧
    XbarInv 2 (xbarRun 2 xbar_witness_input 1) ∧
    XbarInv 2 (xbarRun 2 xbar_witness_input 2) ∧
    XbarInv 2 (xbarRun 2 xbar_witness_input 3) :=
  ⟨xbar_run_inv (by decide : 0 < 2) xbar_witness_input 0,
    xbar_run_inv (by decide : 0 < 2) xbar_witness_input 1,
    xbar_run_inv (by decide : 0 < 2) xbar_witness_input 2,
    xbar_run_inv (by decide : 0 < 2) xbar_witness_input 3⟩

/-- Concrete no-`slaveResp` hypothesis over the single busy cycle `t = 1`. -/
private theorem witness_no_resp_at_one :
    ∀ u, u < 1 → (xbar_witness_input (1 + u)).slaveResp = false := by
  intro u hu
  have hu0 : u = 0 := by omega
  subst hu0
  decide

/-- Owner lock at `t = 1, k = 1` (master 1 requests at cycle 1 while busy). -/
example :
    (xbarRun 2 xbar_witness_input (1 + 1)).busy = true ∧
      (xbarRun 2 xbar_witness_input (1 + 1)).owner =
        (xbarRun 2 xbar_witness_input 1).owner :=
  xbar_busy_lock_until_resp (N := 2) xbar_witness_input 1 1
    (by decide) witness_no_resp_at_one

/-- Completed-owner response at `t = 2`. -/
example :
    (xbarRun 2 xbar_witness_input 2).busy = true ∧
      (xbar_witness_input 2).slaveResp = true ∧
      (xbarRun 2 xbar_witness_input (2 + 1)).respOwner =
        (xbarRun 2 xbar_witness_input 2).owner ∧
      (xbarRun 2 xbar_witness_input (2 + 1)).respOwner < 2 ∧
      (xbarRun 2 xbar_witness_input (2 + 1)).busy = false :=
  xbar_resp_is_completed_owner (by decide : 0 < 2) xbar_witness_input 2
    (by decide)

/-- Combined non-preempt response to the locked owner at `t = 1, k = 1`. -/
example :
    (xbarRun 2 xbar_witness_input (1 + 1 + 1)).resp = true ∧
      (xbarRun 2 xbar_witness_input (1 + 1 + 1)).respOwner =
        (xbarRun 2 xbar_witness_input 1).owner ∧
      (xbarRun 2 xbar_witness_input (1 + 1 + 1)).respOwner < 2 ∧
      (xbarRun 2 xbar_witness_input (1 + 1 + 1)).busy = false ∧
      (xbarOut (xbarRun 2 xbar_witness_input (1 + 1 + 1))).mresp
        (xbarRun 2 xbar_witness_input 1).owner = true ∧
      (∀ i, i ≠ (xbarRun 2 xbar_witness_input 1).owner →
        (xbarOut (xbarRun 2 xbar_witness_input (1 + 1 + 1))).mresp i = false) :=
  xbar_nonpreempt_response_to_locked_owner (by decide : 0 < 2)
    xbar_witness_input 1 1 (by decide) witness_no_resp_at_one (by decide)

/-- Concrete idle-grant-spec hypotheses at cycle 0 (`xbarInit` with master 0
requesting). -/
example :
    xbarInit.busy = false ∧
      xbarInit.ptr < 2 ∧
      ∃ i, i < 2 ∧ (xbar_witness_input 0).req i = true :=
  ⟨rfl, by decide, ⟨0, by decide, by decide⟩⟩

/-- Idle grant specification instantiated at cycle 0: frozen `findGrant`
returns `some 0`, `ownerReq = true`, and `ptr = (0 + 1) % 2 = 1`. -/
example :
    ∃ j : Nat,
      findGrant 2 xbarInit.ptr (xbar_witness_input 0).req = some j ∧
      j < 2 ∧
      (xbarStep 2 xbarInit (xbar_witness_input 0)).busy = true ∧
      (xbarStep 2 xbarInit (xbar_witness_input 0)).owner = j ∧
      (xbar_witness_input 0).req j = true ∧
      (xbarStep 2 xbarInit (xbar_witness_input 0)).ownerReq = true ∧
      (xbarStep 2 xbarInit (xbar_witness_input 0)).ptr = (j + 1) % 2 ∧
      (xbarStep 2 xbarInit (xbar_witness_input 0)).resp = false ∧
      (xbarStep 2 xbarInit (xbar_witness_input 0)).respOwner = j :=
  xbar_idle_grant_spec (N := 2) (by decide : 0 < 2) (s := xbarInit)
    (inp := xbar_witness_input 0) rfl (by decide)
    ⟨0, by decide, by decide⟩

example : findGrant 2 xbarInit.ptr (xbar_witness_input 0).req = some 0 := by
  decide

example : (xbarStep 2 xbarInit (xbar_witness_input 0)).ownerReq = true := by
  decide

example : (xbarStep 2 xbarInit (xbar_witness_input 0)).ptr = 1 := by
  decide

example : (xbarStep 2 xbarInit (xbar_witness_input 0)).owner = 0 := by
  decide

/-- Exactly-one routing at cycle 3 (`resp = true` routes to the unique
in-range `respOwner = 0`). -/
example :
    (xbarRun 2 xbar_witness_input 3).resp = true →
      ∃ i, i < 2 ∧ i = (xbarRun 2 xbar_witness_input 3).respOwner ∧
        (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp i = true ∧
        (∀ j, j ≠ i → (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp j = false) :=
  (xbar_response_exactly_one (N := 2) (by decide : 0 < 2)
    xbar_witness_input 3).1

example :
    ∃ i, i < 2 ∧ i = 0 ∧
      (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp i = true ∧
      (∀ j, j ≠ i →
        (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp j = false) :=
  (xbar_response_exactly_one (N := 2) (by decide : 0 < 2)
    xbar_witness_input 3).1 (by decide)

/-- Concrete no-request idle input. -/
private def xbarNoReqInput : XbarInput :=
  { req := fun _ => false, slaveResp := false }

/-- Idle no-request stays idle on a concrete idle state. -/
example :
    (xbarStep 2 xbarInit xbarNoReqInput).busy = false ∧
      (xbarStep 2 xbarInit xbarNoReqInput).resp = false ∧
      (xbarStep 2 xbarInit xbarNoReqInput).owner = xbarInit.owner ∧
      (xbarStep 2 xbarInit xbarNoReqInput).ptr = xbarInit.ptr :=
  xbar_idle_no_req_stays_idle (N := 2) (s := xbarInit) (inp := xbarNoReqInput)
    rfl (by intro i _; rfl)

/-- Direct headline instantiation at `N = 2`: the initial invariant conjunct. -/
example : XbarInv 2 xbarInit :=
  (xbar_routing_owner_lock_and_grant_spec (N := 2) (by decide : 0 < 2)).1

/-- Direct headline instantiation at `N = 2`: the run-invariant conjunct
applied at the witness response cycle 3. -/
example : XbarInv 2 (xbarRun 2 xbar_witness_input 3) := by
  have h := xbar_routing_owner_lock_and_grant_spec (N := 2) (by decide : 0 < 2)
  exact (h.2.2.1 xbar_witness_input).1 3

/-- Supporting probe-wrapper corollary instantiated at the witness response. -/
example :
    (xbarOut (xbarRun 2 xbar_witness_input 3)).mresp 0 = true →
      (xbarRun 2 xbar_witness_input 3).resp = true ∧
        0 = (xbarRun 2 xbar_witness_input 3).respOwner ∧
        (xbarRun 2 xbar_witness_input 3).respOwner < 2 :=
  (xbar_response_routes_to_owner (N := 2) (by decide : 0 < 2)
    xbar_witness_input 3).1 0

/-! ## (c) Preempting mutant fails the witness at cycles 2/3 -/

/-- Mutant busy branch: while busy with `slaveResp = false`, overwrite the
locked owner with requesting master 1 instead of holding the locked owner. -/
private def xbarStepPreempt (N : Nat) (s : XbarState) (inp : XbarInput) : XbarState :=
  if s.busy = true then
    if inp.slaveResp = true then
      { s with busy := false, resp := true, respOwner := s.owner }
    else
      { s with owner := (if inp.req 1 = true then 1 else s.owner), resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

private def xbarRunPreempt (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStepPreempt N (xbarRunPreempt N inp t) (inp t)

/-- Under the preempting mutant, master 1's cycle-1 request overwrites the
locked owner, so cycle 2 is busy with owner 1 instead of owner 0. -/
example : (xbarRunPreempt 2 xbar_witness_input 2).busy = true ∧
    (xbarRunPreempt 2 xbar_witness_input 2).owner = 1 := by
  decide

/-- The preemption witness fails: owner at cycle 2 differs from the locked
owner at cycle 1. -/
example :
    (xbarRunPreempt 2 xbar_witness_input 2).owner ≠
      (xbarRunPreempt 2 xbar_witness_input 1).owner := by
  decide

/-- Consequently the mutant routes the cycle-3 response to master 1, and
`mresp 0` is false (the contract witness requires master 0). -/
example :
    (xbarRunPreempt 2 xbar_witness_input 3).resp = true ∧
      (xbarRunPreempt 2 xbar_witness_input 3).respOwner = 1 ∧
      (xbarOut (xbarRunPreempt 2 xbar_witness_input 3)).mresp 1 = true ∧
      (xbarOut (xbarRunPreempt 2 xbar_witness_input 3)).mresp 0 = false := by
  decide

/-! ## (d) Concrete `N = 1` and `N = 3` traces -/

/-- `N = 1` input: master 0 requests at cycle 0, no requests while busy, and
the slave responds at cycle 2. -/
private def xbarN1Input (t : Nat) : XbarInput :=
  if t = 0 then { req := fun i => decide (i = 0), slaveResp := false }
  else if t = 1 then { req := fun _ => false, slaveResp := false }
  else { req := fun _ => false, slaveResp := true }

/-- `N = 1` grant: single master owns the slave and the pointer wraps to
`(0 + 1) % 1 = 0`. -/
example :
    (xbarRun 1 xbarN1Input 1).busy = true ∧
      (xbarRun 1 xbarN1Input 1).owner = 0 ∧
      (xbarRun 1 xbarN1Input 1).ownerReq = true ∧
      (xbarRun 1 xbarN1Input 1).ptr = 0 := by
  decide

/-- `N = 1` response: routed to master 0 only, with no response to master 1. -/
example :
    (xbarRun 1 xbarN1Input 3).busy = false ∧
      (xbarRun 1 xbarN1Input 3).resp = true ∧
      (xbarRun 1 xbarN1Input 3).respOwner = 0 ∧
      (xbarOut (xbarRun 1 xbarN1Input 3)).mresp 0 = true ∧
      (xbarOut (xbarRun 1 xbarN1Input 3)).mresp 1 = false := by
  decide

/-- `N = 3` input: on even cycles all three masters request (grant phase on
idle cycles), and on odd cycles the slave responds (busy cycles). -/
private def xbarN3Input (t : Nat) : XbarInput :=
  if t % 2 = 0 then
    { req := fun i => decide (i < 3), slaveResp := false }
  else
    { req := fun i => decide (i < 3), slaveResp := true }

/-- `N = 3` round-robin rotation over three transactions: pointer starts at 0,
grants master 0, 1, 2, then wraps back to 0. -/
example :
    (xbarRun 3 xbarN3Input 1).owner = 0 ∧
      (xbarRun 3 xbarN3Input 1).busy = true ∧
      (xbarRun 3 xbarN3Input 1).ptr = 1 ∧
      (xbarRun 3 xbarN3Input 2).resp = true ∧
      (xbarRun 3 xbarN3Input 2).respOwner = 0 ∧
      (xbarRun 3 xbarN3Input 3).owner = 1 ∧
      (xbarRun 3 xbarN3Input 3).busy = true ∧
      (xbarRun 3 xbarN3Input 3).ptr = 2 ∧
      (xbarRun 3 xbarN3Input 4).resp = true ∧
      (xbarRun 3 xbarN3Input 4).respOwner = 1 ∧
      (xbarRun 3 xbarN3Input 5).owner = 2 ∧
      (xbarRun 3 xbarN3Input 5).busy = true ∧
      (xbarRun 3 xbarN3Input 5).ptr = 0 ∧
      (xbarRun 3 xbarN3Input 6).resp = true ∧
      (xbarRun 3 xbarN3Input 6).respOwner = 2 ∧
      (xbarRun 3 xbarN3Input 7).owner = 0 ∧
      (xbarRun 3 xbarN3Input 7).busy = true ∧
      (xbarRun 3 xbarN3Input 7).ptr = 1 := by
  decide

/-- `N = 3` response routing at the reset-wrap transaction: master 0 only. -/
example :
    (xbarOut (xbarRun 3 xbarN3Input 8)).mresp 0 = true ∧
      (xbarOut (xbarRun 3 xbarN3Input 8)).mresp 1 = false ∧
      (xbarOut (xbarRun 3 xbarN3Input 8)).mresp 2 = false ∧
      (xbarRun 3 xbarN3Input 8).resp = true ∧
      (xbarRun 3 xbarN3Input 8).respOwner = 0 := by
  decide

/-! ## (e) Explicit `N = 0` edge (vacuous boundary; `0 < N` is essential) -/

example : ¬ XbarInv 0 xbarInit := by
  simp [XbarInv, xbarInit]

example (p : Nat) (req : Nat → Bool) : findGrant 0 p req = none := by
  simp [findGrant, scanFrom]

private def xbarAllTrueInput : XbarInput :=
  { req := fun _ => true, slaveResp := false }

example : (xbarStep 0 xbarInit xbarAllTrueInput).busy = false := by
  simp [xbarStep, xbarInit, findGrant, scanFrom]

example (inp : XbarInput) : (xbarStep 0 xbarInit inp).busy = false := by
  simp [xbarStep, xbarInit, findGrant, scanFrom]

example : (xbarRun 0 (fun _ => xbarAllTrueInput) 1).busy = false := by
  simp [xbarRun, xbarStep, xbarInit, findGrant, scanFrom]

/-! ## (f) `ownerReq` and no-response non-vacuity instances -/

/-- `ownerReq` is meaningful: on the busy locked state at cycle 2 it is
`true` together with `busy = true` and `owner = 0`. -/
example :
    (xbarRun 2 xbar_witness_input 2).busy = true ∧
      (xbarRun 2 xbar_witness_input 2).ownerReq = true ∧
      (xbarRun 2 xbar_witness_input 2).owner = 0 := by
  decide

/-- `resp = false` implies every `mresp` is false, instantiated at `xbarInit`
and at the busy no-response state cycle 1. -/
example : ∀ i, (xbarOut xbarInit).mresp i = false := by
  intro i
  simp [xbarOut, xbarInit]

example : ∀ i, (xbarOut (xbarRun 2 xbar_witness_input 1)).mresp i = false := by
  intro i
  have hresp : (xbarRun 2 xbar_witness_input 1).resp = false := by decide
  simp [xbarOut, hresp]

end SilicaMine.Protocol.Axi4LiteCrossbar.Vacuity
