/-
# G2 skeleton for `axi4lite-crossbar-routing` (issue #126)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.**  The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies.  This file lives outside `SilicaMine/`
and the closed production module will be
`SilicaMine.Protocol.Axi4LiteCrossbar`
(`SilicaMine/Protocol/Axi4LiteCrossbar.lean`, namespace
`SilicaMine.Protocol.Axi4LiteCrossbar`) at Stage 3.

Additive artifact-library extension of the existing protocol library; the new
module imports only the frozen `SilicaMine.Protocol.RoundRobinArbiter` module
(for `findGrant` and its specification) and edits no frozen definition,
theorem, generated file or existing module.  The new declarations use the
unique prefix `Xbar*` / `xbar_*` (structures `XbarInput`, `XbarOutput`,
`XbarState`, definitions `xbarInit`, `xbarStep`, `xbarOut`, `xbarRun`,
`xbar_witness_input`, invariant `XbarInv`, and `xbar_*` theorems), so the
module can be imported later in `SilicaMine.lean` without duplicate global
declarations.

This is the transaction-level single-slave safety-routing slice only.  It is a
REFORMALIZATION / artifact-library extension with no mathematical novelty and
bounded negative prior-art evidence only.  The Stage 0 probe's
`xbar_response_routes_to_owner` is a definitional wrapper over `xbarOut` plus
`resp → respOwner < N`; it is retained only as a supporting corollary and is
**not** the headline.  The strengthened headline
`xbar_routing_owner_lock_and_grant_spec` conjoins:

* initial/one-step/run preservation of `XbarInv`;
* arbitrary `k`-cycle busy owner lock / non-preemption independent of the
  request stream;
* completed-transaction origin (`resp` at `t+1` forces prior `busy` and
  `slaveResp`, `respOwner = prior owner`, range, and `busy = false`);
* combined non-preemption corollary: after `k` busy cycles and `slaveResp`,
  the response is routed to the locked owner only, even if other masters
  request while busy;
* idle grant specification tied to frozen `findGrant` (in-range requesting
  owner, `ownerReq = true`, `resp = false`, `respOwner = j`, and
  `ptr = (j + 1) % N`);
* idle no-request behavior (stays idle, no response, owner/pointer unchanged);
* response exactly-one routing (`resp = true` routes to the unique in-range
  owner; `resp = false` routes to none);
* the concrete `N = 2` non-preemption witness `xbar_witness` (master 1
  requests at cycle 1 while busy, cycle 2 is busy with owner 0, cycle 3 routes
  the response to master 0 only, `mresp 2 = false`).

The `N = 0` edge is documented in the contract and vacuity plan
(`XbarInv 0 xbarInit` fails because `0 < 0` is false, `findGrant 0 p req` is
`none`, and no grant occurs); `0 < N` is an essential hypothesis.  Non-claims
include full AXI4 bursts/IDs/outstanding ordering/interleaving, address/data
channels, multi-slave, response data/error, liveness/starvation-free,
fairness/backpressure, RTL/Yosys netlist link, full SeqCircuit/Tick/X/four-state
modeling, and mathematical novelty.
-/

import SilicaMine.Protocol.RoundRobinArbiter

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.Skeleton

open SilicaMine.Protocol

/-- Inputs to the transaction-level single-slave crossbar: per-master request
vector (Nat-indexed like `RoundRobinArbiter`) and the slave response pulse. -/
structure XbarInput where
  req : Nat → Bool
  slaveResp : Bool

/-- Outputs: per-master response-valid vector. -/
structure XbarOutput where
  mresp : Nat → Bool

/-- Crossbar control state: a round-robin pointer, a locked transaction owner
while the slave is busy, and a one-cycle response tag after the slave pulse. -/
structure XbarState where
  busy : Bool
  owner : Nat
  ownerReq : Bool
  ptr : Nat
  resp : Bool
  respOwner : Nat

/-- Initial idle state with pointer at 0 and no in-flight or presented
transaction. -/
def xbarInit : XbarState :=
  { busy := false, owner := 0, ownerReq := false, ptr := 0,
    resp := false, respOwner := 0 }

/-- Next-state function: when idle, a round-robin grant locks the owner until
`slaveResp`; requests from other masters cannot preempt a busy transaction. -/
def xbarStep (N : Nat) (s : XbarState) (inp : XbarInput) : XbarState :=
  if s.busy = true then
    if inp.slaveResp = true then
      { s with busy := false, resp := true, respOwner := s.owner }
    else
      { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

/-- Moore output: a response is routed to the recorded owner only. -/
def xbarOut (s : XbarState) : XbarOutput :=
  { mresp := fun i => s.resp && decide (i = s.respOwner) }

/-- Structural crossbar invariant: pointer in range; busy transactions carry a
valid owner that was requesting at grant time; responses carry a valid owner
and are never simultaneous with a busy slave. -/
def XbarInv (N : Nat) (s : XbarState) : Prop :=
  s.ptr < N ∧
    (s.busy = true → s.owner < N ∧ s.ownerReq = true) ∧
    (s.resp = true → s.respOwner < N) ∧
    (s.resp = true → s.busy = false)

/-- State trajectory under an arbitrary input stream. -/
def xbarRun (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStep N (xbarRun N inp t) (inp t)

def xbar_witness_input (t : Nat) : XbarInput :=
  if t = 0 then { req := fun i => decide (i = 0), slaveResp := false }
  else if t = 1 then { req := fun i => decide (i = 1), slaveResp := false }
  else { req := fun _ => false, slaveResp := true }

theorem xbar_init_inv {N : Nat} (hN : 0 < N) : XbarInv N xbarInit := by
  sorry

theorem xbar_step_inv {N : Nat} (hN : 0 < N) {s : XbarState} {inp : XbarInput}
    (hs : XbarInv N s) : XbarInv N (xbarStep N s inp) := by
  sorry

theorem xbar_run_inv {N : Nat} (hN : 0 < N) (inp : Nat → XbarInput) :
    ∀ t, XbarInv N (xbarRun N inp t) := by
  sorry

theorem xbar_busy_lock_until_resp {N : Nat} (inp : Nat → XbarInput) (t k : Nat)
    (hbusy : (xbarRun N inp t).busy = true)
    (hnorsp : ∀ u, u < k → (inp (t + u)).slaveResp = false) :
    (xbarRun N inp (t + k)).busy = true ∧
      (xbarRun N inp (t + k)).owner = (xbarRun N inp t).owner := by
  sorry

theorem xbar_resp_is_completed_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat)
    (hresp : (xbarRun N inp (t + 1)).resp = true) :
    (xbarRun N inp t).busy = true ∧
      (inp t).slaveResp = true ∧
      (xbarRun N inp (t + 1)).respOwner = (xbarRun N inp t).owner ∧
      (xbarRun N inp (t + 1)).respOwner < N ∧
      (xbarRun N inp (t + 1)).busy = false := by
  sorry

theorem xbar_nonpreempt_response_to_locked_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t k : Nat)
    (hbusy : (xbarRun N inp t).busy = true)
    (hnorsp : ∀ u, u < k → (inp (t + u)).slaveResp = false)
    (hresp : (inp (t + k)).slaveResp = true) :
    (xbarRun N inp (t + k + 1)).resp = true ∧
      (xbarRun N inp (t + k + 1)).respOwner = (xbarRun N inp t).owner ∧
      (xbarRun N inp (t + k + 1)).respOwner < N ∧
      (xbarRun N inp (t + k + 1)).busy = false ∧
      (xbarOut (xbarRun N inp (t + k + 1))).mresp (xbarRun N inp t).owner = true ∧
      (∀ i, i ≠ (xbarRun N inp t).owner →
        (xbarOut (xbarRun N inp (t + k + 1))).mresp i = false) := by
  sorry

theorem xbar_idle_grant_spec {N : Nat} (hN : 0 < N) {s : XbarState} {inp : XbarInput}
    (hbusy : s.busy = false) (hptr : s.ptr < N)
    (hreq : ∃ i, i < N ∧ inp.req i = true) :
    ∃ j : Nat,
      findGrant N s.ptr inp.req = some j ∧
      j < N ∧
      (xbarStep N s inp).busy = true ∧
      (xbarStep N s inp).owner = j ∧
      inp.req j = true ∧
      (xbarStep N s inp).ownerReq = true ∧
      (xbarStep N s inp).ptr = (j + 1) % N ∧
      (xbarStep N s inp).resp = false ∧
      (xbarStep N s inp).respOwner = j := by
  sorry

theorem xbar_idle_no_req_stays_idle {N : Nat} {s : XbarState} {inp : XbarInput}
    (hbusy : s.busy = false)
    (hnone : ∀ i, i < N → inp.req i = false) :
    (xbarStep N s inp).busy = false ∧
      (xbarStep N s inp).resp = false ∧
      (xbarStep N s inp).owner = s.owner ∧
      (xbarStep N s inp).ptr = s.ptr := by
  sorry

theorem xbar_response_exactly_one {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    ((xbarRun N inp t).resp = true →
      ∃ i, i < N ∧ i = (xbarRun N inp t).respOwner ∧
        (xbarOut (xbarRun N inp t)).mresp i = true ∧
        (∀ j, j ≠ i → (xbarOut (xbarRun N inp t)).mresp j = false)) ∧
    ((xbarRun N inp t).resp = false →
      ∀ i, (xbarOut (xbarRun N inp t)).mresp i = false) := by
  sorry

theorem xbar_response_routes_to_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    (∀ i, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarRun N inp t).resp = true ∧
        i = (xbarRun N inp t).respOwner ∧
        (xbarRun N inp t).respOwner < N) ∧
    (∀ i j, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarOut (xbarRun N inp t)).mresp j = true → i = j) := by
  sorry

theorem xbar_witness :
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
    XbarInv 2 (xbarRun 2 xbar_witness_input 3) := by
  sorry

theorem xbar_routing_owner_lock_and_grant_spec {N : Nat} (hN : 0 < N) :
    XbarInv N xbarInit ∧
    (∀ (s : XbarState) (inp : XbarInput),
      XbarInv N s → XbarInv N (xbarStep N s inp)) ∧
    (∀ (inp : Nat → XbarInput),
      (∀ t : Nat, XbarInv N (xbarRun N inp t)) ∧
      (∀ (t k : Nat),
        (xbarRun N inp t).busy = true →
        (∀ u, u < k → (inp (t + u)).slaveResp = false) →
        (xbarRun N inp (t + k)).busy = true ∧
          (xbarRun N inp (t + k)).owner = (xbarRun N inp t).owner) ∧
      (∀ (t : Nat),
        (xbarRun N inp (t + 1)).resp = true →
        (xbarRun N inp t).busy = true ∧
          (inp t).slaveResp = true ∧
          (xbarRun N inp (t + 1)).respOwner = (xbarRun N inp t).owner ∧
          (xbarRun N inp (t + 1)).respOwner < N ∧
          (xbarRun N inp (t + 1)).busy = false) ∧
      (∀ (t k : Nat),
        (xbarRun N inp t).busy = true →
        (∀ u, u < k → (inp (t + u)).slaveResp = false) →
        (inp (t + k)).slaveResp = true →
        (xbarRun N inp (t + k + 1)).resp = true ∧
          (xbarRun N inp (t + k + 1)).respOwner = (xbarRun N inp t).owner ∧
          (xbarRun N inp (t + k + 1)).respOwner < N ∧
          (xbarRun N inp (t + k + 1)).busy = false ∧
          (xbarOut (xbarRun N inp (t + k + 1))).mresp (xbarRun N inp t).owner = true ∧
          (∀ i, i ≠ (xbarRun N inp t).owner →
            (xbarOut (xbarRun N inp (t + k + 1))).mresp i = false)) ∧
      (∀ (t : Nat),
        ((xbarRun N inp t).resp = true →
          ∃ i, i < N ∧ i = (xbarRun N inp t).respOwner ∧
            (xbarOut (xbarRun N inp t)).mresp i = true ∧
            (∀ j, j ≠ i → (xbarOut (xbarRun N inp t)).mresp j = false)) ∧
        ((xbarRun N inp t).resp = false →
          ∀ i, (xbarOut (xbarRun N inp t)).mresp i = false))) ∧
    (∀ (s : XbarState) (inp : XbarInput),
      s.busy = false →
      s.ptr < N →
      (∃ i, i < N ∧ inp.req i = true) →
      ∃ j : Nat,
        findGrant N s.ptr inp.req = some j ∧
        j < N ∧
        (xbarStep N s inp).busy = true ∧
        (xbarStep N s inp).owner = j ∧
        inp.req j = true ∧
        (xbarStep N s inp).ownerReq = true ∧
        (xbarStep N s inp).ptr = (j + 1) % N ∧
        (xbarStep N s inp).resp = false ∧
        (xbarStep N s inp).respOwner = j) ∧
    (∀ (s : XbarState) (inp : XbarInput),
      s.busy = false →
      (∀ i, i < N → inp.req i = false) →
      (xbarStep N s inp).busy = false ∧
        (xbarStep N s inp).resp = false ∧
        (xbarStep N s inp).owner = s.owner ∧
        (xbarStep N s inp).ptr = s.ptr) ∧
    ((xbar_witness_input 1).req 1 = true ∧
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
      XbarInv 2 (xbarRun 2 xbar_witness_input 3)) := by
  sorry

end SilicaMine.Protocol.Axi4LiteCrossbar.Skeleton
