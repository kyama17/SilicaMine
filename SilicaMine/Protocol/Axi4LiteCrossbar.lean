import SilicaMine.Protocol.RoundRobinArbiter

/-!
# Parametric AXI4-Lite crossbar: response-owner routing and owner lock

Additive artifact-library extension (issue #126): a transaction-level,
single-slave AXI4-Lite crossbar control model with `N > 0` masters sharing one
slave.  This module imports only the frozen `SilicaMine.Protocol.RoundRobinArbiter`
module (for `findGrant` and its specification) and edits no existing module or
frozen definition.

The model keeps a round-robin pointer, locks the granted master as `owner`
while the slave is busy, ignores all requests while busy (non-preemption), and
presents a one-cycle response tag `respOwner` after the slave response pulse
with Moore one-hot routing in `xbarOut`.  `ownerReq` records the granted request
bit and is constrained by `XbarInv` while busy and by the idle grant
specification.

The strengthened headline `xbar_routing_owner_lock_and_grant_spec` conjoins:
initial/step/run invariant preservation; arbitrary `k`-cycle busy owner lock /
non-preemption independent of request activity; completed-transaction response
origin; combined non-preempt response routing to the locked owner only; the
idle grant specification tied to frozen `findGrant` (including meaningful
`ownerReq = true`), idle no-request behavior; exactly-one/zero response
routing; and the concrete `N = 2` non-preemption witness `xbar_witness`.  The
Stage 0 probe `xbar_response_routes_to_owner` is retained only as a supporting
corollary, not as a headline ingredient.

`0 < N` is essential: `XbarInv 0 xbarInit` is false (`0 < 0` fails),
`findGrant 0 p req = none`, and no idle grant occurs.  The `N = 0` edge is
documented and checked only as a vacuous boundary.

Non-claims: this is a REFORMALIZATION / artifact-library extension with no
mathematical novelty; the scope is the transaction-level single-slave
safety-routing slice only.  Full AXI4 bursts, IDs, outstanding ordering /
interleaving, write/read response ordering, address/data/byte-strobe channels,
multi-slave interconnect, response data/error codes, handshake timing, full
AXI4-Lite channel-level refinement, liveness/starvation-free/fairness/
backpressure, RTL/Yosys netlist linkage, synthesis, simulation VIP, physical
timing, and full `SeqCircuit`/`Tick`/four-state modeling are explicit
non-claims.  No publication or artifact-v1.6/Zenodo/alphaXiv metadata change.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar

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

/-- Concrete non-preemption witness input: master 0 requests at cycle 0,
master 1 requests at cycle 1 while the transaction is busy, and the slave
responds at cycle 2. -/
def xbar_witness_input (t : Nat) : XbarInput :=
  if t = 0 then { req := fun i => decide (i = 0), slaveResp := false }
  else if t = 1 then { req := fun i => decide (i = 1), slaveResp := false }
  else { req := fun _ => false, slaveResp := true }

theorem xbar_init_inv {N : Nat} (hN : 0 < N) : XbarInv N xbarInit := by
  refine ⟨hN, ?_, ?_, ?_⟩ <;> simp [xbarInit]

theorem xbar_step_inv {N : Nat} (hN : 0 < N) {s : XbarState} {inp : XbarInput}
    (hs : XbarInv N s) : XbarInv N (xbarStep N s inp) := by
  rcases hs with ⟨hptr, hbusy, hresp, hrespBusy⟩
  by_cases hb : s.busy = true
  · have hown := hbusy hb
    by_cases hr : inp.slaveResp = true
    · simp only [xbarStep, hb, hr, ite_true]
      refine ⟨hptr, ?_, ?_, ?_⟩
      · simp
      · intro _; simp [hown.1]
      · simp
    · simp only [xbarStep, hb, hr, ite_false, Bool.false_eq_true]
      refine ⟨hptr, ?_, ?_, ?_⟩
      · intro _; exact hown
      · intro h; simp at h
      · intro h; simp at h
  · have hb' : s.busy = false := Bool.eq_false_iff.mpr hb
    cases hfg : findGrant N s.ptr inp.req with
    | none =>
        simp only [xbarStep, hb', hfg]
        refine ⟨hptr, ?_, ?_, ?_⟩
        · intro h; simp at h
        · intro h; simp at h
        · intro h; simp at h
    | some j =>
        have hspec := scanFrom_some_spec (n := N) (req := inp.req)
          (p := s.ptr) (k := N) (j := j) (by simpa [findGrant] using hfg)
        obtain ⟨m, _, hj, hreqj⟩ := hspec
        have hjlt : j < N := by rw [hj]; exact Nat.mod_lt _ hN
        simp only [xbarStep, hb', hfg]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact Nat.mod_lt _ hN
        · intro _
          exact ⟨hjlt, hreqj⟩
        · intro h; simp at h
        · intro h; simp at h

theorem xbar_run_inv {N : Nat} (hN : 0 < N) (inp : Nat → XbarInput) :
    ∀ t, XbarInv N (xbarRun N inp t) := by
  intro t
  induction t with
  | zero => exact xbar_init_inv hN
  | succ t ih => exact xbar_step_inv hN ih

theorem xbar_busy_lock_until_resp {N : Nat} (inp : Nat → XbarInput) (t k : Nat)
    (hbusy : (xbarRun N inp t).busy = true)
    (hnorsp : ∀ u, u < k → (inp (t + u)).slaveResp = false) :
    (xbarRun N inp (t + k)).busy = true ∧
      (xbarRun N inp (t + k)).owner = (xbarRun N inp t).owner := by
  revert hnorsp
  induction k with
  | zero =>
      intro _
      simp [hbusy]
  | succ k ih =>
      intro hnorsp
      have hprev := ih (fun u hu => hnorsp u (by omega))
      have hb_k : (xbarRun N inp (t + k)).busy = true := hprev.1
      have ho_k : (xbarRun N inp (t + k)).owner = (xbarRun N inp t).owner := hprev.2
      have hr : (inp (t + k)).slaveResp = false := hnorsp k (by omega)
      have hstep : xbarRun N inp (t + (k + 1)) =
          xbarStep N (xbarRun N inp (t + k)) (inp (t + k)) := by
        rw [Nat.add_succ]
        rfl
      rw [hstep]
      simp [xbarStep, hb_k, hr, ho_k]

theorem xbar_resp_is_completed_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat)
    (hresp : (xbarRun N inp (t + 1)).resp = true) :
    (xbarRun N inp t).busy = true ∧
      (inp t).slaveResp = true ∧
      (xbarRun N inp (t + 1)).respOwner = (xbarRun N inp t).owner ∧
      (xbarRun N inp (t + 1)).respOwner < N ∧
      (xbarRun N inp (t + 1)).busy = false := by
  let s := xbarRun N inp t
  have hrun : xbarRun N inp (t + 1) = xbarStep N s (inp t) := rfl
  have hinv : XbarInv N s := xbar_run_inv hN inp t
  by_cases hb : s.busy = true
  · by_cases hr : (inp t).slaveResp = true
    · have hs : xbarStep N s (inp t) =
          { s with busy := false, resp := true, respOwner := s.owner } := by
        simp [xbarStep, hb, hr]
      have hown := hinv.2.1 hb
      rw [hrun, hs]
      exact ⟨hb, hr, rfl, hown.1, rfl⟩
    · have hr' : (inp t).slaveResp = false := Bool.eq_false_iff.mpr hr
      simp [hrun, xbarStep, hb, hr'] at hresp
  · have hb' : s.busy = false := Bool.eq_false_iff.mpr hb
    cases hfg : findGrant N s.ptr (inp t).req <;>
      simp [hrun, xbarStep, hb', hfg] at hresp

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
  have hlock := xbar_busy_lock_until_resp inp t k hbusy hnorsp
  have hb_k : (xbarRun N inp (t + k)).busy = true := hlock.1
  have ho_k : (xbarRun N inp (t + k)).owner = (xbarRun N inp t).owner := hlock.2
  have hrun : xbarRun N inp (t + k + 1) =
      xbarStep N (xbarRun N inp (t + k)) (inp (t + k)) := rfl
  have hs : xbarStep N (xbarRun N inp (t + k)) (inp (t + k)) =
      { (xbarRun N inp (t + k)) with busy := false, resp := true, respOwner := (xbarRun N inp (t + k)).owner } := by
    simp [xbarStep, hb_k, hresp]
  have hinv_k : XbarInv N (xbarRun N inp (t + k)) := xbar_run_inv hN inp (t + k)
  have hown_lt : (xbarRun N inp (t + k)).owner < N := (hinv_k.2.1 hb_k).1
  rw [hrun, hs]
  refine ⟨rfl, ho_k, hown_lt, rfl, ?_, ?_⟩
  · simp [xbarOut, ho_k]
  · intro i hi
    have hne : i ≠ (xbarRun N inp (t + k)).owner := by rwa [ho_k]
    simp [xbarOut, hne]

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
  obtain ⟨i, hi, hreqi⟩ := hreq
  obtain ⟨j, hfg, hjlt⟩ :=
    findGrant_some_of_req (n := N) (p := s.ptr) (i := i) hN hptr hi hreqi
  have hscan : scanFrom N inp.req s.ptr N = some j := by
    simpa [findGrant] using hfg
  obtain ⟨m, _, hj, hreqj⟩ := scanFrom_some_spec s.ptr N hscan
  refine ⟨j, hfg, hjlt, ?_⟩
  simp [xbarStep, hbusy, hfg, hreqj]

theorem xbar_idle_no_req_stays_idle {N : Nat} {s : XbarState} {inp : XbarInput}
    (hbusy : s.busy = false)
    (hnone : ∀ i, i < N → inp.req i = false) :
    (xbarStep N s inp).busy = false ∧
      (xbarStep N s inp).resp = false ∧
      (xbarStep N s inp).owner = s.owner ∧
      (xbarStep N s inp).ptr = s.ptr := by
  have hfg : findGrant N s.ptr inp.req = none := by
    cases h : findGrant N s.ptr inp.req with
    | none => rfl
    | some j =>
        exfalso
        have hscan : scanFrom N inp.req s.ptr N = some j := by
          simpa [findGrant] using h
        obtain ⟨m, hm, hj, hreqj⟩ := scanFrom_some_spec s.ptr N hscan
        have hn : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
        have hjlt : j < N := by
          rw [hj]
          exact Nat.mod_lt _ hn
        have hf : inp.req j = false := hnone j hjlt
        rw [hreqj] at hf
        exact Bool.noConfusion hf
  simp [xbarStep, hbusy, hfg]

theorem xbar_response_exactly_one {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    ((xbarRun N inp t).resp = true →
      ∃ i, i < N ∧ i = (xbarRun N inp t).respOwner ∧
        (xbarOut (xbarRun N inp t)).mresp i = true ∧
        (∀ j, j ≠ i → (xbarOut (xbarRun N inp t)).mresp j = false)) ∧
    ((xbarRun N inp t).resp = false →
      ∀ i, (xbarOut (xbarRun N inp t)).mresp i = false) := by
  constructor
  · intro hresp
    have hinv := xbar_run_inv hN inp t
    have hlt : (xbarRun N inp t).respOwner < N := hinv.2.2.1 hresp
    refine ⟨(xbarRun N inp t).respOwner, hlt, rfl, ?_, ?_⟩
    · simp [xbarOut, hresp]
    · intro j hj
      simp [xbarOut, hresp, hj]
  · intro hresp i
    simp [xbarOut, hresp]

theorem xbar_response_routes_to_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    (∀ i, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarRun N inp t).resp = true ∧
        i = (xbarRun N inp t).respOwner ∧
        (xbarRun N inp t).respOwner < N) ∧
    (∀ i j, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarOut (xbarRun N inp t)).mresp j = true → i = j) := by
  have hinv := xbar_run_inv hN inp t
  have hrespOwner : (xbarRun N inp t).resp = true →
      (xbarRun N inp t).respOwner < N := hinv.2.2.1
  constructor
  · intro i hi
    simp only [xbarOut, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨hi.1, hi.2, hrespOwner hi.1⟩
  · intro i j hi hj
    simp only [xbarOut, Bool.and_eq_true, decide_eq_true_eq] at hi hj
    rw [hi.2, hj.2]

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
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact xbar_run_inv (by decide) xbar_witness_input 3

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
  refine ⟨xbar_init_inv hN, ?_, ?_, ?_, ?_, xbar_witness⟩
  · intro s inp hs
    exact xbar_step_inv hN hs
  · intro inp
    refine ⟨xbar_run_inv hN inp, ?_, ?_, ?_, ?_⟩
    · intro t k hbusy hnorsp
      exact xbar_busy_lock_until_resp inp t k hbusy hnorsp
    · intro t hresp
      exact xbar_resp_is_completed_owner hN inp t hresp
    · intro t k hbusy hnorsp hresp
      exact xbar_nonpreempt_response_to_locked_owner hN inp t k hbusy hnorsp hresp
    · intro t
      exact xbar_response_exactly_one hN inp t
  · intro s inp hbusy hptr hreq
    exact xbar_idle_grant_spec hN hbusy hptr hreq
  · intro s inp hbusy hnone
    exact xbar_idle_no_req_stays_idle hbusy hnone

end SilicaMine.Protocol.Axi4LiteCrossbar
