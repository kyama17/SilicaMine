# Blueprint — `axi4lite-crossbar-routing` (issue #126)

## Public claim / headline

Additively extend the frozen SilicaMine protocol library with a uniquely named
parametric **transaction-level single-slave AXI4-Lite crossbar** routing and
owner-lock model in a new module only
(`SilicaMine/Protocol/Axi4LiteCrossbar.lean`, module/namespace
`SilicaMine.Protocol.Axi4LiteCrossbar`, unique `Xbar*`/`xbar_*` prefix).  The
new module imports only the frozen
`SilicaMine.Protocol.RoundRobinArbiter` module (for `findGrant` and its frozen
scan specification) and edits no frozen definition, theorem, generated file or
existing module.  Gate 1 RFC is not needed.

This slice models `N > 0` masters sharing one slave with a round-robin pointer,
a locked transaction owner while the slave is busy, and a one-cycle response
tag.  It proves the safety-routing core: owner lock / non-preemption over
arbitrary busy-cycle counts, response origin from the completed locked owner,
exactly-one response routing, idle grant tied to the frozen `findGrant`
specification (with a meaningful `ownerReq` latch), idle no-request behavior,
invariant preservation along runs, and a concrete non-vacuous `N = 2`
non-preemption witness.

This is a **REFORMALIZATION / artifact-library extension** with **no
mathematical novelty** and bounded negative prior-art evidence only.  Scope is
deliberately the **transaction-level single-slave safety-routing slice**; full
AXI4 bursts/IDs/outstanding ordering/interleaving, address/data channels,
multi-slave, response data/error, liveness/starvation-free (the frozen
`RoundRobinArbiter` theorem is separate), fairness/backpressure, RTL/Yosys
netlist link, full `SeqCircuit`/`Tick`/X/four-state modeling, and mathematical
novelty are explicit non-claims.

The Stage 0 probe's `xbar_response_routes_to_owner` is a definitional wrapper
over `xbarOut` plus `resp → respOwner < N`.  It is retained only as a
supporting corollary (`xbar_response_routes_to_owner`) and is **not** a
headline ingredient.  The `ownerReq` field is meaningful (not an unused latch):
`XbarInv` requires `ownerReq = true` while busy, and `xbar_idle_grant_spec`
freezes `ownerReq = true` after a granted request.

## New definitions (new module only, frozen at G1)

```lean
import SilicaMine.Protocol.RoundRobinArbiter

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
```

`xbarStep` uses the frozen `findGrant N s.ptr inp.req` from
`SilicaMine.Protocol.RoundRobinArbiter` in the idle branch only; the busy
branch never consults `inp.req`, which is exactly the non-preemption lock.

## Frozen headline statement

```lean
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
      XbarInv 2 (xbarRun 2 xbar_witness_input 3))
```

The headline is not closed by `decide`/`native_decide` or finite enumeration;
the proof is by `xbarStep`/`xbarRun` induction and case analysis plus the
frozen `findGrant_some_of_req` / `scanFrom_some_spec`.  Only the concrete
witness `xbar_witness` evaluates its concrete `N = 2` trace.

## Supporting theorem signatures (frozen; G2 skeleton exit 0)

```lean
theorem xbar_init_inv {N : Nat} (hN : 0 < N) : XbarInv N xbarInit

theorem xbar_step_inv {N : Nat} (hN : 0 < N) {s : XbarState} {inp : XbarInput}
    (hs : XbarInv N s) : XbarInv N (xbarStep N s inp)

theorem xbar_run_inv {N : Nat} (hN : 0 < N) (inp : Nat → XbarInput) :
    ∀ t, XbarInv N (xbarRun N inp t)

theorem xbar_busy_lock_until_resp {N : Nat} (inp : Nat → XbarInput) (t k : Nat)
    (hbusy : (xbarRun N inp t).busy = true)
    (hnorsp : ∀ u, u < k → (inp (t + u)).slaveResp = false) :
    (xbarRun N inp (t + k)).busy = true ∧
      (xbarRun N inp (t + k)).owner = (xbarRun N inp t).owner

theorem xbar_resp_is_completed_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat)
    (hresp : (xbarRun N inp (t + 1)).resp = true) :
    (xbarRun N inp t).busy = true ∧
      (inp t).slaveResp = true ∧
      (xbarRun N inp (t + 1)).respOwner = (xbarRun N inp t).owner ∧
      (xbarRun N inp (t + 1)).respOwner < N ∧
      (xbarRun N inp (t + 1)).busy = false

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
        (xbarOut (xbarRun N inp (t + k + 1))).mresp i = false)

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
      (xbarStep N s inp).respOwner = j

theorem xbar_idle_no_req_stays_idle {N : Nat} {s : XbarState} {inp : XbarInput}
    (hbusy : s.busy = false)
    (hnone : ∀ i, i < N → inp.req i = false) :
    (xbarStep N s inp).busy = false ∧
      (xbarStep N s inp).resp = false ∧
      (xbarStep N s inp).owner = s.owner ∧
      (xbarStep N s inp).ptr = s.ptr

theorem xbar_response_exactly_one {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    ((xbarRun N inp t).resp = true →
      ∃ i, i < N ∧ i = (xbarRun N inp t).respOwner ∧
        (xbarOut (xbarRun N inp t)).mresp i = true ∧
        (∀ j, j ≠ i → (xbarOut (xbarRun N inp t)).mresp j = false)) ∧
    ((xbarRun N inp t).resp = false →
      ∀ i, (xbarOut (xbarRun N inp t)).mresp i = false)

theorem xbar_response_routes_to_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    (∀ i, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarRun N inp t).resp = true ∧
        i = (xbarRun N inp t).respOwner ∧
        (xbarRun N inp t).respOwner < N) ∧
    (∀ i j, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarOut (xbarRun N inp t)).mresp j = true → i = j)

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
    XbarInv 2 (xbarRun 2 xbar_witness_input 3)
```

## Proof DAG (leaf-first)

Leaves (no dependencies beyond definitions / frozen arbiter lemmas):

1. `xbar_init_inv` — unfold `XbarInv`, `xbarInit`, use `hN : 0 < N` for the
   pointer range and Bool reductions for the three implications.
2. `xbar_busy_lock_until_resp` — induction on `k` (revert `hnorsp`):
   `k = 0` is `simp [hbusy]`; for `k + 1`, apply the induction hypothesis to
   get busy/owner at `t + k`, rewrite `t + (k+1) = (t+k) + 1`, and evaluate
   `xbarStep` with `busy = true` and `slaveResp = false` at cycle `t + k`
   (the busy branch completely ignores `inp.req`).  No `0 < N` or invariant
   assumption is needed.
3. `xbar_resp_is_completed_owner` — write `s := xbarRun N inp t` and
   `xbarRun N inp (t+1) = xbarStep N s (inp t)`.  Case split on `s.busy`;
   if idle, both `findGrant` branches set `resp = false`, contradicting
   `hresp`; if busy, `slaveResp = false` sets `resp = false`, contradicting
   `hresp`, so `slaveResp = true` and the return record gives `respOwner =
   s.owner` and `busy = false`; `s.owner < N` follows from
   `xbar_run_inv hN inp t` and the busy invariant.
4. `xbar_idle_grant_spec` — destruct `hreq` to `⟨i, hi, hreqi⟩`; invoke
   frozen `findGrant_some_of_req` with `hN`, `hptr`, `hi`, `hreqi` to get
   `findGrant ... = some j` and `j < N`; apply frozen
   `scanFrom_some_spec` to obtain `inp.req j = true` (and modular
   representation); unfold `xbarStep` with `busy = false` and the match on
   `some j` to conclude all fields, including `ownerReq = inp.req j = true`
   and `ptr = (j+1) % N`.
5. `xbar_idle_no_req_stays_idle` — show `findGrant N s.ptr inp.req = none`:
   case on `findGrant`; in the `some j` case, `scanFrom_some_spec` gives
   `m < N`, hence `0 < N` and `j = (s.ptr + m) % N < N` with
   `inp.req j = true`, contradicting `hnone j hjlt`; then unfold the idle
   `none` branch to get `busy = false`, `resp = false`, `owner = s.owner`,
   `ptr = s.ptr`.
6. `xbar_response_exactly_one` — if `resp = true`, take
   `i := respOwner`; `xbar_run_inv` gives `i < N`; `xbarOut` evaluates
   `mresp i = true` by reflexivity of `decide (i = i)`, and for `j ≠ i`,
   `mresp j = false` by `decide_eq_false`/Bool reduction; if `resp = false`,
   `s.resp && ... = false` for every `i`.
7. `xbar_response_routes_to_owner` — the Stage 0 probe wrapper proof
   (`xbar_run_inv` plus unfolding `xbarOut` via `Bool.and_eq_true` and
   `decide_eq_true_eq`); retained as a supporting corollary only.
8. `xbar_witness` — evaluate the concrete `N = 2` trace
   `xbar_witness_input` at cycles 1, 2, 3: cycle 0 grants master 0 with
   `ptr = 1`; cycle 1 has master 1 requesting while busy and `slaveResp =
   false`, so cycle 2 stays busy with owner 0; cycle 2 has `slaveResp =
   true`, so cycle 3 asserts `resp = true`, `respOwner = 0`, `busy =
   false`, and `mresp` is true only at 0 (`mresp 1 = false`, `mresp 2 =
   false`); `XbarInv 2 ...` follows from `xbar_run_inv (by decide) ... 3`.
   Concrete field equalities may use `decide`; the headline itself does not.

Intermediate nodes:

9. `xbar_step_inv` — case split on `s.busy` and (when busy) `inp.slaveResp`,
   and when idle case split `findGrant N s.ptr inp.req`:
   - busy + `slaveResp = true`: `busy := false`, `resp := true`,
     `respOwner := s.owner`; the busy invariant yields `s.owner < N`, so
     `respOwner < N`, `resp = true → busy = false` holds, and `ptr < N` is
     preserved;
   - busy + `slaveResp = false`: only `resp := false` changes, so the busy
     owner/ownerReq invariant and pointer range persist, and response
     implications become vacuous;
   - idle + `none`: all three implications remain vacuous and pointer range
     persists;
   - idle + `some j`: frozen `scanFrom_some_spec` gives `j < N` and
     `inp.req j = true`; the new state has `busy = true`, `owner = j`,
     `ownerReq = inp.req j = true`, `ptr = (j+1) % N < N`, `resp = false`,
     `respOwner = j`, so all invariant conjuncts hold.
10. `xbar_run_inv` — induction on `t` from `xbar_init_inv` using
    `xbar_step_inv`.
11. `xbar_nonpreempt_response_to_locked_owner` — combine
    `xbar_busy_lock_until_resp` at `(t, k)` to obtain busy and same owner at
    `t + k`, apply `xbar_resp_is_completed_owner` (or unfold one step with
    `busy = true` and `slaveResp = true`) at `t + k` to get response,
    `respOwner = owner (t+k) = owner t`, range from `xbar_run_inv`, and
    `busy = false`; unfold `xbarOut` to get `mresp` true at the locked owner
    and false at every other index.

Root:

12. `xbar_routing_owner_lock_and_grant_spec` — assemble the frozen
    conjunction from nodes 1, 9, 10, 2, 3, 11, 4, 5, 6, and 8 (the run block
    packages `xbar_run_inv`, `xbar_busy_lock_until_resp`,
    `xbar_resp_is_completed_owner`, `xbar_nonpreempt_response_to_locked_owner`,
    `xbar_response_exactly_one`; the idle-grant and idle-no-request clauses
    use `xbar_idle_grant_spec` / `xbar_idle_no_req_stays_idle`; the final
    clause is `xbar_witness`).  Proof is term/constructor assembly from
    structural lemmas, not `decide`.

Dependency sketch (arrows = "is used by"):

```
definitions + frozen findGrant/scanFrom_some_spec/findGrant_some_of_req
  ├─ xbar_init_inv ─┐
  ├─ xbar_busy_lock_until_resp ─┐
  ├─ xbar_idle_grant_spec ─┐    │
  ├─ xbar_idle_no_req_stays_idle │
  ├─ xbar_response_exactly_one   │
  ├─ xbar_witness                │
  └─ xbar_step_inv ─ xbar_run_inv ─ xbar_resp_is_completed_owner
                                      └─ xbar_nonpreempt_response_to_locked_owner
all of the above ─ xbar_routing_owner_lock_and_grant_spec
```

## N = 0 edge and witness plan

`0 < N` is essential:

- `XbarInv 0 xbarInit` is false because the first conjunct `s.ptr < 0`
  (`0 < 0`) is false;
- `findGrant 0 p req = scanFrom 0 req p 0 = none` for every `p` and `req`;
- in the idle branch `xbarStep 0 s inp` with `s.busy = false` therefore takes
  the `none` case and never grants; from `xbarInit`, `busy` stays false and
  no response owner can be in range;
- `xbar_idle_no_req_stays_idle` remains meaningful for `N = 0` (its `hnone`
  hypothesis is vacuous), but all non-vacuous grant/routing theorems carry
  `hN : 0 < N`.

The Stage 3 `audit/vacuity.lean` must check this edge explicitly and the
concrete `N = 2` witness, plus `N = 1` and `N = 3` traces if useful.

## Frozen hash anchors (re-measured on current `main`)

| Path | SHA-256 | Role |
| --- | --- | --- |
| `SilicaMine/Protocol/RoundRobinArbiter.lean` | `eabfcaf2970f528310afe9e70284c434df9ce8bdd6636e3fa4813ba4eafbf372` | frozen imported dependency (`findGrant`, `scanFrom_some_spec`, `findGrant_some_of_req`); read-only |
| `SilicaMine/Protocol/Axi4Lite.lean` | `f748d62683524031ab36dee268ac02dab4539aefebfaf118b860016b5a08ed8c` | frozen single-slave AXI4-Lite model; untouched |
| `SilicaMine/Protocol/TileLinkUL.lean` | `9e44671161d55daa70d93caf0ea5e95a071be0ab05b9304c6bcb516f66b68318` | frozen single-slave TileLink-UL model; untouched |
| `SilicaMine/Core/Circuit.lean` | `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b` | frozen sync circuit core; untouched |
| `SilicaMine/Protocol/ValidReady.lean` | `e5416a80502432091755385bff7ec2ac25fd635078831cec4544e8cc3da34e5e` | frozen valid/ready protocol dependency; untouched |
| `SilicaMine.lean` | `96cedd9785058c6bdb5b7b521a42416455486e74b9ed2c2c4278d6ff1bca3451` | append-only anchor on current main; Stage 3/G5 adds one import line |
| `scripts/check_axioms.lean` | `e85a855231da29891544d818b8f01d0057c7a6eefeafe0c0ae37dcd1ef7d41b2` | append-only anchor on current main; Stage 3/G5 appends `#print axioms` block |
| `SilicaMine/Protocol/Axi4LiteCrossbar.lean` | `null` (new module; not created at Stage 2) | new additive module, module/namespace `SilicaMine.Protocol.Axi4LiteCrossbar`, imports only `SilicaMine.Protocol.RoundRobinArbiter` |

The Stage 1 summary recorded older `SilicaMine.lean` (`77fb524b…`) and
`check_axioms.lean` (`8747de01…`) prefixes on `3a4a9cf`; main advanced due to
merged #123/#125/#114 append-only additions, so the current full hashes above
supersede those anchors.  No frozen file was edited by this task.

## Stage 2 verification record

- **G2 skeleton**: `lake env lean research/tasks/axi4lite-crossbar-routing/sketches/Skeleton.lean`
  → exit 0 under `set_option autoImplicit false`, with exactly 12 expected
  `sorry` warnings (one per frozen theorem statement) and no errors.  It
  imports only frozen `SilicaMine.Protocol.RoundRobinArbiter`.
- **Closed feasibility (scratch, outside repo, not committed)**:
  `/tmp/opencode/Axi4LiteCrossbarFeasibility.lean` defines the full model and
  closes all 12 statements with `lake env lean` exit 0, zero `sorry`, no
  Mathlib import, and headline `#print axioms` reports only
  `[propext, Quot.sound]` (inside the audit whitelist).
- **Contract lint**: `audit_runner.lint_contract` on
  `research/tasks/axi4lite-crossbar-routing/contract.json` →
  `errors: []`, PASS; `formal.theorem` appears in `formal.statement`; no
  `True`/`False`/`sorry`/`admit`/`by trivial` forbidden patterns in headline
  or supporting statements.
- **Local collision/registry checks (Stage 2)**: `grep -rn "Xbar\|xbar"`
  over `SilicaMine/` has no production collision;
  `SilicaMine/Protocol/Axi4LiteCrossbar.lean` does not exist yet;
  `mine_map.py check` gives `xbar_response_exactly_one`,
  `xbar_nonpreempt_response_to_locked_owner`, `XbarState` CLEAR_TO_MINE
  (exit 0); headline `xbar_routing_owner_lock_and_grant_spec` and
  `xbar_idle_grant_spec` SIMILAR_EXISTS only to arbiter/X vocabulary
  neighbours, no ALREADY_MINED/IN_PROGRESS; `axi4-lite crossbar`
  SIMILAR_EXISTS only `proto_axi4_lite` and `spec_rtl_cost`.
- **External prior art**: Stage 1 live survey (2026-12-19) recorded in issue
  #126 and `G0_novelty.md`; Stage 2 performed local checks only and fabricated
  no new live searches.  Bounded negative prior art supports the
  REFORMALIZATION / artifact-library extension claim; no mathematical novelty
  is claimed.

## Stage 3 audit plan

- **Vacuity witness (`audit/vacuity.lean`, exit 0)**:
  - explicit `N = 2` witness assertions from `xbar_witness`: cycle 1 master 1
    request true and `slaveResp = false`; cycle 2 `busy = true ∧ owner = 0`;
    cycle 3 `resp = true ∧ respOwner = 0 ∧ busy = false`, `mresp 0 = true`,
    `mresp 1 = false`, `mresp 2 = false`, `XbarInv 2`;
  - explicit instantiations of headline conjuncts at concrete states/cycles:
    run invariant at cycles 0..3, owner lock `t=1,k=1` with no `slaveResp` at
    cycle 1, completed-owner response at `t=2`, combined non-preemption
    response to locked owner at `t=1,k=1`, idle grant spec at cycle 0
    (`findGrant 2 0 req = some 0`, `ownerReq = true`, `ptr = 1`), exactly-one
    routing at cycle 3, idle no-request stays idle at a concrete idle state;
  - a concrete preempting-mutant refutation showing busy owner overwrite at
    cycle 1 makes cycle 2 owner 1 (not 0) and cycle 3 routes to master 1, so
    the non-preemption witness fails on the preempting mutant;
  - `N = 1` and `N = 3` concrete traces (pointer wrap `(0+1)%1 = 0`; rotation
    and response routing across three masters);
  - `N = 0` edge checks: `¬ XbarInv 0 xbarInit`, representative
    `findGrant 0 p req = none`, and `xbarStep 0 xbarInit inp` keeps
    `busy = false`;
  - `ownerReq = true` non-vacuity on a busy locked state and `resp = false`
    all-`mresp`-false instance.  No empty/`False` assumptions, no vacuous
    request stream, no frozen definition added or weakened.
- **Implementer mutants (planned 13, all must fail `lake env lean`)**:
  busy owner preemption/overwrite; `slaveResp` wrong `respOwner`; drops
  `resp`; leaves `busy`; idle `ownerReq := false`; idle wrong owner; idle
  no-request still busy; `mresp` broadcast; `mresp` always false; pointer no
  modulo; pointer no increment; owner/resp range out of range; witness input
  altered.  Each is mapped to its killed-by theorem(s) in `contract.json`.
- **Reviewer independent mutants**: `--require-independent-mutants 1`
  (`indep_*.lean` authored at Stage 4 from contract only); all must fail
  `lake env lean`.  Planned independent mutations: busy preempts owner,
  wrong `respOwner` / leaves busy, idle `ownerReq = false`, pointer no
  modulo, broadcast/always-false `mresp`, idle grant with no request, mutated
  witness input.
- **Stdlib exact crosscheck**:
  `scripts/crosscheck/axi4lite-crossbar-routing.py` (Python standard library
  only, no Lean import) re-implements `scanFrom`/`findGrant`, state/step/out/
  inv/run independently; checks `N ∈ {1,2,3,4}` and `N = 0` edge over
  deterministic traces and fixed-seed request/slaveResp streams (multiple
  cycles), plus invariant, owner lock, response owner = locked owner,
  exactly-one iff resp, grant spec and pointer mod, witness assertions;
  sabotage variants (owner overwrite, wrong `respOwner`, broadcast, no
  modulo, ignore `slaveResp`, drop grant request check, `ownerReq` false,
  always-false `resp`) must fail and be detected; uses
  `scripts/crosscheck/_common.py` `Checker` and ends with JSON
  `{"task_id": "axi4lite-crossbar-routing", "checks": ..., "failures": [],
  "pass": true}`.
- **Axioms / build / purity**: whitelist
  `[propext, Classical.choice, Quot.sound]`; append-only `#print axioms`
  block in `scripts/check_axioms.lean` at Stage 3/G5 for the headline and all
  11 supporting theorems; no `sorry`/`admit`/custom axiom/`native_decide`/
  `bv_decide`; `lake build SilicaMine.Protocol.Axi4LiteCrossbar` and
  `bash scripts/verify.sh` exit 0.
- **Budget**: `max_rounds = 10`, `max_wall_min = 60`; escalation rule: 3
  consecutive compile retries without progress on one lemma ⇒
  `STUCK: <file> <lemma> <error>` to Geologist/Foreman; never weaken a frozen
  signature.

## Kill criteria / falsifiers

- **F1**: live re-check finds a direct Lean 4 parametric crossbar
  response-routing/owner-lock theorem or fixed-instance work with the same
  parametric claim ⇒ DUPLICATE/KILL.
- **F2**: Stage 2 contract/Stage 3 result reduces to the probe
  `xbar_response_routes_to_owner` definitional wrapper, omits genuine
  multi-cycle lock/non-preemption or completed-owner origin or frozen
  `findGrant` idle-grant spec, leaves `ownerReq` unused, or closes the
  headline by `decide`/`native_decide`/finite enumeration alone ⇒ KILL
  (scratch feasibility closed all 12 statements structurally, so no weak
  contract is frozen).
- **F3**: frozen edit/import of other task module or scope creep into
  full AXI4 bursts/IDs/outstanding/address-data channels/multi-slave/
  liveness/RTL/`SeqCircuit`/X ⇒ stop/escalate.
- **F4**: missing/vacuous witnesses (including missing N=2 explicit
  assertions, N=0 edge, or preempting-mutant failure), <3 implementer mutants
  or any survivor, no reviewer independent mutant, crosscheck/sabotage
  failure, or axiom violation ⇒ kill/fix.
- **F5**: overclaim of mathematical novelty, full AXI4 compliance, liveness,
  RTL/netlist, etc., or unapproved publication/metadata change ⇒ revise/kill.
- **F6**: namespace/prefix collision or weakening a frozen signature (adding
  assumptions, turning exactly-one into at-most-one, dropping witness
  assertions/N=0 documentation, omitting `ownerReq`) ⇒ resolve before Stage 3.

## Non-claims

- No mathematical novelty: REFORMALIZATION / artifact-library extension of
  the existing frozen protocol library; bounded negative prior art only.
- Scope is the transaction-level single-slave safety-routing slice only: no
  full AXI4 bursts, IDs, outstanding ordering/interleaving, address/data/
  strobe channels, multi-slave interconnect, response data/error codes,
  handshake timing, or full AXI4-Lite channel-level refinement.
- No liveness/starvation-free/fairness/backpressure claim; frozen
  `RoundRobinArbiter` starvation-free theorem is separate.
- No RTL/Yosys netlist link, synthesis, SystemVerilog/SVA, simulation VIP,
  physical timing, or hardware realizability; not a `SeqCircuit`/Tick/X/
  four-state model and not tied to `rtl/axi4_lite_slave.sv`.
- No modification of frozen `RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL`,
  `Core/Circuit`, `ValidReady` or existing definitions; new module imports
  only frozen `RoundRobinArbiter`; Gate 1 RFC not needed; unique namespace
  and prefix.
- `N = 0` is not claimed (vacuous edge documented only).
- No edits to #112 files/worktree or other tasks; unrelated dirty main-tree
  files untouched and never swept into commits; no external publication or
  artifact-v1.6/Zenodo/alphaXiv metadata changes.
