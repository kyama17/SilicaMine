# Blueprint — `xbar-liveness` (issue #147)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of frozen
`SilicaMine.Protocol.Axi4LiteCrossbar` (#126) and `RoundRobinArbiter`; no
mathematical novelty claimed.

## Public claim

For arbitrary `N > 0`, transaction-level single-slave AXI4-Lite crossbar
(`xbarStep` from #126), in a new additive module
`SilicaMine.Protocol.Axi4LiteCrossbarLiveness` only:

- `XbarFairSlave N inp := ∀ t, (xbarRun N inp t).busy = true → ∃ u, t ≤ u ∧
  (inp u).slaveResp = true` (fair slave; no fixed cycle bound).
- `XbarPersistentReq inp i t0 := ∀ t, t0 ≤ t → (inp t).req i = true`.
- First lemma `xbar_busy_eventually_response`: from `busy` at `t` and
  `XbarFairSlave`, there exists `v ≥ t` with `(xbarRun N inp v).resp = true`.
- Headline `xbar_persistent_eventually_served`: for `0 < N`, `i < N`, arbitrary
  start time `t0`, persistent request from `t0` onward and fair slave, there
  exists `t ≥ t0` with `(xbarOut (xbarRun N inp t)).mresp i = true`
  (arbitrarily-start-time strengthened; cyclic rank `(i + N - ptr) % N`
  guides progress).
- Concrete witnesses: `N=2` fair stream (all requests true, `slaveResp` on
  odd cycles) is fair and serves both masters; constant `slaveResp=false`
  unfair stream is not fair and never returns `mresp 0`.

Scope/non-claims: transaction-level single-slave liveness slice only; no
fixed cycle bound; no full AXI4 bursts/IDs/outstanding/multi-slave/response
data/error/backpressure scheduler; no RTL/Yosys/X/four-state; `N=0` vacuous
edge outside non-vacuous claims; no frozen edits; no publication.

## Frozen substrate and anchors

| Path | SHA-256 | Role |
| --- | --- | --- |
| `SilicaMine/Protocol/Axi4LiteCrossbar.lean` | `ef28ff0c…` | #126 crossbar model, safety/routing/owner-lock; imported only |
| `SilicaMine/Protocol/RoundRobinArbiter.lean` | `eabfcaf2…` | `findGrant`/`scanFrom` specification imported transitively |
| `SilicaMine/Protocol/Axi4Lite.lean` | `f748d626…` | single-slave liveness reference; untouched |
| `SilicaMine/Protocol/TileLinkUL.lean` | `9e446711…` | single-slave protocol; untouched |
| `SilicaMine/Core/Circuit.lean` | `05160f8a…` | core circuit; untouched |
| `SilicaMine/Protocol/ValidReady.lean` | `e5416a80…` | valid/ready dependency; untouched |
| `SilicaMine.lean` / `scripts/check_axioms.lean` | `68063e42…` / `93796892…` | append-only anchors at Stage 3/G5 only |

## New definitions (L1, new module only)

- `XbarFairSlave` (fair-slave predicate on input streams)
- `XbarPersistentReq` (persistent request predicate)
- `xbarFairWitnessInput` (N=2 fair witness stream: all requests true,
  `slaveResp := decide (t % 2 = 1)`)
- `xbarUnfairInput` (constant false slaveResp, all requests true)

## Dependency DAG

```
Axi4LiteCrossbar (frozen) + RoundRobinArbiter (frozen)
  ├─ L1 definitions (XbarFairSlave, XbarPersistentReq, witness/unfair streams)
  ├─ L2 Phase 1: xbar_busy_eventually_response
  │     direct `xbarStep` busy-cycle induction + fair-slave least future slaveResp
  │     (no fixed bound); first-response completion via frozen
  │     `xbar_resp_is_completed_owner` (not `xbar_busy_lock_until_resp`)
  ├─ L3 Phase 2: xbar_persistent_eventually_served (arbitrary start t0)
  │     each transaction completes by L2; idle grant advances cyclic rank
  │     (i + N - ptr) % N via findGrant/scanFrom; finite progress ≤ N
  ├─ L4 witnesses: fair_witness_is_fair, fair_witness_serves_both,
  │     unfair_not_fair, unfair_slave_no_mresp0
  └─ L5 G4 vacuity + 5 mutants + ≥1 independent mutant + stdlib crosscheck
        → G5 verify.sh, append-only anchors
```

## Gate plan

- **G0**: `G0_novelty.md`, `contract.json`, `blueprint.md`,
  `sketches/Skeleton.lean`; contract lint PASS; skeleton `lake env lean` exit 0
  with expected `sorry` warnings only.
- **G2/G3**: new additive module only; prove Phase 1/Phase 2 and witnesses;
  no `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; `lake build
  SilicaMine.Protocol.Axi4LiteCrossbarLiveness` exit 0.
- **G4**:
  - vacuity `audit/vacuity.lean` exit 0: N=2 fair witness fair & both served
    (e.g. t=2 master0, t=4 master1); N=2 unfair not fair and master0 never
    served; N=3/4 concrete fair schedules; explicit instantiation of headline
    and first lemma; request stream non-empty; no vacuous hypotheses.
  - 5 implementer mutants (`audit/mutants/*.lean`) all must FAIL; ≥1 reviewer
    independent `indep_*.lean` mutant killed.
  - stdlib-only crosscheck `scripts/crosscheck/xbar-liveness.py`: independent
    `scanFrom`/`findGrant` + crossbar model over N∈{1,2,3,4}; fair schedules
    with persistent requests; witness/unfair checks; sabotage variants;
    `Checker.finish()` JSON report.
  - axiom whitelist `[propext, Classical.choice, Quot.sound]`.
- **G5**: `bash scripts/verify.sh` exit 0; append-only import/axioms; no
  external publication/metadata changes.

## Falsifiers / kill criteria (frozen in contract)

1. Direct duplicate Lean 4 arbitrary-N crossbar liveness artifact.
2. Vacuous/direct fairness (specific response time assumed or conclusion in
   predicate), or `XbarFairSlave` unsatisfiable/trivial.
3. Re-skin: proof just applies `arbiter_starvation_free` or
   `xbar_nonpreempt_response_to_locked_owner` with no busy-transaction liveness
   induction / cyclic progress.
4. Unfair counterexample fails, or fixed-N decide/finite enumeration only.
5. Full AXI4/multi-slave/backpressure/X scope explosion, frozen edit, or
   native_decide/custom axiom/sorry.
6. Vacuity/mutant/crosscheck/axiom gate failure.

## Non-claims

Transaction-level single-slave liveness slice only; no fixed cycle bound; no
full AXI4 bursts/IDs/outstanding ordering/interleaving; no address/data
channels, multi-slave, response data/error, fairness scheduler/backpressure,
RTL/Yosys link, full SeqCircuit/Tick/X/four-state, mathematical novelty, or
publication without explicit user approval.
