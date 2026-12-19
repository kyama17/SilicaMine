# Blueprint — `scoped-reset-sync` (issue #112, Scoped Recovery A1: additive `ScopedLatencyRefines`, clean-release positive recovery, and clause-wise protocol necessity)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #100 `XResetSync`, #73
`XStickyLatency`, #27 `LatencyRefinement`, #7 `cdc-latency` and #14/#53
`XState`; **no mathematical novelty claimed**. The frozen signatures in
`research/tasks/scoped-reset-sync/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 (`sorry` warnings only; no proof term is frozen at
Stage 2). New additive module (Stage 3):
`SilicaMine/Spec/ScopedLatencyRefines.lean`.

## Public claim

On the already-frozen reset-synchronizer boundary #100, add in a new module
only an explicit protocol-scoped latency refinement relation
`ScopedLatencyRefines P obs ε l C F`, with exact interface conservativity and
monotonicity laws against frozen `LatencyRefines`, and kernel-check:

1. **Interface**: `ScopedLatencyRefines UnrestrictedProtocol ... ↔ LatencyRefines ...`
   (conservativity), `LatencyRefines ... → ScopedLatencyRefines P ...`,
   monotonicity in the input-stream predicate `P` and in the error budget `ε`;
   frozen `LatencyRefines`, all 9 boundary modules and all generated files are
   untouched.
2. **Positive clean-release recovery**: under
   `ResetSyncCleanProtocol inp := (∀ t, (inp t).arstN = .one) ∧
   (∀ t, (inp t).nearEdge = false) ∧
   (∀ t j, (inp t).din j = .zero ∨ (inp t).din j = .one)`,
   `resetSync_scoped_clean_release_latencyRefines` proves for arbitrary
   positive `W, S`, lane `j : Fin W`, and any shift `l : Nat`:
   `ScopedLatencyRefines ResetSyncCleanProtocol (xTopObs j) 0 l
   (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false)`.
3. **Clause-wise necessity (sharpness)**: the three protocol clauses are
   independently necessary. Concrete Lean witness streams isolate each clause:
   - `resetSyncNearEdgeOnlyStream j` (all cycles `arstN = .one`, known `din`;
     cycle 0 clean release latches pending resolution; cycle 1 is the pending
     resolution tick with `nearEdge = true`; shift-identical to frozen
     `resetSyncWindowStream` at `n ↦ n + 1`) satisfies the `arstN` and known-`din`
     clauses, violates only `nearEdge = false`, and blocks every `ε < 1`
     claim for any `P` admitting it (`resetSync_scoped_blocks_if_admits_nearEdge_only`)
     and for `ResetSyncProtocolWithoutNearEdge` (`resetSync_drops_nearEdge_counterexample`).
   - `resetSyncArstOnlyStream j` (`nearEdge = false`, known `din` every cycle;
     cycle 0 drives `arstN = .x` with `din j = .one`) satisfies the other two
     clauses, violates `arstN = .one`, taints live lane `j` at cycle 1 via
     `resetSyncLiveFromRel`'s unknown-release `mux4 .x .one .zero`, and blocks
     every `ε < 1` claim.
   - `resetSyncDinOnlyStream j` (`arstN = .one`, `nearEdge = false` every
     cycle; cycle `S + 1` drives `din j = .x`) satisfies the control clauses,
     violates known `din`, taints live lane `j` at cycle `S + 2` when the
     clean-release live register samples it through `xStep`, and blocks every
     `ε < 1` claim.
4. **Concrete witnesses**: clean stream satisfies `P`; frozen
   `resetSyncWindowStream` is rejected by `P` at cycle 2; the
   `nearEdge`-only/`arstN`-only/`din`-only streams are admitted by the
   respective clause-omitted protocols but rejected by their missing clause;
   a `W = 2, S = 2, j = 0` evaluation witness has both `xTopObs` values 0.

The headline `resetSync_scoped_clean_release_and_nearEdge_sharpness` conjoins
positive clean-release recovery with the nearEdge-only clause-necessity
counterexample; the Stage 0 probe's two theorems are retained as companions,
not as the only content.

**Critical observer limitation (non-claim).** Frozen `xTopObs` maps only the
detector verdict `.top` to `1` and known / flag-clear states to `0`. It does
**not** test equality of known `0/1` data values. Under the positive theorem
both sides observe `0`, so the latency shift `l` is arbitrary but
observationally degenerate: no real pipeline latency `S + 1` equality, no
cycle-cost equality, and no known-bit data-value equality is claimed. A
data-value observer (`xDefObs` or a new known-bit observer) is out of scope
and requires a separate Gate 1 RFC.

## Frozen substrate and hashes (measured 2026-12-19, all imported read-only)

| File | SHA-256 | Role |
| --- | --- | --- |
| `SilicaMine/Core/LatencyRefinement.lean` | `32e8de4cac54f204f689f0b2107a1109d21fc081e72745b7d7fda1e9cfed18d0` | frozen `LatencyRefines`, `StreamSpec` |
| `SilicaMine/Core/Circuit.lean` | `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b` | frozen `SeqCircuit` / `run` / `eval` |
| `SilicaMine/Spec/XResetSync.lean` | `da7a574a379b99bf05cf63eb99065db6bf4cffd454ef70f97e5b21b0a7356b39` | frozen #100 boundary, witness stream and theorems |
| `SilicaMine/Spec/XStickyLatency.lean` | `bc098be6a3243cfe08416c7bb70fa926e9e25d96e0a0b3b345b9865d14b7cf2d` | frozen #73 `xTopObs` / `xFreeStreamSpec` |
| `SilicaMine/Spec/StatefulXDetector.lean` | `b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1` | frozen #53 `XState` / `xStep` / `xDet` |
| `SilicaMine/Spec/StatefulXDetectorWidth.lean` | `ceb81a30bab85d3ef6af9f52c498df814da090cfbced21c53258cc16d451455c` | frozen #67 `XStateW` / `xStepW` |
| `SilicaMine/Spec/XFreeRefinement.lean` | `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a` | frozen `FourState` / `mux4` / value layer |
| `SilicaMine/Spec/XOptimismCheck.lean` | `d6456b5f12ea6ad477457dd95264d83d0dccc6c7cc73e31be57c255a6d1c375b` | frozen `Dom` support |
| `SilicaMine/Protocol/SyncFifo.lean` | `009f7b1cec7dca3dfc92dd23706928a6196dd30e61b3a37ac88f7864e15f4562` | frozen `SkidInput4` types |
| 9 boundary modules | see `contract.json#definitions_frozen` | #73/#85/#87/#89/#90/#95/#96/#99/#100 untouched |

Additional frozen boundary modules (`XResetSticky`, `XSramCollision`,
`XSramUninit`, `XPowerRetention`, `XBusArbiter`, `XDftScan`, `XClockGate`),
generated models under `SilicaMine/Spec/Gen/`, and fixed anchors
(`SilicaMine.lean`, `scripts/check_axioms.lean`) are listed with full SHA-256
values in `contract.json`. No frozen file, definition or theorem is edited,
weakened or redefined at Stage 2 or Stage 3; only a new module, one EOF import
line and one `#print axioms` block at G5 are additive.

## Reusable API inputs (L0, frozen — nothing re-proved or redefined)

- `LatencyRefines obs ε l C F := ∀ inp t, |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε`
  — `Core/LatencyRefinement.lean`.
- `SeqCircuit`, `SeqCircuit.run`, `SeqCircuit.eval` — `Core/Circuit.lean`.
- `FourState = {zero, one, x, z}`, `mux4` — `Spec/XFreeRefinement.lean`.
- `XState`, `xStep`, `xDet`, `XStateW`, `xTopObs`, `xFreeStreamSpec` —
  `Spec/StatefulXDetector.lean`, `StatefulXDetectorWidth.lean`,
  `Spec/XStickyLatency.lean`.
- `ResetSyncInput`, `ResetSyncState`, `resetSyncStep`, `resetSyncInit`,
  `resetSyncCircuit`, `resetSyncFreeStreamSpec`, `resetSyncWindowStream`,
  `resetSync_clean_release_known`, `resetSync_release_pipeline_latency`,
  `resetSync_x_sticky_persistence`, `resetSyncWindowStream_x_at_eval`,
  `resetSyncWindowStream_spec_zero`, `resetSync_blocks_latencyRefines` —
  `Spec/XResetSync.lean`.

## New definitions (L1, new module only, frozen at G1)

```lean
def ScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

def UnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

def ResetSyncArstClean {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ∀ t, (inp t).arstN = .one
def ResetSyncNearEdgeClean {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ∀ t, (inp t).nearEdge = false
def ResetSyncDinKnown {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ∀ t j, (inp t).din j = .zero ∨ (inp t).din j = .one

def ResetSyncCleanProtocol {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncNearEdgeClean inp ∧ ResetSyncDinKnown inp

def ResetSyncProtocolWithoutNearEdge {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncDinKnown inp
def ResetSyncProtocolWithoutArst {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncNearEdgeClean inp ∧ ResetSyncDinKnown inp
def ResetSyncProtocolWithoutDin {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncNearEdgeClean inp

def resetSyncCleanStream {W : Nat} : Nat → ResetSyncInput W :=
  fun _ => { arstN := .one, nearEdge := false, din := fun _ => .one }

def resetSyncNearEdgeOnlyStream {W S : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = 1 then
      { arstN := .one, nearEdge := true, din := fun _ => .zero }
    else if n = S + 1 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

def resetSyncArstOnlyStream {W : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = 0 then
      { arstN := .x, nearEdge := false,
        din := fun k => if k = j then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

def resetSyncDinOnlyStream {W S : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = S + 1 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .x else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }
```

### Why this is not the probe's thin wrapper

1. **Interface laws are new mathematical content of the relation**: exact
   conservativity against frozen `LatencyRefines` (`P := UnrestrictedProtocol`
   with proof `inp = inp`), implication, protocol monotonicity and error
   monotonicity. They are not consequences of `resetSync_clean_release_known`.
2. **Clause-wise necessity replaces the confounded window sharpness**: the
   frozen `resetSyncWindowStream` violates both `arstN = .one` at cycle 0 and
   `nearEdge = false` at cycle 2, so the probe sharpness cannot isolate the
   `nearEdge` clause. The new **nearEdge-only** stream drops the reset-assert
   cycle and shifts the window event to the pending resolution tick cycle 1;
   it satisfies all other protocol clauses and is proved shift-identical to the
   frozen window stream (`inp k = window (k + 1)`), so it inherits the taint
   trace without editing frozen files. The `arstN`-only and known-`din`-only
   streams further isolate the other two clauses.
3. **All hypotheses are satisfiable and concretely witnessed**: clean stream,
   nearEdge-only/arstN-only/din-only clause admission/rejection, `W=2,S=2,j=0`
   evaluation witness, and exact rejection of frozen window stream.
4. **Honest scope**: the positive theorem is still a composition of frozen
   clean-release knownness + live-flag lemmas + observer-zero, and the equality
   `l` is observationally degenerate under `xTopObs`; the contract states this
   as a non-claim rather than overclaiming data-value or latency equality.

## Lemma DAG (leaf first)

```
  L0  frozen LatencyRefines / SeqCircuit / FourState / mux4 /
      xTopObs / xFreeStreamSpec / resetSyncCircuit / resetSyncWindowStream /
      resetSync_clean_release_known / resetSync_release_pipeline_latency /
      resetSync_x_sticky_persistence / resetSyncWindowStream_x_at_eval
      (untouched, imported only)
       |
  L1  new definitions:
      ScopedLatencyRefines / UnrestrictedProtocol / clause predicates /
      omission protocols / clean + three witness streams            (new module)
       |
  +-----------------------------+-----------------------------+
  |                             |                             |
  L2  interface laws        L2' positive recovery / probe  L2'' clause witness predicates
      scopedLatencyRefines_     resetSync_scoped_clean_       resetSyncNearEdgeOnlyStream_clauses
      unrestricted_iff          release_latencyRefines        resetSyncArstOnlyStream_clauses
      latencyRefines_to_        resetSync_scoped_blocks_      resetSyncDinOnlyStream_clauses
      scopedLatencyRefines      if_admits_window              resetSyncCleanProtocol_witness
      scopedLatencyRefines_                                 resetSyncCleanProtocol_rejects_window
      mono_protocol
      scopedLatencyRefines_
      mono_error
       |                             |                             |
       |                        L3  helper lemmas (internal):     L3' taint lemmas (internal)
       |                        live flags / spec top-zero /       nearEdge input shift + run shift
       |                        clean-known specialization          arst-only live .x at cycle 1
       |                                                            din-only run-eq-clean up to S+1
       |                                                            + special live .x at cycle S+2
       |                             |                             |
       |                        +----+-----------------------------+
       |                        |
       |                   L4  stream sharpness + protocol counterexamples
       |                       resetSync_scoped_blocks_if_admits_nearEdge_only
       |                       resetSync_drops_nearEdge_counterexample
       |                       resetSync_scoped_blocks_if_admits_arst_only
       |                       resetSync_drops_arst_counterexample
       |                       resetSync_scoped_blocks_if_admits_din_only
       |                       resetSync_drops_din_counterexample
       |                       resetSync_scoped_nonvacuous
       |                        |
       +------------------------+
       |
  L5  HEADLINE: resetSync_scoped_clean_release_and_nearEdge_sharpness
      (= positive clean-release recovery ∧ nearEdge-only protocol failure ∀ ε<1)
       |
  F   falsifier decision node
       |
  L6  audit: vacuity / implementer mutants >=3 (plan 7) + Stage 4 indep >=1 /
      stdlib exact crosscheck + sabotage / axioms in whitelist
       |
  L7  G5 integration: EOF import + #print axioms + verify.sh + registry/index
      (frozen/frozen artifacts untouched; no publication or metadata change)
```

### L2 — interface laws

```lean
theorem scopedLatencyRefines_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    ScopedLatencyRefines (@UnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F

theorem latencyRefines_to_scopedLatencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    ScopedLatencyRefines P obs ε l C F

theorem scopedLatencyRefines_mono_protocol
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hPQ : ∀ inp, P inp → Q inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : ScopedLatencyRefines P obs ε l C F) :
    ScopedLatencyRefines Q obs ε l C F

theorem scopedLatencyRefines_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : ScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    ScopedLatencyRefines P obs ε' l C F
```

Proofs are direct quantifier manipulation: `UnrestrictedProtocol inp` reduces
to `inp = inp`, so the `∀ inp` quantifier is identical to frozen
`LatencyRefines`; implication and monotonicities instantiate the hypothesis at
the same `inp`, `t` and apply `le_trans`.

### L2'/L3 — positive clean-release recovery

`resetSync_scoped_clean_release_latencyRefines` instantiates
`resetSync_clean_release_known` with the three protocol projections to get
`live j` known `.zero ∨ .one`, uses the new-module live-flags lemma
(`underRst = false ∧ muxX = false` at every cycle, re-proved locally from
`resetSyncLiveFromRel`/`resetSyncStep` because the frozen flags helper is
private), and closes `xTopObs` of both circuit and ideal transport to `0` via
`xTopObs_zero_of_known` and a general `xFreeStreamSpec` top-zero lemma. The
positive theorem itself is honestly thin and remains a companion; its
hypotheses are satisfied by `resetSyncCleanStream`.

### L3'/L4 — clause-wise necessity proofs (feasibility checked in scratch)

- **nearEdge-only**: prove the input identity
  `resetSyncNearEdgeOnlyStream j n = resetSyncWindowStream j (n + 1)` (all
  branches match because only the cycle-0 assert is dropped; with `NeZero S`
  the shifted special cycle `S + 2` aligns with `n = S + 1`). Prove the run
  identity by induction: base `init = run_window 1` (reset step from init
  yields init state), step uses the input identity and `run_succ`. Then at
  evaluation cycle `S + 2 + l` the nearEdge-only circuit state equals the
  frozen window state at `S + 3 + l`, whose live target register is `.x` by
  frozen `resetSyncWindowStream_x_at_eval`; `xTopObs` is `1` by
  `xTopObs_reg_x_eq_one`, ideal is `0`, so `ε < 1` fails. Its clause theorem
  follows by unfolding the stream; it violates only `nearEdge = false` at
  cycle 1 and satisfies `arstN = .one` and known `din`.
- **arstN-only**: at cycle 0 `resetSyncStep resetSyncInit inp0` enters the
  unknown-`arstN` branch (`arstN = .x`), sets live from rel `.x` via
  `resetSyncLiveFromRel`; with `din j = .one` the merge
  `mux4 .x .one .zero = .x` puts `.x` in live lane `j` at run 1. Frozen
  `reset_x_sticky_persistence` carries `.x` to `1 + l`; `xTopObs = 1`, ideal
  0, so `ε < 1` fails. `nearEdge = false` and known `din` hold every cycle.
- **known-din-only**: all control inputs are clean (`arstN = .one`,
  `nearEdge = false`). Show `released = true` at every `n ≥ 1` by induction
  and invoke frozen `resetSync_release_pipeline_latency` to get
  `sync (lastStage S) = .one` at run `S + 1` (the theorem needs only `arstN`
  and `nearEdge` clauses, no `din` assumption). The stream agrees with the
  all-zero clean stream for indices `0..S`, so up to run `S + 1` the runs agree;
  frozen `resetSync_clean_release_known` on that clean stream gives live lane
  `j` known at run `S + 1`. At input `S + 1` the live register samples
  `din j = .x` through `xStep` (old register known ≠ `.x`) while
  `s.sync last = .one`, so run `S + 2` has live `.x`; frozen sticky persistence
  carries it to `S + 2 + l`, giving gap 1 and rejection for every `ε < 1`.
  `arstN = .one` and `nearEdge = false` hold every cycle.

All three failure proofs choose evaluation time `t = 1` (arstN-only) or
`t = S + 2` (nearEdge-only, din-only) and use a general
`resetSyncFreeStreamSpec_xTopObs_zero` helper (proved by case analysis on
`din` and `d` as in the Stage 0 probe) for the ideal observation `0`.

### L4 — vacuity and protocol witnesses

```lean
theorem resetSyncCleanProtocol_witness (W : Nat) :
    ResetSyncCleanProtocol (W := W) (resetSyncCleanStream (W := W))

theorem resetSyncCleanProtocol_rejects_window (W : Nat) (j : Fin W) :
    ¬ ResetSyncCleanProtocol (W := W)
      (resetSyncWindowStream (W := W) (S := 2) j)

theorem resetSync_scoped_nonvacuous :
    ResetSyncCleanProtocol (W := 2) (resetSyncCleanStream (W := 2)) ∧
      xTopObs (0 : Fin 2)
        ((resetSyncCircuit 2 2).eval (resetSyncCleanStream (W := 2)) 5) = 0 ∧
      xTopObs (0 : Fin 2)
        (resetSyncFreeStreamSpec (0 : Fin 2) false
          (resetSyncCleanStream (W := 2)) 5) = 0 ∧
      ResetSyncProtocolWithoutNearEdge (W := 2)
        (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) ∧
      ¬ ResetSyncNearEdgeClean
        (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2))
```

### L5 — headline

```lean
theorem resetSync_scoped_clean_release_and_nearEdge_sharpness
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    ScopedLatencyRefines (ResetSyncCleanProtocol (W := W)) (xTopObs j) 0 l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ ScopedLatencyRefines
            (ResetSyncProtocolWithoutNearEdge (W := W))
            (xTopObs j) ε l (resetSyncCircuit W S)
            (resetSyncFreeStreamSpec j false))
```

Proved by `⟨resetSync_scoped_clean_release_latencyRefines W S j l,
fun ε hε => (resetSync_drops_nearEdge_counterexample W S j l hε).2⟩`.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/scoped-reset-sync/sketches/Skeleton.lean`
  exit 0 under `set_option autoImplicit false` with only expected `sorry`
  warnings; contract lint clean; no production/frozen file edited at Stage 2.
  Scratch feasibility file outside the repo typechecked all three clause
  failure arguments (exit 0).
- **G3**: `lake build SilicaMine.Spec.ScopedLatencyRefines` exit 0; zero
  `sorry`/`admit`/custom axioms; only additive new module plus fixed anchors
  (`SilicaMine.lean` import line, `scripts/check_axioms.lean` `#print axioms`
  block at G5). Frozen module SHA-256 anchors must be unchanged.
- **G4**: `audit/vacuity.lean` compiles with the concrete clean/window/
  nearEdge-only/arstN-only/din-only witnesses and `W=2,S=2,j=0` evaluation;
  implementer mutants plan 7 (protocol nearEdge/arstN/din clause removal,
  sharpness weakening, observer data-value substitution, nearEdge event
  cleared, positive theorem clause dropping) all killed, plus ≥1 Stage 4
  reviewer-authored `indep_*.lean` (`--require-independent-mutants 1`);
  `scripts/crosscheck/scoped-reset-sync.py` (Python stdlib only, exact
  `Fraction` arithmetic) re-implements the finite four-state transition for
  small `W,S`, verifies clean/window/nearEdge-only/arstN-only/din-only streams,
  protocol admission/rejection, interface monotonicity samples, and sabotage
  detection, ending with `{"task_id": "scoped-reset-sync", "pass": true}`;
  axioms within `[propext, Classical.choice, Quot.sound]`.
- **Faithfulness**: independent reverse translation must confirm the contract
  is not wrapper-only (interface laws + clause-wise necessity witnesses),
  frozen definitions untouched, `xTopObs` not overstated as data-value or real
  latency equality, and nearEdge-only truly isolates only the `nearEdge` clause.
- **G5**: `bash scripts/verify.sh` exit 0; ledger/index/claims updates as
  appropriate without touching artifact-v1.6/Zenodo/alphaXiv metadata or the
  unrelated dirty files.

## Falsifier decision node (between L4 and audit)

| Trigger | Decision |
| --- | --- |
| **F1** — contract/headline reduces to the probe's two theorems without interface laws and clause-wise necessity witnesses | **Kill** / demote to engineering note. |
| **F2** — needs frozen-file/module/theorem/generated edit, new observer or known-bit data-value equality / real latency equality | **Stop and escalate**; scope violation. |
| **F3** — nearEdge-only/arstN-only/din-only witnesses cannot close within the frozen model | **Stop and report**; never freeze a wrapper or edit frozen files. |
| **F4** — missing concrete vacuity witnesses, mutant kill failure, crosscheck/sabotage failure, or axiom outside whitelist | **Kill/fix**. |
| **F5** — live re-check finds a mechanized protocol-scoped clean-release recovery + clause-necessity artifact | **Abort as DUPLICATE** and retract novelty claim. |
| **F6** — overstatement of `xTopObs` data-value equality, real pipeline latency, analog physics, full Verilog X semantics, or unapproved publication/metadata change | **Revise/kill**. |
| None fires | Proceed L6 → L7. |

## Honest scope

An additive `ScopedLatencyRefines` relation and conservativity/monotonicity
laws over the frozen reset-synchronizer boundary; one positive clean-release
recovery theorem for all `W, S, j, l`; three clause-wise necessity witness
families (`nearEdge`-only, `arstN`-only, known-`din`-only) plus the probe's
window sharpness companion; concrete vacuity/negative witnesses. No new
mathematics beyond the relation laws and clause isolation, no full Verilog X
semantics, no analog reset recovery/removal slack/MTBF physics, no real
pipeline latency/cost equality, no data-value observer, no frozen-file edit,
no new pin/Yosys run, and no external publication or artifact-v1.6/Zenodo/
alphaXiv metadata change without explicit user approval.
