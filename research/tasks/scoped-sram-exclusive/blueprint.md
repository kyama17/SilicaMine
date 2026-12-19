# Blueprint — `scoped-sram-exclusive` (issue #113, Scoped Recovery A2: SRAM R/W-exclusive + known-write-data positive latency recovery)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #87 (`XSramCollision`),
#89 (`XSramUninit`), #73 (`XStickyLatency`), #27 (`LatencyRefinement`) and
#14/#53 (`XFreeRefinement` / `StatefulXDetector`); no mathematical novelty
claimed. The frozen signatures in
`research/tasks/scoped-sram-exclusive/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 under `set_option autoImplicit false` (`sorry` warnings
only; no proof term is frozen at Stage 2). New additive module (Stage 3):
`SilicaMine/Spec/ScopedSramExclusive.lean` with module name
`SilicaMine.Spec.ScopedSramExclusive` and namespace
`SilicaMine.Spec.ScopedSramExclusive`.

## Public claim

On the **already-frozen** #87 sparse four-state initialized SRAM boundary
`memCircuit` with the frozen `.top`-only observer `xTopObs` and the frozen
X-free ideal `memFreeStreamSpec`, add in a new uniquely named module only a
protocol-scoped latency-refinement relation `SramScopedLatencyRefines` and prove:

1. **Interface laws.** `SramScopedLatencyRefines` is conservative over frozen
   `LatencyRefines` (`SramUnrestrictedProtocol` gives exact iff), every frozen
   `LatencyRefines` claim transports to every scoped protocol, error bounds are
   monotone, and protocol monotonicity holds in the correct **contravariant**
   orientation (`Q ⊆ P` implies `Scoped P → Scoped Q`). The reversed orientation
   from #112's erratum is forbidden and is refuted by a kernel-checked
   counterexample using the positive exclusive-known protocol and #87's
   unrestricted negative theorem at `ε = 0 < 1`.
2. **Positive multi-cycle recovery.** Under
   `SramExclusiveKnownProtocol inp := (∀ t, ¬ (we = .one ∧ re = .one ∧
   raddr = waddr)) ∧ (∀ t, din = .zero ∨ din = .one)`, every cell of
   `memCircuit.run` at every cycle stays known (`.zero` or `.one`) with
   `underRst = false` and `muxX = false` (`mem_scoped_exclusive_run_invariant`);
   hence for every `D` with `[NeZero D]`, cell `a : Fin D` and shift `l : Nat`,
   `SramScopedLatencyRefines SramExclusiveKnownProtocol (xTopObs a) 0 l
   (memCircuit D) (memFreeStreamSpec a false)`.
3. **Clause-wise necessity of both clauses.** Splitting the protocol into
   `SramExclusive` and `SramDinKnown` with omission protocols
   `SramProtocolWithoutExclusivity := SramDinKnown` and
   `SramProtocolWithoutKnownDin := SramExclusive`:
   - exclusivity: #87 `memCollisionStream a` satisfies `SramDinKnown` everywhere
     and violates only exclusivity at cycle 0 (`we = .one`, `re = .one`,
     `raddr = waddr`); it blocks every sub-unity scoped claim at stream and
     protocol level;
   - known write data: `memUnknownDinStream a` (cycle 0 non-colliding write
     `{waddr := a, raddr := a, we := .one, re := .zero, din := .x}`, then
     read-only known `.one`) satisfies exclusivity everywhere and violates only
     known-din at cycle 0; by `memStep_preserves_x` the target cell stays `.x`
     at every `1 + l`, blocking every sub-unity scoped claim at stream and
     protocol level.
4. **Witnesses and boundary separation.** Concrete write-only known stream
   `memExclusiveKnownStream a` satisfies the protocol; both negative streams are
   rejected by it; layer-specific `D = 2, a = 0` non-vacuity witness is frozen;
   the frozen `xTopObs` limitation is witnessed concretely by `.cst false` vs
   `.cst true` disagreement with both `xTopObs = 0`; and #89's
   `memUninitCircuit` is not recovered under the same protocol (`memUninitStream
   a` satisfies the protocol but untouched cells stay `.x` at `ε = 0`), keeping
   the uninitialized boundary distinct.

The headline theorem is
`mem_scoped_exclusive_recovery_and_clause_necessity`: it pairs positive
zero-error recovery with **both** protocol-level clause-necessity
counterexamples (all `ε < 1`). The Stage 0 probe's
`mem_scoped_blocks_if_admits_collision` alone is a mechanical `P`-generalization
of #87's negative theorem and is **not** the sole headline.

## Cross-task namespace resolution (#112 hazard)

#112 (`scoped-reset-sync`) has an unmerged worktree module
`SilicaMine/Spec/ScopedLatencyRefines.lean` and a relation declaration in
`SilicaMine.Spec` named `ScopedLatencyRefines`. This task never edits or
imports #112's files/worktree and uses:

| Item | #113 choice |
| --- | --- |
| Module path | `SilicaMine/Spec/ScopedSramExclusive.lean` |
| Module name | `SilicaMine.Spec.ScopedSramExclusive` |
| Namespace | `SilicaMine.Spec.ScopedSramExclusive` (skeleton: `...Skeleton`) |
| Relation | `SilicaMine.Spec.ScopedSramExclusive.SramScopedLatencyRefines` |
| Protocol predicates | `SramUnrestrictedProtocol`, `SramExclusive`, `SramDinKnown`, `SramExclusiveKnownProtocol`, `SramProtocolWithoutExclusivity`, `SramProtocolWithoutKnownDin` |
| Name prefixes | `sramScoped_*`, `mem_scoped_*`, `memUnknownDinStream_*`, `memCollisionStream_*`, `sramExclusiveKnownProtocol_*` |

No short or fully qualified declaration name equals #112's
`SilicaMine.Spec.ScopedLatencyRefines`. Both modules can later be imported in
`SilicaMine.lean` sequentially with one import line each, no duplicate global
declarations; `scripts/check_axioms.lean` appends one `#print axioms` block.

## #112 erratum: correct contravariant protocol monotonicity

#112's `ScopedLatencyRefines_mono_protocol` had the direction reversed
(`P → Q` with `Scoped P → Scoped Q` is false). This task freezes:

```lean
theorem sramScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) :
    SramScopedLatencyRefines Q obs ε l C F
```

Equivalently, `P ⊆ Q` yields `Scoped Q → Scoped P`. The reversed statement
`(∀ inp, P inp → Q inp) → Scoped P → Scoped Q` is never stated positively.
A kernel regression witness refutes it at `P := SramExclusiveKnownProtocol`,
`Q := SramUnrestrictedProtocol`, `ε = 0 < 1`:

```lean
theorem mem_scoped_reversed_protocol_orientation_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (∀ inp : Nat → SRAMInput D,
        SramExclusiveKnownProtocol inp → SramUnrestrictedProtocol inp) ∧
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) ∧
    ¬ SramScopedLatencyRefines (@SramUnrestrictedProtocol (SRAMInput D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false)
```

The left scoped claim uses positive recovery; the right negated claim follows
from `sramScoped_unrestricted_iff` and #87
`memCollision_blocks_latencyRefines` at `ε = 0 < 1`. Sharpness consistency
across protocol inclusion is frozen for both bad witnesses
(`mem_scoped_blocks_mono_wider_protocol` and `_unknown_din`).

## Frozen substrate and hash anchors

New module imports (all frozen, read-only, never edited/redefined):
`SilicaMine.Spec.XSramCollision` (`SRAMInput`, `memStep`, `memCircuit`,
`sramToSkidInput`, `memFreeStreamSpec`, `memCollisionStream`,
`memCollisionStream_reg_x_at_eval`, `memCollisionStream_spec_zero`,
`memStep_preserves_x`, `memCollision_blocks_latencyRefines`), transitively
`XStickyLatency` (`xTopObs`, `xFreeStreamSpec`, `xTopObs_reg_x_eq_one`),
`XFreeRefinement` (`FourState`), `StatefulXDetector*` (`xStep`, `xDet`),
`Core.LatencyRefinement` (`LatencyRefines`, `StreamSpec`), `Core.Circuit`
(`SeqCircuit`), and `SilicaMine.Spec.XSramUninit` (`memUninitCircuit`,
`memUninitStream`, `memUninitStream_uninit_at_eval`,
`memUninitStream_spec_zero`) for the #89 separation witness.

Full measured SHA-256 anchors are in `contract.json#definitions_frozen`
(2026-12-19, verified unchanged at Stage 2):

| File | SHA-256 (prefix) | Role |
| --- | --- | --- |
| `Core/LatencyRefinement.lean` | `32e8de4c…` | frozen `LatencyRefines` |
| `Core/Circuit.lean` | `05160f8a…` | frozen `SeqCircuit` |
| `Spec/XSramCollision.lean` | `c463da53…` | frozen #87 SRAM collision boundary |
| `Spec/XSramUninit.lean` | `2895a3b7…` | frozen #89 uninitialized boundary |
| `Spec/XStickyLatency.lean` | `bc098be6…` | frozen #73 observer/ideal |
| `Spec/StatefulXDetector.lean` | `b596f06c…` | frozen #53 `xStep`/`xDet` |
| `Spec/StatefulXDetectorWidth.lean` | `ceb81a30…` | frozen #67 width lift |
| `Spec/XFreeRefinement.lean` | `a1667ac4…` | frozen #14 value layer |
| `SilicaMine.lean` | `89c100e6…` | fixed anchor (Stage 3/G5 one import line) |
| `scripts/check_axioms.lean` | `8972fff3…` | fixed anchor (Stage 3/G5 block) |

All 9 boundary modules, generated models under `SilicaMine/Spec/Gen/`, and
#112/#114 worktrees/files remain untouched. The new module file is created only
in Stage 3 (`definitions_frozen` records `sha256: null`).

## New definitions (L1, new module only, frozen at G1)

```lean
def SramScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

def SramUnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

def SramExclusive {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  ∀ t, ¬ ((inp t).we = .one ∧ (inp t).re = .one ∧
    (inp t).raddr = (inp t).waddr)

def SramDinKnown {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  ∀ t, (inp t).din = .zero ∨ (inp t).din = .one

def SramExclusiveKnownProtocol {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp ∧ SramDinKnown inp

def SramProtocolWithoutExclusivity {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  SramDinKnown inp

def SramProtocolWithoutKnownDin {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp

def memExclusiveKnownStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .one, re := .zero, din := .one }

def memUnknownDinStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun n => if n = 0 then
    { waddr := a, raddr := a, we := .one, re := .zero, din := .x }
  else
    { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

def memReadOnlyKnownStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .zero, re := .one, din := .one }
```

## Why this is not a thin wrapper or a #89 re-skin

1. **Positive theorem is multi-cycle, not 1-step `simp`.** It requires the
   all-known/flags invariant `mem_scoped_exclusive_run_invariant` over
   `memCircuit.run` for all cycles, using `Function.update` address case splits
   in `memStep` and both protocol clauses (no same-address collision and known
   `din`). The Stage 0 experiment already showed this cannot close by direct
   unfolding.
2. **Interface is conservative and direction-correct.** Exact conservativity with
   `LatencyRefines`, transport, error monotonicity, and contravariant protocol
   monotonicity are frozen; the reversed #112 direction is refuted, not asserted.
3. **Both clauses are independently necessary.** Each omission protocol has a
   witness satisfying the other clause and violating only the omitted clause,
   stream-level sharpness, and a protocol-level `∀ ε < 1` counterexample. The
   known-din-only witness is new (cycle-0 non-colliding unknown write with
   persistence, not a collision stream), so sharpness is not merely #87
   restated.
4. **Observer and #89 boundaries are explicit.** A concrete mismatch witness
   shows known-bit data values differ (`.cst false` vs `.cst true`) under the
   protocol while `xTopObs` sees only `.top` (both 0), so value equality is
   false and not claimed; `l` is observationally degenerate. #89's uninitialized
   circuit satisfies the same protocol but is not recovered at `ε = 0`, so it is
   not a re-skin.

## Lemma DAG (leaf first)

```
  L0  frozen LatencyRefines / SeqCircuit / FourState / xStep / xDet /
      xTopObs / xFreeStreamSpec / memStep / memCircuit / memFreeStreamSpec /
      memCollisionStream / memStep_preserves_x / memUninitCircuit /
      memUninitStream  (imports only, never edited)
       |
  L1  new definitions: SramScopedLatencyRefines / SramUnrestrictedProtocol /
      SramExclusive / SramDinKnown / SramExclusiveKnownProtocol /
      SramProtocolWithoutExclusivity / SramProtocolWithoutKnownDin /
      memExclusiveKnownStream / memUnknownDinStream / memReadOnlyKnownStream
       |
  +----+--------------------------+---------------------------+-------------------------+
  |                               |                           |                         |
  L2  interface laws              L3  positive invariant      L4  clause isolation      L5  witnesses
      sramScoped_unrestricted_iff     mem_scoped_exclusive_       memCollisionStream_       sramExclusiveKnown-
      sramScoped_of_latencyRefines    run_invariant               clauses                   Protocol_witness
      sramScoped_mono_protocol_       mem_scoped_exclusive_       memUnknownDinStream_      rejects_collision
        contravariant                 latencyRefines              reg_x_at_eval             rejects_unknown_din
      sramScoped_mono_error         (address case split,       memUnknownDinStream_      mem_scoped_nonvacuous
      mem_scoped_reversed_          Function.update)            spec_zero                 mem_scoped_observer_
        protocol_orientation_                                  stream sharpness            value_mismatch
        counterexample                                         (collision / unknown-din)   mem_scoped_uninit_
                                                               protocol counterexamples    circuit_not_recovered
                                                               (both omissions, ε<1)
                                                               inclusion consistency
       |                               |                           |                         |
       +-------------------------------+---------------------------+-------------------------+
                                       |
  L6  HEADLINE: mem_scoped_exclusive_recovery_and_clause_necessity
      (positive recovery + both protocol-level clause counterexamples)
                                       |
                                       F  falsifier decision node
                                       |
  L7  Stage 3 implementation + audit: vacuity / implementer mutants >=7 +
      reviewer independent >=1 / stdlib crosscheck + sabotage / axioms /
      G5 integration (SilicaMine.lean import line, check_axioms.lean block)
```

### L2 — interface laws and orientation regression

```lean
theorem sramScoped_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    SramScopedLatencyRefines (@SramUnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F

theorem sramScoped_of_latencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    SramScopedLatencyRefines P obs ε l C F

theorem sramScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) :
    SramScopedLatencyRefines Q obs ε l C F

theorem sramScoped_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    SramScopedLatencyRefines P obs ε' l C F
```

Proofs are direct quantifier manipulation; closed feasibility in scratch Lean.

### L3 — positive multi-cycle invariant and recovery

```lean
theorem mem_scoped_exclusive_run_invariant
    (D : Nat) (inp : Nat → SRAMInput D)
    (hP : SramExclusiveKnownProtocol inp) :
    ∀ n : Nat,
      (∀ k : Fin D,
        (((memCircuit D).run inp n) k).reg = .zero ∨
          (((memCircuit D).run inp n) k).reg = .one) ∧
      (∀ k : Fin D,
        (((memCircuit D).run inp n) k).underRst = false ∧
          (((memCircuit D).run inp n) k).muxX = false)

theorem mem_scoped_exclusive_latencyRefines
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
      (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false)
```

Stage 3 proof plan: induction over `n` for the invariant; base case all-zero
known cells with false flags. Step case: split on `i.we = .one`. If no write,
state is unchanged. If write, from `hno` derive `¬(i.re = .one ∧ i.raddr =
i.waddr)`; rewrite `memStep` to `Function.update s i.waddr (xStep (s i.waddr)
{inValid := .one, inData := i.din, outReady := i.re})`; address case split
`k = i.waddr` vs `k ≠ i.waddr`: target's knownness from `hdin` and `xStep`
(flags false), neighbors preserved by `Function.update_of_ne`; non-target
knownness and flags preserved. In the positive theorem, instantiate the
invariant at `t + l`, convert `eval` to `run` output, call the `xTopObs`
known-zero lemma (`xTopObs = 0` when reg is `.zero` or `.one` and flags false),
and use the ideal's zero observation (`memFreeStreamSpec` maps known converted
`inData` to known, so `xTopObs = 0`). Scratch check passed exit 0.

### L4 — clause-wise necessity and sharpness (both clauses)

Isolation theorems:

```lean
theorem memCollisionStream_clauses {D : Nat} (a : Fin D) :
    SramDinKnown (memCollisionStream a) ∧
    ¬ SramExclusive (memCollisionStream a) ∧
    (memCollisionStream a 0).we = .one ∧
    (memCollisionStream a 0).re = .one ∧
    (memCollisionStream a 0).raddr = (memCollisionStream a 0).waddr

theorem memUnknownDinStream_clauses {D : Nat} (a : Fin D) :
    SramExclusive (memUnknownDinStream a) ∧
    ¬ SramDinKnown (memUnknownDinStream a) ∧
    (memUnknownDinStream a 0).din = .x
```

Known-din persistence/spec leaves:

```lean
theorem memUnknownDinStream_reg_x_at_eval
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (((memCircuit D).eval (memUnknownDinStream a) (1 + l)) a).reg = .x

theorem memUnknownDinStream_spec_zero {D : Nat} (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memUnknownDinStream a) 1) = 0
```

Stream-level sharpness:

```lean
theorem mem_scoped_blocks_if_admits_collision
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memCollisionStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false)

theorem mem_scoped_blocks_if_admits_unknown_din
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memUnknownDinStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false)
```

Protocol-level counterexamples:

```lean
theorem mem_scoped_drops_exclusivity_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    SramProtocolWithoutExclusivity (memCollisionStream a) ∧
    ¬ SramScopedLatencyRefines (SramProtocolWithoutExclusivity (D := D))
        (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)

theorem mem_scoped_drops_known_din_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    SramProtocolWithoutKnownDin (memUnknownDinStream a) ∧
    ¬ SramScopedLatencyRefines (SramProtocolWithoutKnownDin (D := D))
        (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)
```

Inclusion-consistency theorems `mem_scoped_blocks_mono_wider_protocol` and
`mem_scoped_blocks_mono_wider_protocol_unknown_din` show sharpness is monotone
under widening `P ⊆ Q`.

### L5 — vacuity, negative, observer-limitation and #89 separation

- `sramExclusiveKnownProtocol_witness`: concrete write-only known stream
  `memExclusiveKnownStream a` satisfies the protocol.
- `sramExclusiveKnownProtocol_rejects_collision` and
  `sramExclusiveKnownProtocol_rejects_unknown_din`: both negative streams fail
  the protocol.
- `mem_scoped_nonvacuous`: `D = 2, a = 0` clean positive evaluation has both
  `xTopObs` 0 at cycle 5; clause-omission protocols admit their witnesses while
  the omitted clause is violated.
- `mem_scoped_observer_value_mismatch`: under the protocol on
  `memReadOnlyKnownStream (0 : Fin 2)`, circuit `xDet = .cst false` and ideal
  `xDet = .cst true` while both `xTopObs = 0`. This witnesses the observer
  limitation: positive recovery does not prove known 0/1 data equality, and `l`
  is observationally degenerate (both observations 0).
- `mem_scoped_uninit_circuit_not_recovered`: #89 `memUninitStream a` satisfies
  `SramExclusiveKnownProtocol`, but `memUninitCircuit` is not recovered at
  `ε = 0` for any `l` because untouched cells remain `.x`; the uninitialized
  boundary is distinct and not re-skinned.

### L6 — headline

```lean
theorem mem_scoped_exclusive_recovery_and_clause_necessity
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines (SramProtocolWithoutExclusivity (D := D))
          (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines (SramProtocolWithoutKnownDin (D := D))
          (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false))
```

Proof: first conjunct is `mem_scoped_exclusive_latencyRefines`; second and
third are the `.2` projections of the two protocol-level counterexample
theorems at the given `ε, hε`.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/scoped-sram-exclusive/sketches/Skeleton.lean`
  exit 0 under `set_option autoImplicit false` with only expected `sorry`
  warnings; contract lint clean; no production file edited at Stage 2. Scratch
  Lean (outside repo) typechecks all 24 theorem statements with closed proofs
  for all supporting lemmas and the positive invariant/recovery, exit 0.
- **G3**: `lake build SilicaMine.Spec.ScopedSramExclusive` exit 0; zero
  `sorry`/`admit`/custom axioms; only additive new module plus fixed anchors
  (`SilicaMine.lean` import line, `scripts/check_axioms.lean` `#print axioms`
  block at G5). No frozen file or #112/#114 file/worktree touched.
- **G4**: `audit/vacuity.lean` compiles with concrete witnesses listed above;
  implementer mutants planned 7 (drop exclusivity clause, drop known-din
  clause, ignore collision `re=.one`/`raddr=waddr`, collision taints to known,
  sharpness/`ε` weakening, observer data-value substitution, reversed protocol
  monotonicity direction) all killed; Stage 4 reviewer authors ≥1
  `indep_*.lean` mutant from contract only (`--require-independent-mutants 1`);
  stdlib-only exact crosscheck `scripts/crosscheck/scoped-sram-exclusive.py`
  re-implements finite four-state `memStep`/`memCircuit`/ideal for `D ∈ {2,3}`,
  checks P membership/negation, multi-cycle invariant, taint/persistence,
  both clause counterexamples, interface laws and contravariant orientation,
  reversed-orientation refutation at `ε = 0 < 1`, sharpness inclusion
  consistency, observer mismatch, #89 separation, and sabotage variants, with
  `Checker.finish()` JSON passing; axioms within
  `[propext, Classical.choice, Quot.sound]`.
- **Faithfulness**: independent reverse translation confirms the headline is
  not just the probe's two theorems, interface laws and both clause witnesses
  are real, `xTopObs` is not described as known-value equality or real
  SRAM/read-data timing, the reversed protocol monotonicity orientation is
  absent, and #89 boundary remains distinct.
- **G5**: `bash scripts/verify.sh` exit 0; registry/index/claims/ledger updates
  as appropriate without touching artifact-v1.6/Zenodo/alphaXiv metadata;
  no external publication.

## Falsifier decision node (between L5/L6 and audit)

| Trigger | Decision |
| --- | --- |
| **F1** — contract/result reduces to probe's two theorems; interface laws or both clause witnesses absent/trivial | **Kill** / demote to engineering note. |
| **F2** — needs frozen-file edit, new observer / known-bit value equality / real SRAM timing claim, or #112/#114 edit | **Stop and escalate**; scope violation. |
| **F3** — known-din witness, reversed-orientation refutation, or #89 separation cannot close | **Stop and report** for KILL/narrow; never invent wrapper contract. |
| **F4** — missing vacuity/negative/observer-mismatch witnesses, mutant kill failure, crosscheck/sabotage failure, or axiom outside whitelist | **Kill/fix**. |
| **F5** — live re-check finds mechanized duplicate SRAM protocol-scoped recovery + clause necessity | **Abort as DUPLICATE** and retract novelty claim. |
| **F6** — overclaim of `xTopObs` data-value equality (false under P), real latency/physics, full Verilog semantics, reversed monotonicity, #89 re-skin, or unapproved publication/metadata change | **Revise/kill**. |
| None fires | Proceed to Stage 3 implementation/audit → G5. |

## Honest scope

One new additive module `SilicaMine/Spec/ScopedSramExclusive.lean` over the
already-frozen #87 sparse SRAM sparse array model and #89 uninitialized
boundary, with an additive uniquely named protocol-scoped refinement relation,
its interface laws in the correct contravariant orientation, positive
multi-cycle zero-error recovery under the exclusive-known protocol, and
protocol-level necessity of both clauses. No mathematical novelty
(REFORMALIZATION / artifact-library extension). No full Verilog X semantics,
no new observer/known-bit value equality, no analog SRAM physics/timing/read
data path, no new pin/Yosys re-run, no new cost/latency parameter claim, and no
external publication or artifact-v1.6/Zenodo/alphaXiv metadata change without
explicit user approval. #112/#114 files/worktrees are untouched.
