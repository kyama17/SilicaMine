# Blueprint — `scoped-power-retained` (issue #114, Scoped Recovery A3: power-retention retained-only protocol positive latency recovery)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #90 (`XPowerRetention`),
#85 (`XResetSticky`), #73 (`XStickyLatency`), #27 (`LatencyRefinement`) and
#14/#53 (`XFreeRefinement` / `StatefulXDetector`); no mathematical novelty
claimed. The frozen signatures in
`research/tasks/scoped-power-retained/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 under `set_option autoImplicit false` (`sorry` warnings
only; no proof term is frozen at Stage 2). New additive module (Stage 3):
`SilicaMine/Spec/ScopedPowerRetained.lean` with module name
`SilicaMine.Spec.ScopedPowerRetained` and nested namespace
`SilicaMine.Spec.ScopedPowerRetained`.

## Public claim

On the **already-frozen** #90 multi-phase `save -> off -> restore` power-domain
boundary `powerCircuit` with the frozen `.top`-only observer `xTopObs` and the
frozen X-free ideal `powerFreeStreamSpec`, add in a new uniquely named module
only a protocol-scoped latency-refinement relation `PowerScopedLatencyRefines`
and prove:

1. **Interface laws.** `PowerScopedLatencyRefines` is conservative over frozen
   `LatencyRefines` (`PowerUnrestrictedProtocol` gives exact iff), every frozen
   `LatencyRefines` claim transports to every scoped protocol, error bounds are
   monotone, and protocol monotonicity holds in the correct **contravariant**
   orientation (`Q ⊆ P` implies `Scoped P → Scoped Q`). The reversed orientation
   from #112's erratum is forbidden and is refuted by a kernel-checked
   counterexample using the positive retained protocol and the wider known-din-
   only protocol at `ε = 0 < 1`.
2. **Positive multi-cycle recovery.** Under
   `PowerRetainedReadProtocol j inp := PowerDinKnown inp ∧
   PowerSaveKeeps j inp`, where `PowerDinKnown inp := ∀ t k, din k = .zero ∨
   din k = .one` and `PowerSaveKeeps j inp := ∀ t, cmd = .save → keep j = true`,
   the new invariant
   `PowerTargetInv j s` (target live known/flags-clear, target shadow known,
   `shadowValid = true → retMask j = true`, `mode = save → shadowValid = true`)
   holds along every `powerCircuit.run` cycle
   (`powerScoped_retained_run_invariant`) and is preserved across all 16
   mode × command branches consuming both protocol clauses. Hence for every
   `W` with `[NeZero W]`, target cell `j : Fin W` and shift `l : Nat`,
   `PowerScopedLatencyRefines (PowerRetainedReadProtocol j) (xTopObs j) 0 l
   (powerCircuit W) (powerFreeStreamSpec j false)`.
   The target live cell remains known and flag-clear across active/save/off/
   restore without any hidden pre-off save assumption: keep-on-save sets
   `shadowValid = true` and `retMask j = true`.
3. **Clause-wise necessity of both clauses.** Splitting the protocol into
   `PowerDinKnown` and `PowerSaveKeeps j` with omission protocols
   `PowerProtocolWithoutKeep := PowerDinKnown` and
   `PowerProtocolWithoutKnownDin j := PowerSaveKeeps j` (plus the `j`-indexed
   alias `PowerKnownDinOnlyProtocol j` of `PowerProtocolWithoutKeep`):
   - keep clause: #90 `powerLostStream j` satisfies `PowerDinKnown` everywhere
     and violates only the keep clause at cycle 1 (`cmd = .save`,
     `keep j = false`); it blocks every sub-unity scoped claim at stream and
     protocol level;
   - known-din clause: the new `powerUnknownDinStream j` (cycle 0 active run
     with target `din j = .x` and other cells `.one`, all later cycles
     all-known active runs, so keep is vacuously satisfied because no `save`
     occurs) violates only known data at cycle 0; by #90
     `power_x_sticky_persistence` the target cell stays `.x` at every `1 + l`,
     blocking every sub-unity scoped claim at stream and protocol level.
4. **Witnesses and boundary separation.** Concrete all-known active-run stream
   `powerActiveKnownStream W` satisfies the protocol; both negative streams are
   rejected by it; concrete `W = 2, j = 0` multi-phase `save -> off -> restore`
   non-vacuity witness (`powerRetainedTargetStream`, target retained known
   `.one`, neighbor lost `.x`, mode restore at eval cycle 4) is frozen; the
   frozen `xTopObs` limitation is witnessed concretely by `.cst false` vs
   `.cst true` disagreement with both `xTopObs = 0`; and #85's
   `xResetInitCircuit` is not recovered under the same all-known active power
   stream (`power_scoped_reset_sticky_separation`), keeping the reset-origin
   boundary distinct.

The headline theorem is
`power_scoped_retained_recovery_and_clause_necessity`: it pairs positive
zero-error recovery with **both** protocol-level clause-necessity
counterexamples (all `ε < 1`). The Stage 0 probe's two theorems
(`power_scoped_retained_latencyRefines` and
`power_scoped_blocks_if_admits_lost`) are leaves/companions and are **not**
the sole headline.

## Cross-task namespace resolution (#112 / #113 hazard)

#112 (`scoped-reset-sync`) has an unmerged worktree module
`SilicaMine/Spec/ScopedLatencyRefines.lean` and a relation declaration in
`SilicaMine.Spec` named `ScopedLatencyRefines`. #113 has the merged module
`SilicaMine/Spec/ScopedSramExclusive.lean` with `SramScopedLatencyRefines`.
This task never edits or imports #112/#113/#121 files/worktrees and uses:

| Item | #114 choice |
| --- | --- |
| Module path | `SilicaMine/Spec/ScopedPowerRetained.lean` |
| Module name | `SilicaMine.Spec.ScopedPowerRetained` |
| Namespace | `SilicaMine.Spec.ScopedPowerRetained` (skeleton: `...Skeleton`) |
| Relation | `SilicaMine.Spec.ScopedPowerRetained.PowerScopedLatencyRefines` |
| Protocol predicates | `PowerUnrestrictedProtocol`, `PowerDinKnown`, `PowerSaveKeeps`, `PowerRetainedReadProtocol`, `PowerProtocolWithoutKeep`, `PowerProtocolWithoutKnownDin`, `PowerKnownDinOnlyProtocol` |
| Invariant / streams | `PowerTargetInv`, `powerActiveKnownStream`, `powerUnknownDinStream`, `powerDataMismatchStream`, `powerRetainedTargetStream` |
| Name prefixes | `powerScoped_*`, `power_scoped_*`, `powerUnknownDinStream_*`, `powerLostStream_*`, `powerRetainedReadProtocol_*` |

Helpers (`xTopObs_zero_of_known`, `powerFreeStreamSpec_xTopObs_zero`,
`powerTargetInv_init`, `powerTargetInv_step`, `powerTargetInv_run`, etc.) are
`private` or nested in the task namespace so they cannot collide with #112/#113
or shared Stage 0 helper names. No short or fully qualified declaration name
equals #112's `ScopedLatencyRefines` or #113's `SramScopedLatencyRefines`. All
modules can later be imported in `SilicaMine.lean` sequentially with one import
line each, no duplicate global declarations; `scripts/check_axioms.lean`
appends one `#print axioms` block.

## #112 erratum: correct contravariant protocol monotonicity

#112's `ScopedLatencyRefines_mono_protocol` had the direction reversed
(`P → Q` with `Scoped P → Scoped Q` is false). This task freezes:

```lean
theorem powerScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) :
    PowerScopedLatencyRefines Q obs ε l C F
```

Equivalently, `P ⊆ Q` yields `Scoped Q → Scoped P`. The reversed statement
`(∀ inp, P inp → Q inp) → Scoped P → Scoped Q` is never stated positively.
A kernel regression witness refutes it at `P := PowerRetainedReadProtocol j`,
`Q := PowerKnownDinOnlyProtocol j`, `ε = 0 < 1`:

```lean
theorem power_scoped_reversed_protocol_orientation_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (∀ inp : Nat → PowerInput W,
        PowerRetainedReadProtocol j inp → PowerKnownDinOnlyProtocol j inp) ∧
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
        (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) ∧
    ¬ PowerScopedLatencyRefines (PowerKnownDinOnlyProtocol j)
        (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false)
```

The left scoped claim uses positive retained recovery at `ε = 0`; the right
negated claim follows from the keep-clause protocol counterexample using
`powerLostStream j` (known-din satisfied, keep violated) since `ε = 0 < 1`.
Sharpness consistency across protocol inclusion is frozen for both bad
witnesses (`power_scoped_blocks_mono_wider_protocol` and
`power_scoped_blocks_mono_wider_protocol_unknown_din`).

## Frozen substrate and hash anchors

New module imports (all frozen, read-only, never edited/redefined):
`SilicaMine.Spec.XPowerRetention` (`PowerInput`, `PowerState`, `PowerMode`,
`PowerCmd`, `powerRetained`, `powerInit`, `powerToSkidInput`,
`powerFreeStreamSpec`, `powerStep`, `powerCircuit`, `powerLostStream`,
`power_x_sticky_persistence`, `powerLostStream_x_at_eval`,
`powerLostStream_spec_zero`, `powerRetention_blocks_latencyRefines`),
transitively `XStickyLatency` (`xTopObs`, `xFreeStreamSpec`,
`xTopObs_reg_x_eq_one`), `XFreeRefinement` (`FourState`),
`StatefulXDetector*` (`xStep`, `xDet`, `xStepW`), `Core.LatencyRefinement`
(`LatencyRefines`, `StreamSpec`), `Core.Circuit` (`SeqCircuit`), and
`SilicaMine.Spec.XResetSticky` (`xResetInitCircuit`,
`xResetInit_eval_reg_x_all`, `xResetRelease_blocks_latencyRefines`) for the
#85 separation witness.

Full measured SHA-256 anchors are in `contract.json#definitions_frozen`
(2026-12-19, re-measured and verified unchanged at Stage 2; `SilicaMine.lean`
and `scripts/check_axioms.lean` are append-only fixed anchors whose current
hashes shifted from the Stage 1 prefixes after merged #113/#115/#116 appended
their import lines / `#print axioms` blocks):

| File | SHA-256 (prefix) | Role |
| --- | --- | --- |
| `Core/LatencyRefinement.lean` | `32e8de4c…` | frozen `LatencyRefines` |
| `Core/Circuit.lean` | `05160f8a…` | frozen `SeqCircuit` |
| `Spec/XPowerRetention.lean` | `c4ab915b…` | frozen #90 power-domain FSM boundary |
| `Spec/XResetSticky.lean` | `75d3a53f…` | frozen #85 reset-seeded boundary |
| `Spec/XStickyLatency.lean` | `bc098be6…` | frozen #73 observer/ideal |
| `Spec/StatefulXDetector.lean` | `b596f06c…` | frozen #53 `xStep`/`xDet` |
| `Spec/StatefulXDetectorWidth.lean` | `ceb81a30…` | frozen #67 width lift |
| `Spec/XFreeRefinement.lean` | `a1667ac4…` | frozen #14 value layer |
| `SilicaMine.lean` | `c37a7f11…` | fixed append-only anchor (Stage 3/G5 one import line) |
| `scripts/check_axioms.lean` | `0dfca63a…` | fixed append-only anchor (Stage 3/G5 block) |

All 9 boundary modules, generated models under `SilicaMine/Spec/Gen/`, #113
`ScopedSramExclusive`, and #112/#121 files/worktrees remain untouched. The
new module file is created only in Stage 3 (`definitions_frozen` records
`sha256: null`). Stage 2 leaves unrelated dirty main-tree files
(`docs/paper_radar.md`, `research/seeds.jsonl`, `research/logs/seed_digest.md`,
`research/logs/auto_refill.jsonl`,
`research/paper_drafts/silicon-boundary-x-motif-saturation.md`) untouched.

## New definitions (L1, new module only, frozen at G1)

```lean
def PowerScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

def PowerUnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

def PowerDinKnown {W : Nat} (inp : Nat → PowerInput W) : Prop :=
  ∀ t k, (inp t).din k = .zero ∨ (inp t).din k = .one

def PowerSaveKeeps {W : Nat} (j : Fin W) (inp : Nat → PowerInput W) : Prop :=
  ∀ t, (inp t).cmd = .save → (inp t).keep j = true

def PowerRetainedReadProtocol {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerDinKnown inp ∧ PowerSaveKeeps j inp

def PowerProtocolWithoutKeep {W : Nat} (inp : Nat → PowerInput W) : Prop :=
  PowerDinKnown inp

def PowerProtocolWithoutKnownDin {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerSaveKeeps j inp

def PowerKnownDinOnlyProtocol {W : Nat} (_j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerProtocolWithoutKeep (W := W) inp

def powerActiveKnownStream (W : Nat) : Nat → PowerInput W :=
  fun _ => { cmd := .run, keep := fun _ => false, din := fun _ => .one }

def powerUnknownDinStream {W : Nat} (j : Fin W) : Nat → PowerInput W :=
  fun n => if n = 0 then
    { cmd := .run, keep := fun _ => false,
      din := fun k => if k = j then .x else .one }
  else
    { cmd := .run, keep := fun _ => false, din := fun _ => .one }

def powerDataMismatchStream {W : Nat} (j : Fin W) : Nat → PowerInput W :=
  fun n => if n = 0 then
    { cmd := .run, keep := fun _ => false,
      din := fun k => if k = j then .zero else .one }
  else
    { cmd := .run, keep := fun _ => false, din := fun _ => .one }

def powerRetainedTargetStream {W : Nat} (j : Fin W) : Nat → PowerInput W
  | 0 => { cmd := .run, keep := fun _ => false, din := fun _ => .one }
  | 1 => { cmd := .save, keep := fun k => decide (k = j), din := fun _ => .one }
  | 2 => { cmd := .off, keep := fun _ => false, din := fun _ => .one }
  | 3 => { cmd := .restore, keep := fun _ => false, din := fun _ => .one }
  | _ => { cmd := .run, keep := fun _ => false, din := fun _ => .one }

def PowerTargetInv {W : Nat} (j : Fin W) (s : PowerState W) : Prop :=
  ((s.live j).reg = .zero ∨ (s.live j).reg = .one) ∧
  (s.live j).underRst = false ∧
  (s.live j).muxX = false ∧
  (s.shadow j = .zero ∨ s.shadow j = .one) ∧
  (s.shadowValid = true → s.retMask j = true) ∧
  (s.mode = .save → s.shadowValid = true)
```

## Why this is not a thin wrapper, a #90 re-skin, or a #85 re-skin

1. **Positive theorem is multi-cycle and consumes a new invariant, not #90's
   `powerStickyInv`.** #90's `powerStickyInv`/`powerStickyInv_run` describe only
   a shadow-live X relation (`active` is trivial, `save` equates shadow to live
   reg, `off`/`restore` allow `.x` only when not retained or shadow `.x`); they
   say nothing about knownness or flags. `PowerTargetInv` additionally carries
   target live known/flags-clear, target shadow known, `shadowValid = true →
   retMask j = true`, and `mode = save → shadowValid = true`. Its one-step
   preservation splits 16 mode × command branches of `powerStep`, consumes
   both `PowerDinKnown` (for active/restore/run `xStepW`) and `PowerSaveKeeps j`
   (for `active/save` establishing `retMask j = true`), and lifts by induction
   over `powerCircuit.run`. The Stage 0 feasibility already showed this cannot
   close by direct unfolding.
2. **Interface is conservative and direction-correct.** Exact conservativity
   with `LatencyRefines`, transport, error monotonicity, and contravariant
   protocol monotonicity are frozen; the reversed #112 direction is refuted, not
   asserted.
3. **Both clauses are independently necessary.** Each omission protocol has a
   witness satisfying the other clause and violating only the omitted clause,
   stream-level sharpness, and a protocol-level `∀ ε < 1` counterexample. The
   known-din-only witness `powerUnknownDinStream j` is new (cycle-0 active-run
   unknown sample with sticky persistence, no save so keep is vacuous), so
   sharpness is not merely #90 restated.
4. **Observer and #85/#90 boundaries are explicit.** A concrete mismatch
   witness shows known-bit data values differ (`.cst false` vs `.cst true`)
   under the protocol while `xTopObs` sees only `.top` (both 0), so value
   equality is false and not claimed; `l` is observationally degenerate. The
   #85 reset-seeded circuit satisfies no power-mode machinery and keeps `.x`
   under the all-known active power stream, so it is a distinct boundary, not a
   re-skin.

## Lemma DAG (leaf first)

```
  L0  frozen LatencyRefines / SeqCircuit / FourState / xStep / xStepW / xDet /
      xTopObs / xFreeStreamSpec / powerStep / powerCircuit / powerFreeStreamSpec /
      powerLostStream / power_x_sticky_persistence / powerLostStream_x_at_eval /
      powerLostStream_spec_zero / xResetInitCircuit /
      xResetInit_eval_reg_x_all / xResetRelease_blocks_latencyRefines
      (imports only, never edited)
       |
  L1  new definitions: PowerScopedLatencyRefines / PowerUnrestrictedProtocol /
      PowerDinKnown / PowerSaveKeeps / PowerRetainedReadProtocol /
      PowerProtocolWithoutKeep / PowerProtocolWithoutKnownDin /
      PowerKnownDinOnlyProtocol / PowerTargetInv /
      powerActiveKnownStream / powerUnknownDinStream /
      powerDataMismatchStream / powerRetainedTargetStream
       |
  +----+---------------------------+---------------------------+-------------------------+
  |                                |                           |                         |
  L2  interface laws               L3  positive invariant      L4  clause isolation      L5  witnesses
      powerScoped_unrestricted_iff     powerScoped_retained_      powerLostStream_          powerRetainedRead-
      powerScoped_of_latencyRefines    run_invariant              clauses                   Protocol_witness
      powerScoped_mono_protocol_       power_scoped_retained_    powerUnknownDinStream_    rejects_lost
        contravariant                  latencyRefines             clauses                   rejects_unknown_din
      powerScoped_mono_error         (16 mode×cmd branches,    powerUnknownDinStream_    power_scoped_nonvacuous
      power_scoped_reversed_          shadow known/retMask       reg_x_at_eval             power_scoped_observer_
        protocol_orientation_          implications, both clauses) spec_zero                 value_mismatch
        counterexample                                           stream sharpness           power_scoped_reset_
                                                                (lost / unknown-din)       sticky_separation
                                                                protocol counterexamples
                                                                (both omissions, ε<1)
                                                                inclusion consistency
       |                               |                           |                         |
       +-------------------------------+---------------------------+-------------------------+
                                       |
  L6  HEADLINE: power_scoped_retained_recovery_and_clause_necessity
      (positive recovery + both protocol-level clause counterexamples)
                                       |
                                       F  falsifier decision node
                                       |
  L7  Stage 3 implementation + audit: vacuity / implementer mutants >=8 +
      reviewer independent >=1 / stdlib crosscheck + sabotage / axioms /
      G5 integration (SilicaMine.lean import line, check_axioms.lean block)
```

### L2 — interface laws and orientation regression

```lean
theorem powerScoped_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    PowerScopedLatencyRefines (@PowerUnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F

theorem powerScoped_of_latencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    PowerScopedLatencyRefines P obs ε l C F

theorem powerScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) :
    PowerScopedLatencyRefines Q obs ε l C F

theorem powerScoped_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    PowerScopedLatencyRefines P obs ε' l C F
```

Proofs are direct quantifier manipulation; closed in scratch Lean (exit 0).

### L3 — positive multi-cycle invariant and recovery

```lean
theorem powerScoped_retained_run_invariant
    (W : Nat) [NeZero W] (j : Fin W) (inp : Nat → PowerInput W)
    (hP : PowerRetainedReadProtocol j inp) :
    ∀ t : Nat, PowerTargetInv j ((powerCircuit W).run inp t)

theorem power_scoped_retained_latencyRefines
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
      (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false)
```

Stage 3 proof plan (already closed in scratch Lean, exit 0): base case
`PowerTargetInv j (powerInit W)` by `simp`; step case `powerTargetInv_step`
splits the 16 `(mode, cmd)` branches of `powerStep`, uses `PowerDinKnown` for
`xStepW` knownness/flags and `PowerSaveKeeps j` for `active/save` establishing
`shadowValid = true`, `retMask j = true`, and known shadow from known live;
off/restore branches preserve target knownness via `powerRetained` and shadow
knownness. Lift by induction for `∀ t`. In the positive theorem, instantiate at
`t + l`, read off live known/flags from `PowerTargetInv`, apply the private
`xTopObs_zero_of_known` lemma, use the private
`powerFreeStreamSpec_xTopObs_zero` ideal-zero lemma, and close with
`|0 - 0| ≤ 0`.

### L4 — clause-wise necessity and sharpness (both clauses)

Isolation theorems:

```lean
theorem powerLostStream_clauses {W : Nat} (j : Fin W) :
    PowerProtocolWithoutKeep (powerLostStream j) ∧
    ¬ PowerSaveKeeps j (powerLostStream j) ∧
    (powerLostStream j 1).cmd = .save ∧
    (powerLostStream j 1).keep j = false

theorem powerUnknownDinStream_clauses {W : Nat} (j : Fin W) :
    PowerSaveKeeps j (powerUnknownDinStream j) ∧
    ¬ PowerDinKnown (powerUnknownDinStream j) ∧
    (powerUnknownDinStream j 0).din j = .x
```

Known-din persistence/spec leaves:

```lean
theorem powerUnknownDinStream_reg_x_at_eval
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((powerCircuit W).eval (powerUnknownDinStream j) (1 + l)) j).reg = .x

theorem powerUnknownDinStream_spec_zero {W : Nat} (j : Fin W) :
    xTopObs j (powerFreeStreamSpec j false (powerUnknownDinStream j) 1) = 0
```

Stream-level sharpness:

```lean
theorem power_scoped_blocks_if_admits_lost
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop) (hbad : P (powerLostStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false)

theorem power_scoped_blocks_if_admits_unknown_din
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop)
    (hbad : P (powerUnknownDinStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false)
```

Protocol-level counterexamples:

```lean
theorem power_scoped_drops_keep_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    PowerProtocolWithoutKeep (powerLostStream j) ∧
    ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKeep (W := W))
        (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false)

theorem power_scoped_drops_known_din_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    PowerProtocolWithoutKnownDin j (powerUnknownDinStream j) ∧
    ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKnownDin j)
        (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false)
```

Inclusion-consistency theorems `power_scoped_blocks_mono_wider_protocol` and
`power_scoped_blocks_mono_wider_protocol_unknown_din` show sharpness is
monotone under widening `P ⊆ Q`.

### L5 — vacuity, negative, multi-phase, observer-limitation and #85 separation

- `powerRetainedReadProtocol_witness`: concrete all-known active stream
  `powerActiveKnownStream W` satisfies the retained protocol at every `W, j`.
- `powerRetainedReadProtocol_rejects_lost` and
  `powerRetainedReadProtocol_rejects_unknown_din`: both negative streams fail
  the protocol.
- `power_scoped_nonvacuous`: `W = 2, j = 0`, stream
  `powerRetainedTargetStream 0` (cycle 0 run `.one`, cycle 1 save keeping only
  cell 0, cycle 2 off, cycle 3 restore, thereafter run) satisfies the protocol;
  at eval cycle 4 mode is `.restore`, target live cell 0 is `.one`, neighbor
  live cell 1 is `.x`, circuit top observations are `(0, 1)` and ideal top
  observations `(0, 0)`.
- `power_scoped_observer_value_mismatch`: under the protocol at `W = 2, j = 0`
  on `powerDataMismatchStream 0`, circuit `xDet = .cst false` and ideal
  `xDet = .cst true` at cycle 1 while both `xTopObs = 0`. This witnesses the
  observer limitation: positive recovery does not prove known 0/1 data
  equality, and `l` is observationally degenerate (both observations 0).
- `power_scoped_reset_sticky_separation`: #85 `xResetInitCircuit` keeps `.x` at
  cell `j` through every cycle `1 + l` and is not recovered at `ε = 0` even
  though `powerActiveKnownStream W` satisfies `PowerRetainedReadProtocol j`;
  #85 has no power mode/save/off/restore/retMask machinery and is distinct.

### L6 — headline

```lean
theorem power_scoped_retained_recovery_and_clause_necessity
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
        (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKeep (W := W))
            (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false)) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKnownDin j)
            (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false))
```

Proof: first conjunct is `power_scoped_retained_latencyRefines`; second and
third are the `.2` projections of the two protocol-level counterexample
theorems at the given `ε, hε`.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/scoped-power-retained/sketches/Skeleton.lean`
  exit 0 under `set_option autoImplicit false` with only expected `sorry`
  warnings (24 frozen theorem statements); contract lint clean; no production
  file edited at Stage 2. Scratch Lean outside the repo
  (`/tmp/opencode/ScopedPowerRetainedFeasibility.lean`) typechecks all 24
  theorem statements with closed proofs (including interface laws, positive
  invariant/recovery, both clause witnesses/counterexamples, reversed-orientation
  regression, W=2 multi-phase non-vacuity, observer mismatch, #85 separation)
  exit 0. Frozen SHA-256s re-measured; no frozen file edited.
- **G3**: `lake build SilicaMine.Spec.ScopedPowerRetained` exit 0; zero
  `sorry`/`admit`/custom axioms; only additive new module plus fixed anchors
  (`SilicaMine.lean` import line, `scripts/check_axioms.lean` `#print axioms`
  block at G5). No frozen file or #112/#113/#121 file/worktree touched.
- **G4**: `audit/vacuity.lean` compiles with concrete witnesses listed above;
  implementer mutants planned 8 (drop known-din clause, drop keep clause,
  wrong target cell, off-branch no-taint/retention inversion, PowerTargetInv
  shadow-known/retMask implication drop, sharpness/`ε` weakening, observer
  data-value substitution, reversed protocol monotonicity direction) all
  killed; Stage 4 reviewer authors >=1 `indep_*.lean` mutant from contract only
  (`--require-independent-mutants 1`); stdlib-only exact crosscheck
  `scripts/crosscheck/scoped-power-retained.py` re-implements finite four-state
  `powerStep`/`powerCircuit`/ideal for `W ∈ {2, 3}` with the exact 16-entry
  mode × command transition table, checks P membership/negation,
  `PowerTargetInv` multi-cycle invariant, save/off/restore knownness and
  non-retained taint persistence, both clause counterexamples, interface laws
  and contravariant orientation, reversed-orientation refutation at
  `ε = 0 < 1`, sharpness inclusion consistency, W=2 multi-phase non-vacuity,
  observer mismatch, #85 separation, and sabotage variants, with
  `Checker.finish()` JSON passing; axioms within
  `[propext, Classical.choice, Quot.sound]`.
- **Faithfulness**: independent reverse translation confirms the headline is
  not just the probe's two theorems, interface laws and both clause witnesses
  are real, `PowerTargetInv` and both protocol clauses are genuinely consumed
  (not a wrapper of #90 `powerStickyInv`), `xTopObs` is not described as
  known-value equality or real power timing/retention physics, the reversed
  protocol monotonicity orientation is absent, and #85/#90 boundaries remain
  distinct.
- **G5**: `bash scripts/verify.sh` exit 0; registry/index/claims/ledger updates
  as appropriate without touching artifact-v1.6/Zenodo/alphaXiv metadata;
  no external publication.

## Falsifier decision node (between L5/L6 and audit)

| Trigger | Decision |
| --- | --- |
| **F1** — contract/result reduces to probe's two theorems; interface laws, `PowerTargetInv` invariant, or both clause witnesses absent/trivial | **Kill** / demote to engineering note. |
| **F2** — needs frozen-file edit, new observer / known-bit value equality / real power timing/retention physics claim, #112/#113 collision, or #112/#113/#121 edit | **Stop and escalate**; scope violation. |
| **F3** — known-din witness, reversed-orientation refutation, W=2 multi-phase non-vacuity, or #85 separation cannot close | **Stop and report** for KILL/narrow; never invent wrapper contract. |
| **F4** — missing vacuity/negative/observer-mismatch witnesses, mutant kill failure, crosscheck/sabotage failure, or axiom outside whitelist | **Kill/fix**. |
| **F5** — live re-check finds mechanized duplicate power-retention protocol-scoped recovery + clause necessity | **Abort as DUPLICATE** and retract novelty claim. |
| **F6** — overclaim of `xTopObs` data-value equality (false under P), real power latency/physics, full Verilog semantics, reversed monotonicity, #90/#85 re-skin, or unapproved publication/metadata change | **Revise/kill**. |
| None fires | Proceed to Stage 3 implementation/audit → G5. |

## Honest scope

One new additive module `SilicaMine/Spec/ScopedPowerRetained.lean` over the
already-frozen #90 multi-phase power-domain model and #85 reset-seeded
boundary, with an additive uniquely named protocol-scoped refinement relation,
its interface laws in the correct contravariant orientation, positive
multi-cycle zero-error recovery under the retained-only plus known-din
protocol via the new `PowerTargetInv`, and protocol-level necessity of both
clauses. No mathematical novelty (REFORMALIZATION / artifact-library
extension). No full Verilog X semantics, no new observer/known-bit value
equality, no analog power-domain retention/leakage/timing physics, no new
pin/Yosys re-run, no new cost/latency parameter claim, and no external
publication or artifact-v1.6/Zenodo/alphaXiv metadata change without explicit
user approval. #112/#113/#121 files/worktrees are untouched.
