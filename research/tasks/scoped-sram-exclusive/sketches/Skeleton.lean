import SilicaMine.Spec.XSramCollision
import SilicaMine.Spec.XSramUninit
import SilicaMine.Spec.XStickyLatency
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Core.LatencyRefinement

/-!
# G2 skeleton for `scoped-sram-exclusive` (issue #113)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.** The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies. This file lives outside `SilicaMine/`
in `research/tasks/scoped-sram-exclusive/sketches/` so an open proof never
pollutes the production build; the closed module will be
`SilicaMine.Spec.ScopedSramExclusive` (Stage 3).

Unique naming / #112 collision avoidance: the new module path
`SilicaMine.Spec.ScopedSramExclusive` and namespace
`SilicaMine.Spec.ScopedSramExclusive` are distinct from #112's unmerged
`SilicaMine/Spec/ScopedLatencyRefines.lean` module and its
`SilicaMine.Spec.ScopedLatencyRefines` relation.  All declarations here are
prefixed (`SramScopedLatencyRefines`, `SramExclusiveKnownProtocol`,
`sramScoped_*`, `mem_scoped_*`), so both modules can later be imported in
`SilicaMine.lean` without duplicate global declaration names.  This task
never edits #112's files or worktree.

Frozen imports reused verbatim (never edited or redefined): `LatencyRefines`,
`StreamSpec`, `SeqCircuit` from `SilicaMine.Core`; `xTopObs`,
`xFreeStreamSpec`, `xTopObs_reg_x_eq_one` from `XStickyLatency`;
`FourState` from `XFreeRefinement`; the #87 sparse SRAM boundary
`SRAMInput`, `memStep`, `memCircuit`, `memFreeStreamSpec`,
`memCollisionStream`, `memCollisionStream_reg_x_at_eval`,
`memCollisionStream_spec_zero`, `memStep_preserves_x`,
`memCollision_blocks_latencyRefines` from `XSramCollision`; and the #89
uninitialized-memory boundary `memUninitCircuit`, `memUninitStream`,
`memUninitStream_uninit_at_eval`, `memUninitStream_spec_zero` from
`XSramUninit`.

The task is an additive artifact-library extension of #87 / #89 / #73 / #27
(REFORMALIZATION; no mathematical novelty; no full Verilog X semantics; no new
observer).  The headline is NOT just the Stage 0 probe's two theorems: it
pairs the positive zero-error `SramScopedLatencyRefines` recovery under the
same-address R/W-exclusive plus known-write-data protocol with protocol-level
counterexamples obtained by dropping either clause.  The interface laws use
the correct **contravariant** protocol monotonicity orientation
(`Q ⊆ P` implies `Scoped P → Scoped Q`), and a regression theorem refutes the
reversed orientation from #112's erratum.  `xTopObs` only tests detector
`.top`; both sides observe 0 in the positive theorem, so `l` is arbitrary but
observationally degenerate, and known 0/1 data-value equality is false (a
concrete mismatch witness is frozen).  The #89 uninitialized-memory circuit
satisfies the same protocol but is not recovered, keeping the boundaries
distinct.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Skeleton

open SilicaMine.Core
open SilicaMine.Spec

/-! ## New additive interface and protocol predicates -/

/-- Protocol-scoped latency refinement: the frozen `LatencyRefines` quantifier
`∀ inp` is restricted to streams satisfying an explicit input-stream predicate
`P`.  This is a *new* relation; frozen `LatencyRefines` is never weakened or
redefined. -/
def SramScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

/-- The unrestricted input-stream predicate (every stream satisfies it),
phrased without `True` for interface conservativity. -/
def SramUnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

/-- Clause 1 of the SRAM protocol: no same-address simultaneous asserted
read/write collision at any cycle. -/
def SramExclusive {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  ∀ t, ¬ ((inp t).we = .one ∧ (inp t).re = .one ∧
    (inp t).raddr = (inp t).waddr)

/-- Clause 2 of the SRAM protocol: every write-data lane is a known four-state
bit (`.zero` or `.one`) at every cycle. -/
def SramDinKnown {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  ∀ t, (inp t).din = .zero ∨ (inp t).din = .one

/-- Same-address R/W-exclusivity plus known write-data protocol. -/
def SramExclusiveKnownProtocol {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp ∧ SramDinKnown inp

/-- Protocol with the exclusivity clause omitted (known write data only). -/
def SramProtocolWithoutExclusivity {D : Nat}
    (inp : Nat → SRAMInput D) : Prop :=
  SramDinKnown inp

/-- Protocol with the known-write-data clause omitted (exclusivity only). -/
def SramProtocolWithoutKnownDin {D : Nat}
    (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp

/-! ## Concrete witness streams -/

/-- Concrete write-only known stream: every cycle writes known `.one` to cell
`a` with no read asserted, satisfying the exclusive-known protocol. -/
def memExclusiveKnownStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .one, re := .zero, din := .one }

/-- Known-din-only necessity witness: cycle 0 is a non-colliding write to cell
`a` with unknown `din = .x` (`we = .one`, `re = .zero`); all later cycles are
read-only with known `din = .one`.  It satisfies exclusivity everywhere but
violates the known-`din` clause at cycle 0. -/
def memUnknownDinStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun n => if n = 0 then
    { waddr := a, raddr := a, we := .one, re := .zero, din := .x }
  else
    { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-- Concrete read-only known stream: every cycle is a known read at cell `a`
with no asserted write.  Used for the `xTopObs` known-value mismatch witness. -/
def memReadOnlyKnownStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-! ## Interface conservativity and monotonicity laws -/

theorem sramScoped_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    SramScopedLatencyRefines (@SramUnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F := by
  sorry

theorem sramScoped_of_latencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    SramScopedLatencyRefines P obs ε l C F := by
  sorry

/-- Correct **contravariant** protocol monotonicity: if every `Q`-stream is a
`P`-stream (`Q ⊆ P`), then a scoped theorem under `P` implies one under `Q`.
The reversed orientation `P ⊆ Q => Scoped P → Scoped Q` is false and is
refuted by `mem_scoped_reversed_protocol_orientation_counterexample`. -/
theorem sramScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) :
    SramScopedLatencyRefines Q obs ε l C F := by
  sorry

theorem sramScoped_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    SramScopedLatencyRefines P obs ε' l C F := by
  sorry

/-- Regression witness against #112-style reversed protocol monotonicity:
`SramExclusiveKnownProtocol ⊆ UnrestrictedProtocol` and positive scoped
recovery hold at `ε = 0`, while the unrestricted target fails by #87's
`memCollision_blocks_latencyRefines` since `ε = 0 < 1`. -/
theorem mem_scoped_reversed_protocol_orientation_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (∀ inp : Nat → SRAMInput D,
        SramExclusiveKnownProtocol inp → SramUnrestrictedProtocol inp) ∧
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) ∧
    ¬ SramScopedLatencyRefines (@SramUnrestrictedProtocol (SRAMInput D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-! ## Positive multi-cycle invariant and zero-error recovery -/

/-- Multi-cycle all-known/flags invariant along `memCircuit.run`: under the
exclusive-known protocol every cell stays known (`.zero` or `.one`) and every
cell's `underRst`/`muxX` flags stay false at every cycle.  The one-step
preservation uses `Function.update` and address case split on `memStep`. -/
theorem mem_scoped_exclusive_run_invariant
    (D : Nat) (inp : Nat → SRAMInput D)
    (hP : SramExclusiveKnownProtocol inp) :
    ∀ n : Nat,
      (∀ k : Fin D,
        (((memCircuit D).run inp n) k).reg = .zero ∨
          (((memCircuit D).run inp n) k).reg = .one) ∧
      (∀ k : Fin D,
        (((memCircuit D).run inp n) k).underRst = false ∧
          (((memCircuit D).run inp n) k).muxX = false) := by
  sorry

/-- **Positive scoped recovery (Stage 0 first lemma retained as a leaf).**
Under the same-address R/W-exclusion plus known-write-data protocol, every SRAM
cell remains known at every cycle for every `D, a, l`, so the scoped
`LatencyRefines` inequality holds with zero error at every latency shift. -/
theorem mem_scoped_exclusive_latencyRefines
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
      (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-! ## Sharpness and clause-wise necessity -/

/-- Sharpness for the exclusivity clause: any protocol predicate admitting
the #87 collision witness stream blocks every sub-unity scoped claim. -/
theorem mem_scoped_blocks_if_admits_collision
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memCollisionStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-- Persistence of the cycle-0 unknown-din write taint at cell `a` to every
evaluation cycle `1 + l`, via #87 `memStep_preserves_x`. -/
theorem memUnknownDinStream_reg_x_at_eval
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (((memCircuit D).eval (memUnknownDinStream a) (1 + l)) a).reg = .x := by
  sorry

/-- The transported frozen ideal observes 0 at cycle 1 on the unknown-din
witness stream (the read-only cycle gives known `.one` at `a`). -/
theorem memUnknownDinStream_spec_zero {D : Nat} (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memUnknownDinStream a) 1) = 0 := by
  sorry

/-- Sharpness for the known-din clause: any protocol predicate admitting
`memUnknownDinStream a` blocks every sub-unity scoped claim. -/
theorem mem_scoped_blocks_if_admits_unknown_din
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memUnknownDinStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-- Sharpness consistency across protocol inclusion for the collision witness:
if `P` admits `memCollisionStream a` and `P ⊆ Q`, then `Q` also blocks every
sub-unity scoped claim. -/
theorem mem_scoped_blocks_mono_wider_protocol
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → SRAMInput D) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (memCollisionStream a)) :
    ¬ SramScopedLatencyRefines Q (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-- Sharpness consistency across protocol inclusion for the unknown-din
witness. -/
theorem mem_scoped_blocks_mono_wider_protocol_unknown_din
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → SRAMInput D) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (memUnknownDinStream a)) :
    ¬ SramScopedLatencyRefines Q (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-- Clause isolation for the #87 collision witness: it satisfies known write
data on every cycle, violates exclusivity at cycle 0 (same-address asserted
read and write), and has the concrete cycle-0 access fields. -/
theorem memCollisionStream_clauses {D : Nat} (a : Fin D) :
    SramDinKnown (memCollisionStream a) ∧
    ¬ SramExclusive (memCollisionStream a) ∧
    (memCollisionStream a 0).we = .one ∧
    (memCollisionStream a 0).re = .one ∧
    (memCollisionStream a 0).raddr = (memCollisionStream a 0).waddr := by
  sorry

/-- Clause isolation for the known-din witness: it satisfies exclusivity on
every cycle, violates known write data at cycle 0 with `din = .x`. -/
theorem memUnknownDinStream_clauses {D : Nat} (a : Fin D) :
    SramExclusive (memUnknownDinStream a) ∧
    ¬ SramDinKnown (memUnknownDinStream a) ∧
    (memUnknownDinStream a 0).din = .x := by
  sorry

/-- Protocol-level exclusivity clause necessity: omitting exclusivity admits
`memCollisionStream a` and destroys every sub-unity scoped claim. -/
theorem mem_scoped_drops_exclusivity_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    SramProtocolWithoutExclusivity (memCollisionStream a) ∧
    ¬ SramScopedLatencyRefines (SramProtocolWithoutExclusivity (D := D))
        (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-- Protocol-level known-din clause necessity: omitting known write data
admits `memUnknownDinStream a` and destroys every sub-unity scoped claim. -/
theorem mem_scoped_drops_known_din_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    SramProtocolWithoutKnownDin (memUnknownDinStream a) ∧
    ¬ SramScopedLatencyRefines (SramProtocolWithoutKnownDin (D := D))
        (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-! ## Vacuity, negative, observer-limitation and #89 separation witnesses -/

/-- Vacuity witness: the concrete write-only known stream satisfies the
exclusive-known protocol. -/
theorem sramExclusiveKnownProtocol_witness {D : Nat} (a : Fin D) :
    SramExclusiveKnownProtocol (memExclusiveKnownStream a) := by
  sorry

/-- Negative protocol witness: the frozen #87 collision stream violates the
exclusive-known protocol at cycle 0. -/
theorem sramExclusiveKnownProtocol_rejects_collision (D : Nat) [NeZero D]
    (a : Fin D) :
    ¬ SramExclusiveKnownProtocol (memCollisionStream a) := by
  sorry

/-- Negative protocol witness: the known-din witness violates the
exclusive-known protocol at cycle 0 (`din = .x`). -/
theorem sramExclusiveKnownProtocol_rejects_unknown_din (D : Nat) [NeZero D]
    (a : Fin D) :
    ¬ SramExclusiveKnownProtocol (memUnknownDinStream a) := by
  sorry

/-- Concrete `D = 2, a = 0` non-vacuity witness: the clean write-only stream
satisfies the protocol with both top observations 0 at cycle 5, the collision
stream is admitted by the protocol without exclusivity yet violates
exclusivity, and the unknown-din stream is admitted without known din yet
violates known din. -/
theorem mem_scoped_nonvacuous :
    SramExclusiveKnownProtocol (D := 2) (memExclusiveKnownStream (0 : Fin 2)) ∧
    xTopObs (0 : Fin 2)
      ((memCircuit 2).eval (memExclusiveKnownStream (0 : Fin 2)) 5) = 0 ∧
    xTopObs (0 : Fin 2)
      (memFreeStreamSpec (0 : Fin 2) false
        (memExclusiveKnownStream (0 : Fin 2)) 5) = 0 ∧
    SramProtocolWithoutExclusivity
      (memCollisionStream (0 : Fin 2)) ∧
    ¬ SramExclusive (memCollisionStream (0 : Fin 2)) ∧
    SramProtocolWithoutKnownDin
      (memUnknownDinStream (0 : Fin 2)) ∧
    ¬ SramDinKnown (memUnknownDinStream (0 : Fin 2)) := by
  sorry

/-- Concrete `xTopObs` limitation witness under the protocol at `D = 2, a = 0`:
on the read-only known stream the circuit detector returns `.cst false` while
the ideal returns `.cst true`, yet both `xTopObs` observations are 0.  Hence
the positive theorem does NOT establish known 0/1 data-value equality, and `l`
is observationally degenerate. -/
theorem mem_scoped_observer_value_mismatch :
    SramExclusiveKnownProtocol (D := 2)
        (memReadOnlyKnownStream (0 : Fin 2)) ∧
      xDet (((memCircuit 2).eval (memReadOnlyKnownStream (0 : Fin 2)) 1) 0) =
        .cst false ∧
      xDet (memFreeStreamSpec (0 : Fin 2) false
          (memReadOnlyKnownStream (0 : Fin 2)) 1 0) = .cst true ∧
      xTopObs (0 : Fin 2)
        ((memCircuit 2).eval (memReadOnlyKnownStream (0 : Fin 2)) 1) = 0 ∧
      xTopObs (0 : Fin 2)
        (memFreeStreamSpec (0 : Fin 2) false
          (memReadOnlyKnownStream (0 : Fin 2)) 1) = 0 := by
  sorry

/-- #89 boundary separation witness: the #89 no-write stream `memUninitStream a`
satisfies the same exclusive-known protocol as #87's initialized `memCircuit`,
but the #89 uninitialized `memUninitCircuit` is not recovered at `ε = 0` for
any latency shift because its untouched cell `a` stays `.x`.  This is a
distinct circuit/model boundary, not a re-skin of the collision recovery. -/
theorem mem_scoped_uninit_circuit_not_recovered
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramExclusiveKnownProtocol (D := D) (memUninitStream a) ∧
    ¬ SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memUninitCircuit D) (memFreeStreamSpec a false) := by
  sorry

/-! ## Headline -/

/-- **Headline.**  Positive zero-error scoped recovery under the
same-address R/W-exclusive plus known-write-data protocol, paired with
protocol-level necessity of both clauses: omitting exclusivity (known din only)
and omitting known write data (exclusivity only) each admit a witness stream
destroying every sub-unity scoped claim. -/
theorem mem_scoped_exclusive_recovery_and_clause_necessity
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines (SramProtocolWithoutExclusivity (D := D))
          (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines (SramProtocolWithoutKnownDin (D := D))
          (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)) := by
  sorry

end SilicaMine.Spec.ScopedSramExclusive.Skeleton
