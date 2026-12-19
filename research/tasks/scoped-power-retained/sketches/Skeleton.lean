import SilicaMine.Spec.XPowerRetention
import SilicaMine.Spec.XResetSticky
import SilicaMine.Spec.XStickyLatency
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Core.LatencyRefinement

/-!
# G2 skeleton for `scoped-power-retained` (issue #114)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.** The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies.  This file lives outside `SilicaMine/`
in `research/tasks/scoped-power-retained/sketches/` so an open proof never
pollutes the production build; the closed module will be
`SilicaMine.Spec.ScopedPowerRetained` (Stage 3).

Unique naming / #112 and #113 collision avoidance: the new module path
`SilicaMine.Spec.ScopedPowerRetained` and nested namespace
`SilicaMine.Spec.ScopedPowerRetained` are distinct from #112's unmerged
`SilicaMine/Spec/ScopedLatencyRefines.lean` (`SilicaMine.Spec.ScopedLatencyRefines`)
and #113's `SilicaMine/Spec/ScopedSramExclusive.lean`
(`SilicaMine.Spec.ScopedSramExclusive`).  All declarations here are prefixed
(`PowerScopedLatencyRefines`, `PowerRetainedReadProtocol`, `powerScoped_*`,
`power_scoped_*`, `powerUnknownDinStream*`, `powerLostStream_*`, etc.), so all
modules can later be imported in `SilicaMine.lean` without duplicate global
declaration names.  This task never edits #112/#113/#121 files or worktrees.

Frozen imports reused verbatim (never edited or redefined): `LatencyRefines`,
`StreamSpec`, `SeqCircuit` from `SilicaMine.Core`; `xTopObs`,
`xFreeStreamSpec`, `xTopObs_reg_x_eq_one` from `XStickyLatency`; `FourState`
and `xDet` from the frozen four-state/X-state layer; the #90 power-domain
boundary `PowerInput`, `PowerState`, `PowerMode`, `powerStep`, `powerCircuit`,
`powerFreeStreamSpec`, `powerLostStream`, `powerLostStream_x_at_eval`,
`powerLostStream_spec_zero`, `power_x_sticky_persistence`,
`powerRetention_blocks_latencyRefines` from `XPowerRetention`; and the #85
reset-seeded boundary `xResetInitCircuit`, `xResetInit_eval_reg_x_all`,
`xResetRelease_blocks_latencyRefines` from `XResetSticky` for the separation
witness.

The task is an additive artifact-library extension of #90 / #85 / #73 / #27
(REFORMALIZATION; no mathematical novelty; no full Verilog X semantics; no new
observer).  The headline is NOT just the Stage 0 probe's two theorems: it
pairs the positive zero-error `PowerScopedLatencyRefines` recovery under the
retained-only save plus known-din protocol with protocol-level counterexamples
obtained by dropping either clause (`PowerProtocolWithoutKeep` and
`PowerProtocolWithoutKnownDin`).  The positive theorem consumes the new
multi-cycle `PowerTargetInv` run invariant (not a wrapper of #90's
`powerStickyInv`/`powerStickyInv_run`).  The interface laws use the correct
**contravariant** protocol monotonicity orientation (`Q ⊆ P` implies
`Scoped P → Scoped Q`), and a regression theorem refutes the reversed
orientation from #112's erratum.  `xTopObs` only tests detector `.top`; both
sides observe 0 in the positive theorem, so `l` is arbitrary but
observationally degenerate, and known 0/1 data-value equality is false (a
concrete mismatch witness is frozen).  The #85 reset-seeded circuit is a
separate reset-origin boundary and is not recovered under the same all-known
power stream.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-! ## New additive interface and protocol predicates -/

/-- Protocol-scoped latency refinement: the frozen `LatencyRefines` quantifier
`∀ inp` is restricted to streams satisfying an explicit input-stream predicate
`P`.  This is a *new* relation; frozen `LatencyRefines` is never weakened or
redefined. -/
def PowerScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

/-- The unrestricted input-stream predicate (every stream satisfies it),
phrased without `True` for interface conservativity. -/
def PowerUnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

/-- Clause 1 of the power-retention protocol: every functional data sample is
a known four-state bit (`.zero` or `.one`) at every cycle and cell. -/
def PowerDinKnown {W : Nat} (inp : Nat → PowerInput W) : Prop :=
  ∀ t k, (inp t).din k = .zero ∨ (inp t).din k = .one

/-- Clause 2 of the power-retention protocol: every `save` command retains the
target cell `j` (`keep j = true`). -/
def PowerSaveKeeps {W : Nat} (j : Fin W) (inp : Nat → PowerInput W) : Prop :=
  ∀ t, (inp t).cmd = .save → (inp t).keep j = true

/-- Retained-only save plus known-data protocol. -/
def PowerRetainedReadProtocol {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerDinKnown inp ∧ PowerSaveKeeps j inp

/-- Protocol with the keep clause omitted (known data only). -/
def PowerProtocolWithoutKeep {W : Nat} (inp : Nat → PowerInput W) : Prop :=
  PowerDinKnown inp

/-- Protocol with the known-din clause omitted (every save retains `j`). -/
def PowerProtocolWithoutKnownDin {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerSaveKeeps j inp

/-- `j`-indexed alias of `PowerProtocolWithoutKeep`, used to name the wider
protocol `Q` in the reversed-orientation regression witness. -/
def PowerKnownDinOnlyProtocol {W : Nat} (_j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerProtocolWithoutKeep (W := W) inp

/-! ## Concrete witness streams -/

/-- Concrete all-known active-run stream: every cycle runs the active mode with
known `.one` data, so it satisfies the retained protocol for every cell. -/
def powerActiveKnownStream (W : Nat) : Nat → PowerInput W :=
  fun _ => { cmd := .run, keep := fun _ => false, din := fun _ => .one }

/-- Known-din-only necessity witness: cycle 0 is an active run with unknown
`din j = .x` and all other cells known `.one`; every later cycle is an
all-known active run.  It satisfies the keep clause vacuously (no `save` ever
occurs) and violates only the known-din clause at cycle 0. -/
def powerUnknownDinStream {W : Nat} (j : Fin W) : Nat → PowerInput W :=
  fun n => if n = 0 then
    { cmd := .run, keep := fun _ => false,
      din := fun k => if k = j then .x else .one }
  else
    { cmd := .run, keep := fun _ => false, din := fun _ => .one }

/-- Observer-limitation witness: cycle 0 is an all-known active run with target
`din j = .zero` and all other cells `.one`; every later cycle is an all-known
active run with `.one` everywhere. -/
def powerDataMismatchStream {W : Nat} (j : Fin W) : Nat → PowerInput W :=
  fun n => if n = 0 then
    { cmd := .run, keep := fun _ => false,
      din := fun k => if k = j then .zero else .one }
  else
    { cmd := .run, keep := fun _ => false, din := fun _ => .one }

/-- Multi-phase `save -> off -> restore` witness with the target cell `j`
retained and every other cell not retained: cycle 0 runs known `.one`, cycle 1
saves keeping only `j`, cycle 2 powers off, cycle 3 restores, and later cycles
run known `.one` data.  It satisfies the retained protocol and loses non-target
cells while preserving `j` as known `.one`. -/
def powerRetainedTargetStream {W : Nat} (j : Fin W) : Nat → PowerInput W
  | 0 => { cmd := .run, keep := fun _ => false, din := fun _ => .one }
  | 1 => { cmd := .save, keep := fun k => decide (k = j), din := fun _ => .one }
  | 2 => { cmd := .off, keep := fun _ => false, din := fun _ => .one }
  | 3 => { cmd := .restore, keep := fun _ => false, din := fun _ => .one }
  | _ => { cmd := .run, keep := fun _ => false, din := fun _ => .one }

/-! ## New positive invariant -/

/-- Target-cell invariant for retained-only power-domain operation: the target
live lane is known and flag-clear, the target shadow lane is known, a valid
shadow retains the target mask bit, and `mode = save` implies a valid shadow
was installed.  This is the new multi-cycle invariant consumed by the positive
recovery theorem (distinct from #90's shadow-live `powerStickyInv`). -/
def PowerTargetInv {W : Nat} (j : Fin W) (s : PowerState W) : Prop :=
  ((s.live j).reg = .zero ∨ (s.live j).reg = .one) ∧
  (s.live j).underRst = false ∧
  (s.live j).muxX = false ∧
  (s.shadow j = .zero ∨ s.shadow j = .one) ∧
  (s.shadowValid = true → s.retMask j = true) ∧
  (s.mode = .save → s.shadowValid = true)

/-! ## Interface conservativity and monotonicity laws -/

theorem powerScoped_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    PowerScopedLatencyRefines (@PowerUnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F := by
  sorry

theorem powerScoped_of_latencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    PowerScopedLatencyRefines P obs ε l C F := by
  sorry

/-- Correct **contravariant** protocol monotonicity: if every `Q`-stream is a
`P`-stream (`Q ⊆ P`), then a scoped theorem under `P` implies one under `Q`.
The reversed orientation `P ⊆ Q => Scoped P → Scoped Q` is false and is
refuted by `power_scoped_reversed_protocol_orientation_counterexample`. -/
theorem powerScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) :
    PowerScopedLatencyRefines Q obs ε l C F := by
  sorry

theorem powerScoped_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    PowerScopedLatencyRefines P obs ε' l C F := by
  sorry

/-- Regression witness against #112-style reversed protocol monotonicity:
`PowerRetainedReadProtocol j ⊆ PowerKnownDinOnlyProtocol j` and positive
scoped recovery hold at `ε = 0`, while the wider known-din-only target fails
at `ε = 0 < 1` via the keep-clause witness `powerLostStream j`. -/
theorem power_scoped_reversed_protocol_orientation_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (∀ inp : Nat → PowerInput W,
        PowerRetainedReadProtocol j inp → PowerKnownDinOnlyProtocol j inp) ∧
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
        (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) ∧
    ¬ PowerScopedLatencyRefines (PowerKnownDinOnlyProtocol j)
        (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-! ## Positive multi-cycle invariant and zero-error recovery -/

/-- Multi-cycle target-cell invariant along `powerCircuit.run`: under the
retained-only save plus known-din protocol, `PowerTargetInv` holds at every
cycle.  The one-step preservation splits the 16 mode × command branches and
consumes both protocol clauses. -/
theorem powerScoped_retained_run_invariant
    (W : Nat) [NeZero W] (j : Fin W) (inp : Nat → PowerInput W)
    (hP : PowerRetainedReadProtocol j inp) :
    ∀ t : Nat, PowerTargetInv j ((powerCircuit W).run inp t) := by
  sorry

/-- **Positive scoped recovery (Stage 0 first lemma retained as a leaf).**
Under the retained-only save plus known-din protocol, the target live cell
remains known at every cycle for every `W, j, l`, so the scoped
`LatencyRefines` inequality holds with zero error at every latency shift. -/
theorem power_scoped_retained_latencyRefines
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
      (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-! ## Sharpness and clause-wise necessity -/

/-- Sharpness for the keep clause: any protocol predicate admitting the #90
non-retained loss witness stream blocks every sub-unity scoped claim. -/
theorem power_scoped_blocks_if_admits_lost
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop) (hbad : P (powerLostStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-- Persistence of the cycle-0 unknown-din sample taint at target cell `j` to
every evaluation cycle `1 + l`, via #90 `power_x_sticky_persistence`. -/
theorem powerUnknownDinStream_reg_x_at_eval
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((powerCircuit W).eval (powerUnknownDinStream j) (1 + l)) j).reg = .x := by
  sorry

/-- The transported frozen ideal observes 0 at cycle 1 on the unknown-din
witness stream (cycle 1 is an all-known active run). -/
theorem powerUnknownDinStream_spec_zero {W : Nat} (j : Fin W) :
    xTopObs j (powerFreeStreamSpec j false (powerUnknownDinStream j) 1) = 0 := by
  sorry

/-- Sharpness for the known-din clause: any protocol predicate admitting
`powerUnknownDinStream j` blocks every sub-unity scoped claim. -/
theorem power_scoped_blocks_if_admits_unknown_din
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop)
    (hbad : P (powerUnknownDinStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-- Sharpness consistency across protocol inclusion for the keep-clause
witness: if `P` admits `powerLostStream j` and `P ⊆ Q`, then `Q` blocks every
sub-unity scoped claim. -/
theorem power_scoped_blocks_mono_wider_protocol
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → PowerInput W) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (powerLostStream j)) :
    ¬ PowerScopedLatencyRefines Q (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-- Sharpness consistency across protocol inclusion for the unknown-din
witness. -/
theorem power_scoped_blocks_mono_wider_protocol_unknown_din
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → PowerInput W) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (powerUnknownDinStream j)) :
    ¬ PowerScopedLatencyRefines Q (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-- Clause isolation for the #90 loss witness: it satisfies the known-din
clause on every cycle, violates the keep clause at cycle 1 (a `save` with
`keep j = false`), and has the concrete cycle-1 fields. -/
theorem powerLostStream_clauses {W : Nat} (j : Fin W) :
    PowerProtocolWithoutKeep (powerLostStream j) ∧
    ¬ PowerSaveKeeps j (powerLostStream j) ∧
    (powerLostStream j 1).cmd = .save ∧
    (powerLostStream j 1).keep j = false := by
  sorry

/-- Clause isolation for the unknown-din witness: it satisfies the keep clause
vacuously (no `save` command), violates known data at cycle 0 with
`din j = .x`. -/
theorem powerUnknownDinStream_clauses {W : Nat} (j : Fin W) :
    PowerSaveKeeps j (powerUnknownDinStream j) ∧
    ¬ PowerDinKnown (powerUnknownDinStream j) ∧
    (powerUnknownDinStream j 0).din j = .x := by
  sorry

/-- Protocol-level keep clause necessity: omitting the keep clause (known data
only) admits `powerLostStream j` and destroys every sub-unity scoped claim. -/
theorem power_scoped_drops_keep_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    PowerProtocolWithoutKeep (powerLostStream j) ∧
    ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKeep (W := W))
        (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-- Protocol-level known-din clause necessity: omitting known data (keep clause
only) admits `powerUnknownDinStream j` and destroys every sub-unity scoped
claim. -/
theorem power_scoped_drops_known_din_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    PowerProtocolWithoutKnownDin j (powerUnknownDinStream j) ∧
    ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKnownDin j)
        (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false) := by
  sorry

/-! ## Vacuity, negative, multi-phase, observer-limitation and #85 separation -/

/-- Vacuity witness: the concrete all-known active-run stream satisfies the
retained protocol. -/
theorem powerRetainedReadProtocol_witness (W : Nat) (j : Fin W) :
    PowerRetainedReadProtocol j (powerActiveKnownStream W) := by
  sorry

/-- Negative protocol witness: the frozen #90 loss stream violates the
retained protocol at cycle 1 (`save` with `keep j = false`). -/
theorem powerRetainedReadProtocol_rejects_lost (W : Nat) (j : Fin W) :
    ¬ PowerRetainedReadProtocol j (powerLostStream j) := by
  sorry

/-- Negative protocol witness: the unknown-din witness violates the retained
protocol at cycle 0 (`din j = .x`). -/
theorem powerRetainedReadProtocol_rejects_unknown_din (W : Nat) [NeZero W]
    (j : Fin W) :
    ¬ PowerRetainedReadProtocol j (powerUnknownDinStream j) := by
  sorry

/-- Concrete `W = 2, j = 0` multi-phase `save -> off -> restore` non-vacuity
witness: the retained-target stream satisfies the protocol, evaluation at
cycle 4 is in mode `.restore` with target cell 0 known `.one` and non-retained
neighbor cell 1 lost `.x`; top observations are `(0, 1)` against the ideal's
`(0, 0)`. -/
theorem power_scoped_nonvacuous :
    PowerRetainedReadProtocol (0 : Fin 2)
        (powerRetainedTargetStream (0 : Fin 2)) ∧
      (((powerCircuit 2).run
          (powerRetainedTargetStream (0 : Fin 2)) 4).mode = .restore) ∧
      (((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) 0).reg = .one ∧
      (((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) 1).reg = .x ∧
      xTopObs (0 : Fin 2)
        ((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 0 ∧
      xTopObs (1 : Fin 2)
        ((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 1 ∧
      xTopObs (0 : Fin 2)
        (powerFreeStreamSpec (0 : Fin 2) false
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 0 ∧
      xTopObs (1 : Fin 2)
        (powerFreeStreamSpec (0 : Fin 2) false
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 0 := by
  sorry

/-- Concrete `xTopObs` limitation witness under the protocol at `W = 2,
j = 0`: on the data-mismatch stream (cycle 0 target `.zero`, thereafter all
`.one`), the circuit detector at cycle 1 returns `.cst false` while the ideal
returns `.cst true`, yet both `xTopObs` observations are 0.  Hence the positive
theorem does NOT establish known 0/1 data-value equality, and `l` is
observationally degenerate. -/
theorem power_scoped_observer_value_mismatch :
    PowerRetainedReadProtocol (0 : Fin 2)
        (powerDataMismatchStream (0 : Fin 2)) ∧
      xDet (((powerCircuit 2).eval
          (powerDataMismatchStream (0 : Fin 2)) 1) 0) = .cst false ∧
      xDet (powerFreeStreamSpec (0 : Fin 2) false
          (powerDataMismatchStream (0 : Fin 2)) 1 0) = .cst true ∧
      xTopObs (0 : Fin 2)
        ((powerCircuit 2).eval
          (powerDataMismatchStream (0 : Fin 2)) 1) = 0 ∧
      xTopObs (0 : Fin 2)
        (powerFreeStreamSpec (0 : Fin 2) false
          (powerDataMismatchStream (0 : Fin 2)) 1) = 0 := by
  sorry

/-- #85 boundary separation witness: the all-known active power stream satisfies
the retained protocol, yet the separate #85 reset-seeded circuit
`xResetInitCircuit` keeps `.x` at target cell `j` for every cycle `1 + l` and
is not recovered at `ε = 0`; the #85 boundary has no power mode/save/off/
restore/retMask machinery and is not a re-skin of the #90 power-retention
recovery. -/
theorem power_scoped_reset_sticky_separation
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    PowerRetainedReadProtocol j (powerActiveKnownStream W) ∧
      (((xResetInitCircuit W).eval
          (fun _ _ => { inValid := .one, inData := .one, outReady := .one })
          (1 + l)) j).reg = .x ∧
      ¬ LatencyRefines (xTopObs j) 0 l
          (xResetInitCircuit W) (xFreeStreamSpec j false) := by
  sorry

/-! ## Headline -/

/-- **Headline.**  Positive zero-error scoped recovery under the retained-only
save plus known-din protocol, paired with protocol-level necessity of both
clauses: omitting the keep clause (known data only) and omitting known data
(keep clause only) each admit a witness stream destroying every sub-unity
scoped claim. -/
theorem power_scoped_retained_recovery_and_clause_necessity
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
        (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKeep (W := W))
            (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false)) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKnownDin j)
            (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false)) := by
  sorry

end SilicaMine.Spec.ScopedPowerRetained.Skeleton
