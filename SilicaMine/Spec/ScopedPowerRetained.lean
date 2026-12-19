import SilicaMine.Spec.XPowerRetention
import SilicaMine.Spec.XResetSticky
import SilicaMine.Spec.XStickyLatency
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Core.LatencyRefinement

/-!
# Scoped power-retention retained-only + known-din latency recovery (issue #114)

Additive artifact-library extension (`REFORMALIZATION`) of the frozen #90
multi-phase `save -> off -> restore` power-domain boundary (`XPowerRetention`),
the frozen #85 reset-seeded boundary (`XResetSticky`), the frozen #73
observer/ideal (`XStickyLatency`), the frozen #27 `LatencyRefines` relation and
the frozen #14/#53 X-state layer.  No frozen definition, theorem, boundary
module, generated file or checked-in data is edited.

This module adds only the uniquely named protocol-scoped relation
`PowerScopedLatencyRefines`, its interface laws (conservativity over frozen
`LatencyRefines`, transport, error monotonicity, and the correct
*contravariant* protocol monotonicity with a kernel regression witness against
the reversed orientation), a positive multi-cycle target-cell invariant
(`PowerTargetInv`) giving zero-error scoped recovery under
`PowerRetainedReadProtocol`, and clause-wise necessity/sharpness for both
protocol clauses (keep-on-save via frozen `powerLostStream`, known-din via
`powerUnknownDinStream`).

Observer caveat: frozen `xTopObs` maps only a `.top` verdict to 1 and known /
flag-clear states to 0; it does not test equality of known `0`/`1` data
values.  Both sides observe 0 under the positive theorem, so the shift `l` is
arbitrary but observationally degenerate.  No real power-domain timing, analog
retention physics, cycle-cost equality or known-bit value equality is claimed;
data-value equality is false under the protocol (concrete mismatch witness
below).  The #85 reset-seeded circuit has no power mode/save/off/restore/retMask
machinery and is not recovered under the same all-known active power stream,
keeping the boundaries distinct.  No external publication or
artifact-v1.6/Zenodo/alphaXiv metadata change is made.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained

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

/-! ## Private proof leaves -/

/-- A known target cell with both detector flags clear is observed as 0 by
`xTopObs`. -/
private lemma powerScoped_obs_zero_of_known {W : Nat} (j : Fin W) (s : XStateW W)
    (hreg : (s j).reg = .zero ∨ (s j).reg = .one)
    (hflags : (s j).underRst = false ∧ (s j).muxX = false) :
    xTopObs j s = 0 := by
  rcases hreg with h | h <;>
    simp [xTopObs, xDet, h, hflags.1, hflags.2]

/-- The transported frozen X-free ideal yields a known bit at every observed
cell `k` (target `j` or another cell), so `xTopObs k` observes 0. -/
private lemma powerFreeStreamSpec_xTopObs_zero {W : Nat} (k j : Fin W) (d : Bool)
    (inp : Nat → PowerInput W) (t : Nat) :
    xTopObs k (powerFreeStreamSpec j d inp t) = 0 := by
  change xTopObs k (xFreeStreamSpec j d (fun n => powerToSkidInput (inp n)) t) = 0
  by_cases hkj : k = j
  · subst hkj
    set b : Bool := match (inp t).din k with
      | .one => true
      | .zero => false
      | _ => d
    have hval : (xFreeStreamSpec k d (fun n => powerToSkidInput (inp n)) t) k =
        { reg := if b then .one else .zero, underRst := false, muxX := false } := by
      simp [xFreeStreamSpec, b, powerToSkidInput]
      rfl
    simp only [xTopObs, hval, xDet]
    cases b <;> simp
  · have hval : (xFreeStreamSpec j d (fun n => powerToSkidInput (inp n)) t) k =
        { reg := .zero, underRst := false, muxX := false } := by
      simp [xFreeStreamSpec, hkj]
    simp [xTopObs, xDet, hval]

/-! ## Interface conservativity and monotonicity laws -/

theorem powerScoped_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    PowerScopedLatencyRefines (@PowerUnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F := by
  constructor
  · intro h inp t
    exact h inp rfl t
  · intro h inp _ t
    exact h inp t

theorem powerScoped_of_latencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    PowerScopedLatencyRefines P obs ε l C F := by
  intro inp _ t
  exact h inp t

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
  intro inp hQ t
  exact h inp (hQP inp hQ) t

theorem powerScoped_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    PowerScopedLatencyRefines P obs ε' l C F := by
  intro inp hP t
  exact le_trans (h inp hP t) hε

/-! ## Positive multi-cycle invariant and zero-error recovery -/

private lemma powerTargetInv_init (W : Nat) (j : Fin W) :
    PowerTargetInv j (powerInit W) := by
  simp [PowerTargetInv, powerInit]

private lemma powerTargetInv_step (W : Nat) (j : Fin W) (s : PowerState W)
    (i : PowerInput W) (hinv : PowerTargetInv j s)
    (hdin : ∀ k, i.din k = .zero ∨ i.din k = .one)
    (hkeep : i.cmd = .save → i.keep j = true) :
    PowerTargetInv j (powerStep W s i) := by
  rcases s with ⟨mode, valid, mask, live, shadow⟩
  rcases i with ⟨cmd, keep, din⟩
  dsimp only [PowerTargetInv] at hinv ⊢
  obtain ⟨hreg, hrst, hmux, hsh, hvalidmask, hsavevalid⟩ := hinv
  cases mode <;> cases cmd
  · -- active, run
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hreg with h | h <;> rcases hdin j with hd | hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        left; simpa using hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        right; simpa using hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        left; simpa using hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        right; simpa using hd
    · simp [powerStep, xStepW, xStep]
    · simp [powerStep, xStepW, xStep]
    · simpa [powerStep] using hsh
    · simpa [powerStep] using hvalidmask
    · simp [powerStep]
  · -- active, save
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [powerStep] using hreg
    · simpa [powerStep] using hrst
    · simpa [powerStep] using hmux
    · simpa [powerStep] using hreg
    · simpa [powerStep] using (hkeep rfl)
    · simp [powerStep]
  · -- active, off: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩
  · -- active, restore: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩
  · -- save, run: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask,
      by simpa [powerStep] using hsavevalid⟩
  · -- save, save: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask,
      by simpa [powerStep] using hsavevalid⟩
  · -- save, off
    have hvalid : valid = true := hsavevalid rfl
    have hmask : mask j = true := hvalidmask hvalid
    have hret : powerRetained
        (⟨.save, valid, mask, live, shadow⟩ : PowerState W) j := by
      simp [powerRetained, hvalid, hmask]
    have hlive : (if powerRetained
          (⟨.save, valid, mask, live, shadow⟩ : PowerState W) j
        then live j else { reg := .x, underRst := false, muxX := false }) = live j := by
      simp [hret]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [powerStep, hlive] using hreg
    · simpa [powerStep, hlive] using hrst
    · simpa [powerStep, hlive] using hmux
    · simpa [powerStep] using hsh
    · simpa [powerStep] using hvalidmask
    · simp [powerStep]
  · -- save, restore: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask,
      by simpa [powerStep] using hsavevalid⟩
  · -- off, run: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩
  · -- off, save: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩
  · -- off, off: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩
  · -- off, restore
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hret : powerRetained
          (⟨.off, valid, mask, live, shadow⟩ : PowerState W) j
      · simp [powerStep, hret, hsh]
      · simp [powerStep, hret, hreg]
    · by_cases hret : powerRetained
          (⟨.off, valid, mask, live, shadow⟩ : PowerState W) j <;>
        simp [powerStep, hret, hrst]
    · by_cases hret : powerRetained
          (⟨.off, valid, mask, live, shadow⟩ : PowerState W) j <;>
        simp [powerStep, hret, hmux]
    · simpa [powerStep] using hsh
    · simpa [powerStep] using hvalidmask
    · simp [powerStep]
  · -- restore, run
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hreg with h | h <;> rcases hdin j with hd | hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        left; simpa using hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        right; simpa using hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        left; simpa using hd
      · simp [powerStep, xStepW, xStep, powerToSkidInput, h]
        right; simpa using hd
    · simp [powerStep, xStepW, xStep]
    · simp [powerStep, xStepW, xStep]
    · simpa [powerStep] using hsh
    · simpa [powerStep] using hvalidmask
    · simp [powerStep]
  · -- restore, save: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask,
      by simp [powerStep]⟩
  · -- restore, off: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩
  · -- restore, restore: unchanged
    exact ⟨by simpa [powerStep] using hreg, by simpa [powerStep] using hrst,
      by simpa [powerStep] using hmux, by simpa [powerStep] using hsh,
      by simpa [powerStep] using hvalidmask, by simp [powerStep]⟩

/-- Multi-cycle target-cell invariant along `powerCircuit.run`: under the
retained-only save plus known-din protocol, `PowerTargetInv` holds at every
cycle.  The one-step preservation splits the 16 mode × command branches and
consumes both protocol clauses. -/
theorem powerScoped_retained_run_invariant
    (W : Nat) [NeZero W] (j : Fin W) (inp : Nat → PowerInput W)
    (hP : PowerRetainedReadProtocol j inp) :
    ∀ t : Nat, PowerTargetInv j ((powerCircuit W).run inp t) := by
  intro t
  induction t with
  | zero =>
      simpa [SeqCircuit.run, powerCircuit] using powerTargetInv_init W j
  | succ t ih =>
      simp only [SeqCircuit.run, powerCircuit]
      exact powerTargetInv_step W j _ (inp t) ih
        (fun k => hP.1 t k) (fun h => hP.2 t h)

/-- **Positive scoped recovery (Stage 0 first lemma retained as a leaf).**
Under the retained-only save plus known-din protocol, the target live cell
remains known at every cycle for every `W, j, l`, so the scoped
`LatencyRefines` inequality holds with zero error at every latency shift. -/
theorem power_scoped_retained_latencyRefines
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol j)
      (xTopObs j) 0 l (powerCircuit W) (powerFreeStreamSpec j false) := by
  intro inp hP t
  have hinv := powerScoped_retained_run_invariant W j inp hP (t + l)
  have hcirc : xTopObs j ((powerCircuit W).eval inp (t + l)) = 0 := by
    simpa [SeqCircuit.eval, powerCircuit] using
      powerScoped_obs_zero_of_known j (((powerCircuit W).run inp (t + l)).live)
        hinv.1 ⟨hinv.2.1, hinv.2.2.1⟩
  have hideal : xTopObs j (powerFreeStreamSpec j false inp t) = 0 :=
    powerFreeStreamSpec_xTopObs_zero j j false inp t
  rw [hcirc, hideal]
  norm_num

/-! ## Sharpness and clause-wise necessity -/

/-- Sharpness for the keep clause: any protocol predicate admitting the #90
non-retained loss witness stream blocks every sub-unity scoped claim. -/
theorem power_scoped_blocks_if_admits_lost
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop) (hbad : P (powerLostStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  intro h
  have hle := h (powerLostStream j) hbad 4
  have hcirc : xTopObs j
      ((powerCircuit W).eval (powerLostStream j) (4 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (powerLostStream_x_at_eval W j l)
  have hspec : xTopObs j
      (powerFreeStreamSpec j false (powerLostStream j) 4) = 0 :=
    powerLostStream_spec_zero W j
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Persistence of the cycle-0 unknown-din sample taint at target cell `j` to
every evaluation cycle `1 + l`, via #90 `power_x_sticky_persistence`. -/
theorem powerUnknownDinStream_reg_x_at_eval
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((powerCircuit W).eval (powerUnknownDinStream j) (1 + l)) j).reg = .x := by
  have h1 : (((powerCircuit W).eval (powerUnknownDinStream j) 1) j).reg = .x := by
    simp [SeqCircuit.eval, SeqCircuit.run, powerCircuit, powerStep, powerInit,
      powerUnknownDinStream, xStepW, xStep, powerToSkidInput]
  exact power_x_sticky_persistence W (powerUnknownDinStream j) 1 l j h1

/-- The transported frozen ideal observes 0 at cycle 1 on the unknown-din
witness stream (cycle 1 is an all-known active run). -/
theorem powerUnknownDinStream_spec_zero {W : Nat} (j : Fin W) :
    xTopObs j (powerFreeStreamSpec j false (powerUnknownDinStream j) 1) = 0 :=
  powerFreeStreamSpec_xTopObs_zero j j false (powerUnknownDinStream j) 1

/-- Sharpness for the known-din clause: any protocol predicate admitting
`powerUnknownDinStream j` blocks every sub-unity scoped claim. -/
theorem power_scoped_blocks_if_admits_unknown_din
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop)
    (hbad : P (powerUnknownDinStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  intro h
  have hle := h (powerUnknownDinStream j) hbad 1
  have hcirc : xTopObs j
      ((powerCircuit W).eval (powerUnknownDinStream j) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (powerUnknownDinStream_reg_x_at_eval W j l)
  have hspec : xTopObs j
      (powerFreeStreamSpec j false (powerUnknownDinStream j) 1) = 0 :=
    powerUnknownDinStream_spec_zero j
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Sharpness consistency across protocol inclusion for the keep-clause
witness: if `P` admits `powerLostStream j` and `P ⊆ Q`, then `Q` blocks every
sub-unity scoped claim. -/
theorem power_scoped_blocks_mono_wider_protocol
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → PowerInput W) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (powerLostStream j)) :
    ¬ PowerScopedLatencyRefines Q (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) :=
  power_scoped_blocks_if_admits_lost W j l hε Q (hPQ _ hbad)

/-- Sharpness consistency across protocol inclusion for the unknown-din
witness. -/
theorem power_scoped_blocks_mono_wider_protocol_unknown_din
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → PowerInput W) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (powerUnknownDinStream j)) :
    ¬ PowerScopedLatencyRefines Q (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) :=
  power_scoped_blocks_if_admits_unknown_din W j l hε Q (hPQ _ hbad)

/-- Clause isolation for the #90 loss witness: it satisfies the known-din
clause on every cycle, violates the keep clause at cycle 1 (a `save` with
`keep j = false`), and has the concrete cycle-1 fields. -/
theorem powerLostStream_clauses {W : Nat} (j : Fin W) :
    PowerProtocolWithoutKeep (powerLostStream j) ∧
    ¬ PowerSaveKeeps j (powerLostStream j) ∧
    (powerLostStream j 1).cmd = .save ∧
    (powerLostStream j 1).keep j = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t k
    rcases t with _ | _ | _ | _ | t <;> simp [powerLostStream]
  · intro h
    have h1 := h 1 (by simp [powerLostStream])
    simp [powerLostStream] at h1
  · simp [powerLostStream]
  · simp [powerLostStream]

/-- Clause isolation for the unknown-din witness: it satisfies the keep clause
vacuously (no `save` command), violates known data at cycle 0 with
`din j = .x`. -/
theorem powerUnknownDinStream_clauses {W : Nat} (j : Fin W) :
    PowerSaveKeeps j (powerUnknownDinStream j) ∧
    ¬ PowerDinKnown (powerUnknownDinStream j) ∧
    (powerUnknownDinStream j 0).din j = .x := by
  refine ⟨?_, ?_, ?_⟩
  · intro t h
    by_cases ht : t = 0 <;> simp [powerUnknownDinStream, ht] at h
  · intro h
    have h0 := h 0 j
    simp [powerUnknownDinStream] at h0
  · simp [powerUnknownDinStream]

/-- Protocol-level keep clause necessity: omitting the keep clause (known data
only) admits `powerLostStream j` and destroys every sub-unity scoped claim. -/
theorem power_scoped_drops_keep_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    PowerProtocolWithoutKeep (powerLostStream j) ∧
    ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKeep (W := W))
        (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false) := by
  refine ⟨(powerLostStream_clauses j).1, ?_⟩
  exact power_scoped_blocks_if_admits_lost W j l hε
    (PowerProtocolWithoutKeep (W := W)) (powerLostStream_clauses j).1

/-- Protocol-level known-din clause necessity: omitting known data (keep clause
only) admits `powerUnknownDinStream j` and destroys every sub-unity scoped
claim. -/
theorem power_scoped_drops_known_din_counterexample
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    PowerProtocolWithoutKnownDin j (powerUnknownDinStream j) ∧
    ¬ PowerScopedLatencyRefines (PowerProtocolWithoutKnownDin j)
        (xTopObs j) ε l (powerCircuit W) (powerFreeStreamSpec j false) := by
  refine ⟨(powerUnknownDinStream_clauses j).1, ?_⟩
  exact power_scoped_blocks_if_admits_unknown_din W j l hε
    (PowerProtocolWithoutKnownDin j) (powerUnknownDinStream_clauses j).1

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
  refine ⟨?_, power_scoped_retained_latencyRefines W j l, ?_⟩
  · intro inp h
    exact h.1
  · exact power_scoped_blocks_if_admits_lost W j l (ε := 0) (by norm_num)
      (PowerKnownDinOnlyProtocol j) (powerLostStream_clauses j).1

/-! ## Vacuity, negative, multi-phase, observer-limitation and #85 separation -/

/-- Vacuity witness: the concrete all-known active-run stream satisfies the
retained protocol. -/
theorem powerRetainedReadProtocol_witness (W : Nat) (j : Fin W) :
    PowerRetainedReadProtocol j (powerActiveKnownStream W) := by
  constructor
  · intro t k
    right
    rfl
  · intro t h
    simp [powerActiveKnownStream] at h

/-- Negative protocol witness: the frozen #90 loss stream violates the
retained protocol at cycle 1 (`save` with `keep j = false`). -/
theorem powerRetainedReadProtocol_rejects_lost (W : Nat) (j : Fin W) :
    ¬ PowerRetainedReadProtocol j (powerLostStream j) := by
  intro h
  exact (powerLostStream_clauses j).2.1 h.2

/-- Negative protocol witness: the unknown-din witness violates the retained
protocol at cycle 0 (`din j = .x`). -/
theorem powerRetainedReadProtocol_rejects_unknown_din (W : Nat) [NeZero W]
    (j : Fin W) :
    ¬ PowerRetainedReadProtocol j (powerUnknownDinStream j) := by
  intro h
  exact (powerUnknownDinStream_clauses j).2.1 h.1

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
  have hP : PowerRetainedReadProtocol (0 : Fin 2)
      (powerRetainedTargetStream (0 : Fin 2)) := by
    constructor
    · intro t k
      rcases t with _ | _ | _ | _ | t <;> simp [powerRetainedTargetStream]
    · intro t h
      rcases t with _ | _ | _ | _ | t <;>
        simp [powerRetainedTargetStream] at h ⊢
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [powerCircuit, SeqCircuit.run, powerStep, powerRetainedTargetStream,
      powerInit, powerRetained, xStepW, xStep]
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep,
      powerRetainedTargetStream, powerInit, powerRetained, xStepW, xStep,
      powerToSkidInput]
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep,
      powerRetainedTargetStream, powerInit, powerRetained, xStepW, xStep,
      powerToSkidInput]
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep,
      powerRetainedTargetStream, powerInit, powerRetained, xStepW, xStep,
      xTopObs, xDet, powerToSkidInput]
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep,
      powerRetainedTargetStream, powerInit, powerRetained, xStepW, xStep,
      xTopObs, xDet, powerToSkidInput]
  · exact powerFreeStreamSpec_xTopObs_zero (0 : Fin 2) (0 : Fin 2) false _ 4
  · exact powerFreeStreamSpec_xTopObs_zero (1 : Fin 2) (0 : Fin 2) false _ 4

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
  have hP : PowerRetainedReadProtocol (0 : Fin 2)
      (powerDataMismatchStream (0 : Fin 2)) := by
    constructor
    · intro t k
      by_cases ht : t = 0
      · subst ht
        by_cases hk : k = (0 : Fin 2)
        · subst hk; simp [powerDataMismatchStream]
        · simp [powerDataMismatchStream, hk]
      · simp [powerDataMismatchStream, ht]
    · intro t h
      by_cases ht : t = 0 <;> simp [powerDataMismatchStream, ht] at h
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · simp [SeqCircuit.eval, SeqCircuit.run, powerCircuit, powerStep,
      powerDataMismatchStream, powerInit, xStepW, xStep, powerToSkidInput,
      xDet]
  · simp [powerFreeStreamSpec, xFreeStreamSpec, xDet, powerToSkidInput,
      powerDataMismatchStream]
  · simp [SeqCircuit.eval, SeqCircuit.run, powerCircuit, powerStep,
      powerDataMismatchStream, powerInit, xStepW, xStep, xTopObs, xDet,
      powerToSkidInput]
  · exact powerFreeStreamSpec_xTopObs_zero (0 : Fin 2) (0 : Fin 2) false
      (powerDataMismatchStream (0 : Fin 2)) 1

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
  refine ⟨powerRetainedReadProtocol_witness W j, ?_, ?_⟩
  · exact xResetInit_eval_reg_x_all W
      (fun _ _ => { inValid := .one, inData := .one, outReady := .one }) l j
  · exact xResetRelease_blocks_latencyRefines W j l (by norm_num)

/-! ## Headline -/

/-- **Headline.**  Positive zero-error scoped recovery under the retained-only
save plus known-din protocol, paired with protocol-level necessity of both
clauses: omitting the keep clause (known data only) and omitting known data
(keep clause only) each provide a witness stream destroying every sub-unity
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
  refine ⟨power_scoped_retained_latencyRefines W j l, ?_, ?_⟩
  · intro ε hε
    exact (power_scoped_drops_keep_counterexample W j l
      (ε := ε) hε).2
  · intro ε hε
    exact (power_scoped_drops_known_din_counterexample W j l
      (ε := ε) hε).2

end SilicaMine.Spec.ScopedPowerRetained
