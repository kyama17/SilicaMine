/-
Stage 0 probe for issue #109: type elaboration of 3–5 candidate first
lemmas (direction A: protocol-scoped positive recovery; direction B: pinned
Yosys netlist × four-state X) plus concrete vacuity witnesses.

This file is an isolated Stage 0 sketch under research/tasks/, NOT a
production module and NOT a frozen contract.  It only imports existing
frozen modules read-only; it defines no production declaration and edits no
existing file.
-/

import SilicaMine.Spec.XResetSync
import SilicaMine.Spec.XSramCollision
import SilicaMine.Spec.XPowerRetention
import SilicaMine.Protocol.SyncFifo

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SilicaMine.Stage0RFC

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-! ## Direction A shared interface (proposed additive relation) -/

/-- Protocol-scoped latency refinement: the frozen `LatencyRefines`
quantifier `∀ inp` is restricted to streams satisfying an explicit protocol
predicate `P`.  This is a *new* relation; the frozen `LatencyRefines` is
never weakened or redefined. -/
def ScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

/-- The frozen X-free ideal is known at every component and cycle: its
observation is always zero, whatever the sampled four-state data. -/
private theorem xFreeStreamSpec_xTopObs_zero_general {W : Nat} (j : Fin W)
    (d : Bool) (inp : Nat → SkidInput4W W) (t : Nat) :
    xTopObs j (xFreeStreamSpec j d inp t) = 0 := by
  cases d <;> rcases hx : (inp t j).inData with _ | _ | _ | _
  all_goals simp [xFreeStreamSpec, xTopObs, xDet, hx]

/-- A single-component observation of a known, flag-clear state is zero. -/
theorem xTopObs_zero_of_known {W : Nat} (j : Fin W) (s : XStateW W)
    (hreg : (s j).reg = .zero ∨ (s j).reg = .one)
    (hu : (s j).underRst = false) (hm : (s j).muxX = false) :
    xTopObs j s = 0 := by
  rcases hreg with h | h <;> simp [xTopObs, xDet, h, hu, hm]

/-! ## Candidate A1 — Reset-synchronizer clean-release scoped recovery -/

/-- Protocol constraint for the reset-synchronizer boundary: the
asynchronous reset is deasserted every cycle (`.one`), no recovery/removal
window event (`nearEdge = false`) occurs, and every functional data lane is a
known bit.  This is a stream predicate, not an unsatisfiable `∀ inp`
hypothesis: concrete clean streams satisfy it. -/
def ResetSyncCleanProtocol {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  (∀ t, (inp t).arstN = .one) ∧
  (∀ t, (inp t).nearEdge = false) ∧
  (∀ t j, (inp t).din j = .zero ∨ (inp t).din j = .one)

private theorem resetSyncLiveFromRel_flags_local {W S : Nat}
    (s : ResetSyncState W S) (i : ResetSyncInput W) (rel : FourState) (j : Fin W) :
    (resetSyncLiveFromRel s i rel j).underRst = false ∧
      (resetSyncLiveFromRel s i rel j).muxX = false := by
  unfold resetSyncLiveFromRel
  by_cases hx : (s.live j).reg = .x
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    cases rel <;> simp [xStep]

private theorem resetSyncStep_live_flags_local {W S : Nat} [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W) :
    ((resetSyncStep s i).live j).underRst = false ∧
      ((resetSyncStep s i).live j).muxX = false := by
  unfold resetSyncStep
  split_ifs <;> exact resetSyncLiveFromRel_flags_local s i _ j

private theorem resetSync_eval_flags {W S : Nat} [NeZero S]
    (inp : Nat → ResetSyncInput W) (n : Nat) (j : Fin W) :
    (((resetSyncCircuit W S).eval inp n) j).underRst = false ∧
      (((resetSyncCircuit W S).eval inp n) j).muxX = false := by
  cases n with
  | zero =>
      simp [SeqCircuit.eval, resetSyncCircuit, resetSyncInit]
  | succ n =>
      have h := resetSyncStep_live_flags_local (W := W) (S := S)
        ((resetSyncCircuit W S).run inp n) (inp n) j
      simpa [SeqCircuit.eval, SeqCircuit.run, resetSyncCircuit] using h

private theorem resetSyncFreeStreamSpec_xTopObs_zero {W : Nat}
    (j : Fin W) (inp : Nat → ResetSyncInput W) (t : Nat) :
    xTopObs j (resetSyncFreeStreamSpec j false inp t) = 0 := by
  simpa [resetSyncFreeStreamSpec] using
    xFreeStreamSpec_xTopObs_zero_general j false
      (fun n => resetSyncToSkidInput (inp n)) t

/-- **A1 first lemma (positive scoped recovery).**  Under the clean-release
protocol `ResetSyncCleanProtocol`, every reset-synchronizer live lane stays
known at every cycle, so the frozen X-free ideal and the circuit observation
agree with zero error at every latency `l`. -/
theorem resetSync_scoped_clean_release_latencyRefines
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    ScopedLatencyRefines (ResetSyncCleanProtocol (W := W)) (xTopObs j) 0 l
      (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro inp hP t
  have hknown := resetSync_clean_release_known W S inp hP.1 hP.2.1 hP.2.2
  have hflags := resetSync_eval_flags (W := W) (S := S) inp (t + l) j
  have hcirc : xTopObs j ((resetSyncCircuit W S).eval inp (t + l)) = 0 :=
    xTopObs_zero_of_known j _ (hknown (t + l) j) hflags.1 hflags.2
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false inp t) = 0 :=
    resetSyncFreeStreamSpec_xTopObs_zero j inp t
  rw [hcirc, hspec]
  norm_num

/-- Generic sharpness wrapper: any protocol predicate that admits the frozen
window witness stream still blocks every sub-unity claim. -/
theorem resetSync_scoped_blocks_if_admits_window
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) (P : (Nat → ResetSyncInput W) → Prop)
    (hbad : P (resetSyncWindowStream (W := W) (S := S) j)) :
    ¬ ScopedLatencyRefines P (xTopObs j) ε l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j
      ((resetSyncCircuit W S).eval
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _
      (resetSyncWindowStream_x_at_eval W S j l)
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) = 0 :=
    resetSyncWindowStream_spec_zero W S j
  have hle := h (resetSyncWindowStream (W := W) (S := S) j) hbad (S + 3)
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Vacuity witness: a concrete clean release stream satisfies the protocol
hypotheses. -/
theorem resetSyncCleanProtocol_witness (W : Nat) :
    ResetSyncCleanProtocol (W := W)
      (fun _ => { arstN := .one, nearEdge := false, din := fun _ => .one }) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- The protocol is a genuine restriction: the frozen window witness stream
violates it at cycle 2 (`nearEdge = true`). -/
theorem resetSyncCleanProtocol_rejects_window (W : Nat) (j : Fin W) :
    ¬ ResetSyncCleanProtocol (W := W)
      (resetSyncWindowStream (W := W) (S := 2) j) := by
  intro hP
  have h2 := hP.2.1 2
  simp [resetSyncWindowStream] at h2

/-! ## Candidate A2 — SRAM R/W-exclusivity scoped recovery -/

/-- Protocol constraint for the sparse SRAM boundary: no same-address
simultaneous asserted read/write collision at any cycle, and every write
data lane is a known bit. -/
def SramExclusiveKnownProtocol {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  (∀ t, ¬ ((inp t).we = .one ∧ (inp t).re = .one ∧
      (inp t).raddr = (inp t).waddr)) ∧
  (∀ t, (inp t).din = .zero ∨ (inp t).din = .one)

private theorem memStep_known_under_exclusive (D : Nat) (s : XStateW D)
    (i : SRAMInput D)
    (hknown : ∀ k, (s k).reg = .zero ∨ (s k).reg = .one)
    (hflags : ∀ k, (s k).underRst = false ∧ (s k).muxX = false)
    (hno : ¬ (i.we = .one ∧ i.re = .one ∧ i.raddr = i.waddr))
    (hdin : i.din = .zero ∨ i.din = .one) :
    (∀ k, ((memStep s i) k).reg = .zero ∨ ((memStep s i) k).reg = .one) ∧
    (∀ k, ((memStep s i) k).underRst = false ∧
      ((memStep s i) k).muxX = false) := by
  have hknown' : ∀ k, (s k).reg = .zero ∨ (s k).reg = .one := hknown
  by_cases hwe : i.we = .one
  · have hnotcol : ¬ (i.re = .one ∧ i.raddr = i.waddr) := by
      intro hcol
      exact hno ⟨hwe, hcol.1, hcol.2⟩
    have hstep : memStep s i = Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re }) := by
      simp [memStep, hwe, hnotcol]
    constructor
    · intro k
      rw [hstep]
      by_cases hk : k = i.waddr
      · subst hk
        rw [Function.update_self]
        have hold := hknown' i.waddr
        rcases hdin with hd | hd
        · rcases hold with h | h <;> simp [xStep, h, hd]
        · rcases hold with h | h <;> simp [xStep, h, hd]
      · rw [Function.update_of_ne hk]
        exact hknown' k
    · intro k
      rw [hstep]
      by_cases hk : k = i.waddr
      · subst hk
        rw [Function.update_self]
        simp [xStep]
      · rw [Function.update_of_ne hk]
        exact hflags k
  · have hstep : memStep s i = s := by simp [memStep, hwe]
    rw [hstep]
    exact ⟨hknown, hflags⟩

private theorem mem_eval_known_under_exclusive (D : Nat)
    (inp : Nat → SRAMInput D) (hP : @SramExclusiveKnownProtocol D inp)
    (t : Nat) (k : Fin D) :
    (((memCircuit D).eval inp t) k).reg = .zero ∨
      (((memCircuit D).eval inp t) k).reg = .one := by
  have hinv : ∀ n : Nat,
      (∀ k, ((memCircuit D).run inp n k).reg = .zero ∨
        ((memCircuit D).run inp n k).reg = .one) ∧
      (∀ k, ((memCircuit D).run inp n k).underRst = false ∧
        ((memCircuit D).run inp n k).muxX = false) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro k; left; simp [memCircuit, SeqCircuit.run]
        · intro k; simp [memCircuit, SeqCircuit.run]
    | succ n ih =>
        simpa [SeqCircuit.run, memCircuit] using
          memStep_known_under_exclusive D _ (inp n) ih.1 ih.2
            (hP.1 n) (hP.2 n)
  have h := (hinv t).1 k
  simpa [SeqCircuit.eval, memCircuit] using h

private theorem mem_eval_flags_under_exclusive (D : Nat)
    (inp : Nat → SRAMInput D) (hP : @SramExclusiveKnownProtocol D inp)
    (t : Nat) (k : Fin D) :
    (((memCircuit D).eval inp t) k).underRst = false ∧
      (((memCircuit D).eval inp t) k).muxX = false := by
  have hinv : ∀ n : Nat,
      (∀ k, ((memCircuit D).run inp n k).reg = .zero ∨
        ((memCircuit D).run inp n k).reg = .one) ∧
      (∀ k, ((memCircuit D).run inp n k).underRst = false ∧
        ((memCircuit D).run inp n k).muxX = false) := by
    intro n
    induction n with
    | zero =>
        constructor
        · intro k; left; simp [memCircuit, SeqCircuit.run]
        · intro k; simp [memCircuit, SeqCircuit.run]
    | succ n ih =>
        simpa [SeqCircuit.run, memCircuit] using
          memStep_known_under_exclusive D _ (inp n) ih.1 ih.2
            (hP.1 n) (hP.2 n)
  have h := (hinv t).2 k
  simpa [SeqCircuit.eval, memCircuit] using h

private theorem memFreeStreamSpec_xTopObs_zero {D : Nat} (a : Fin D)
    (inp : Nat → SRAMInput D) (t : Nat) :
    xTopObs a (memFreeStreamSpec a false inp t) = 0 := by
  simpa [memFreeStreamSpec] using
    xFreeStreamSpec_xTopObs_zero_general a false
      (fun n => sramToSkidInput (inp n)) t

/-- **A2 first lemma (positive scoped recovery).**  Under R/W exclusivity and
known write data, every SRAM cell remains known at every cycle, so the
scoped `LatencyRefines` inequality holds with zero error at every latency. -/
theorem mem_scoped_exclusive_latencyRefines
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    ScopedLatencyRefines (@SramExclusiveKnownProtocol D) (xTopObs a) 0 l
      (memCircuit D) (memFreeStreamSpec a false) := by
  intro inp hP t
  have hflags := mem_eval_flags_under_exclusive D inp hP (t + l) a
  have hcirc : xTopObs a ((memCircuit D).eval inp (t + l)) = 0 :=
    xTopObs_zero_of_known a _ (mem_eval_known_under_exclusive D inp hP (t + l) a)
      hflags.1 hflags.2
  have hspec : xTopObs a (memFreeStreamSpec a false inp t) = 0 :=
    memFreeStreamSpec_xTopObs_zero a inp t
  rw [hcirc, hspec]
  norm_num

/-- Generic sharpness wrapper: admitting the collision witness blocks every
sub-unity scoped claim. -/
theorem mem_scoped_blocks_if_admits_collision
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memCollisionStream a)) :
    ¬ ScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  intro h
  have hcirc : xTopObs a ((memCircuit D).eval (memCollisionStream a) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one a _ (memCollisionStream_reg_x_at_eval D a l)
  have hspec : xTopObs a (memFreeStreamSpec a false (memCollisionStream a) 1) = 0 :=
    memCollisionStream_spec_zero a
  have hle := h (memCollisionStream a) hbad 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Vacuity witness: a write-only known stream satisfies the exclusivity
protocol. -/
theorem sramExclusiveKnownProtocol_witness {D : Nat} (a : Fin D) :
    @SramExclusiveKnownProtocol D
      (fun _ => { waddr := a, raddr := a, we := .one, re := .zero, din := .one }) := by
  refine ⟨?_, ?_⟩ <;> simp

/-- The protocol excludes the frozen collision witness at cycle 0. -/
theorem sramExclusiveKnownProtocol_rejects_collision (D : Nat) [NeZero D]
    (a : Fin D) :
    ¬ @SramExclusiveKnownProtocol D (memCollisionStream a) := by
  intro hP
  exact hP.1 0 (by simp [memCollisionStream])

/-! ## Candidate A3 — Power-retention retained-only scoped recovery -/

/-- Protocol constraint for the power-domain boundary: every functional data
sample is a known bit, and every `save` command retains the target cell `j`
(`keep j = true`). -/
def PowerRetainedReadProtocol {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  (∀ t k, (inp t).din k = .zero ∨ (inp t).din k = .one) ∧
  (∀ t, (inp t).cmd = .save → (inp t).keep j = true)

/-- Target-cell invariant for retained-only power-domain operation: the
target live lane is known and flag-clear, the target shadow lane is known,
and a valid shadow retains the target mask bit; `mode = save` implies a valid
shadow was installed. -/
def PowerTargetInv {W : Nat} (j : Fin W) (s : PowerState W) : Prop :=
  ((s.live j).reg = .zero ∨ (s.live j).reg = .one) ∧
  (s.live j).underRst = false ∧
  (s.live j).muxX = false ∧
  (s.shadow j = .zero ∨ s.shadow j = .one) ∧
  (s.shadowValid = true → s.retMask j = true) ∧
  (s.mode = .save → s.shadowValid = true)

private theorem powerTargetInv_init (W : Nat) (j : Fin W) :
    PowerTargetInv j (powerInit W) := by
  simp [PowerTargetInv, powerInit]

private theorem powerTargetInv_step (W : Nat) (j : Fin W) (s : PowerState W)
    (i : PowerInput W) (hinv : PowerTargetInv j s)
    (hdin : i.din j = .zero ∨ i.din j = .one)
    (hkeep : i.cmd = .save → i.keep j = true) :
    PowerTargetInv j (powerStep W s i) := by
  rcases s with ⟨mode, valid, mask, live, shadow⟩
  rcases i with ⟨cmd, keep, din⟩
  dsimp only at hinv hdin hkeep ⊢
  rcases hinv with ⟨hlive, hu, hm, hsh, hret, hmode⟩
  rcases hlive with hlive | hlive <;> rcases hdin with hdin | hdin <;>
    rcases hsh with hsh | hsh
  all_goals
    cases mode <;> cases cmd
  all_goals
    simp_all [PowerTargetInv, powerStep, powerRetained, xStepW, xStep,
      powerToSkidInput]
  all_goals
    try split_ifs at *
  all_goals
    simp_all [PowerTargetInv, powerStep, powerRetained, xStepW, xStep,
      powerToSkidInput]

private theorem powerTargetInv_run (W : Nat) [NeZero W] (j : Fin W)
    (inp : Nat → PowerInput W) (hP : PowerRetainedReadProtocol j inp) :
    ∀ t, PowerTargetInv j ((powerCircuit W).run inp t) := by
  intro t
  induction t with
  | zero => simpa [SeqCircuit.run, powerCircuit] using powerTargetInv_init W j
  | succ t ih =>
      have hstep := powerTargetInv_step W j ((powerCircuit W).run inp t) (inp t)
        ih (hP.1 t j) (hP.2 t)
      simpa [SeqCircuit.run, powerCircuit] using hstep

private theorem powerFreeStreamSpec_xTopObs_zero {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) (t : Nat) :
    xTopObs j (powerFreeStreamSpec j false inp t) = 0 := by
  simpa [powerFreeStreamSpec] using
    xFreeStreamSpec_xTopObs_zero_general j false
      (fun n => powerToSkidInput (inp n)) t

/-- **A3 first lemma (positive scoped recovery).**  Under retained-only save
protocol and known functional inputs, the target live cell remains known at
every cycle, giving zero-error scoped refinement at every latency. -/
theorem power_scoped_retained_latencyRefines
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    ScopedLatencyRefines (PowerRetainedReadProtocol j) (xTopObs j) 0 l
      (powerCircuit W) (powerFreeStreamSpec j false) := by
  intro inp hP t
  have hk := powerTargetInv_run W j inp hP (t + l)
  unfold PowerTargetInv at hk
  rcases hk with ⟨hlive, hu, hm, _hsh, _hret, _hmode⟩
  have hcirc : xTopObs j ((powerCircuit W).eval inp (t + l)) = 0 := by
    have hzero := xTopObs_zero_of_known j
      (((powerCircuit W).run inp (t + l)).live) hlive hu hm
    simpa [SeqCircuit.eval, powerCircuit] using hzero
  have hspec : xTopObs j (powerFreeStreamSpec j false inp t) = 0 :=
    powerFreeStreamSpec_xTopObs_zero j inp t
  rw [hcirc, hspec]
  norm_num

/-- Generic sharpness wrapper: admitting the non-retained loss witness blocks
every sub-unity scoped claim. -/
theorem power_scoped_blocks_if_admits_lost
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → PowerInput W) → Prop) (hbad : P (powerLostStream j)) :
    ¬ ScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j ((powerCircuit W).eval (powerLostStream j) (4 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (powerLostStream_x_at_eval W j l)
  have hspec : xTopObs j (powerFreeStreamSpec j false (powerLostStream j) 4) = 0 :=
    powerLostStream_spec_zero W j
  have hle := h (powerLostStream j) hbad 4
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Vacuity witness: an all-known active-run stream satisfies the protocol. -/
theorem powerRetainedReadProtocol_witness (W : Nat) (j : Fin W) :
    PowerRetainedReadProtocol j
      (fun _ => { cmd := .run, keep := fun _ => false, din := fun _ => .one }) := by
  refine ⟨?_, ?_⟩
  · intro t k; right; rfl
  · intro t hcmd; simp at hcmd

/-- The protocol excludes the frozen loss witness at cycle 1 (`save` with
`keep j = false`). -/
theorem powerRetainedReadProtocol_rejects_lost (W : Nat) (j : Fin W) :
    ¬ PowerRetainedReadProtocol j (powerLostStream j) := by
  intro hP
  have h := hP.2 1 rfl
  simp [powerLostStream] at h

/-! ## Candidate B1 — Pinned OpenTitan prim_fifo_sync storage `$dff` reset X -/

/-- Local copy of the netlist cell identifier alias (the probe does not need
to import the heavy Paper 8/Yosys proof modules). -/
abbrev NetCellId := String

/-- Pinned image metadata for the adapted OpenTitan `prim_fifo_sync`
(Depth = 2, Width = 8, Pass = 0, Secure = 0, NeverClears = 0). -/
def primFifoD2PinnedJsonSha256 : String :=
  "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"

def primFifoD2PinnedCells : Nat := 49

/-- Pinned register cells in the Yosys 0.71 JSON (`$adff` pointers/under_rst
and the 16-bit `$dff` storage with no reset). -/
def primFifoD2StorageDffCell : NetCellId := "$procdff$143"
def primFifoD2UnderRstCell : NetCellId := "$procdff$150"

/-- Four-state shadow state of the pinned `prim_fifo_sync` image: 2-bit wrap
pointers, one-cycle `under_rst`, and the flat 16-bit storage split into two
8-bit words. -/
structure PrimFifoXShadowState where
  wptr : Fin 2 → FourState
  rptr : Fin 2 → FourState
  underRst : FourState
  mem : Fin 2 → Fin 8 → FourState

/-- Stage-0 reset-branch transition of the pinned image shadow: an asserted
active-low reset (`.zero`) clears the `$adff` pointer/under_rst cells to
their ARST values (`0`, `0`, `1`) while leaving the reset-less `$dff` storage
unchanged.  (The deasserted 4-state transition is frozen at Stage 2.) -/
def primFifoXShadowStep (s : PrimFifoXShadowState) (rst_n : FourState)
    (_i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := fun _ => .zero
      rptr := fun _ => .zero
      underRst := .one
      mem := s.mem }
  else s

/-- **B1 first lemma.**  On the pinned `prim_fifo_sync` image, an X in a
storage `$dff` lane persists across an asserted reset step (the storage has no
reset), while the `$adff` pointers and `under_rst` take their known ARST reset
values. -/
theorem primFifoXShadow_reset_keeps_storage_x
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (lane : Fin 2) (bit : Fin 8) (hx : s.mem lane bit = .x) :
    (primFifoXShadowStep s .zero i).mem lane bit = .x ∧
      (primFifoXShadowStep s .zero i).wptr = (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStep s .zero i).rptr = (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStep s .zero i).underRst = FourState.one := by
  simp [primFifoXShadowStep, hx]

/-- Vacuity witness: a shadow state with a concrete `.x` storage lane and a
known pointer/under_rst satisfies the first-lemma hypothesis. -/
theorem primFifoXShadow_storage_x_witness :
    let s : PrimFifoXShadowState :=
      { wptr := fun _ => .one
        rptr := fun _ => .zero
        underRst := .zero
        mem := fun lane bit => if lane = 0 ∧ bit = 0 then .x else .one }
    s.mem 0 0 = .x ∧
      (primFifoXShadowStep s .zero
        { inValid := true, inData := 0, outReady := false }).mem 0 0 = .x := by
  intro s
  constructor
  · simp [s]
  · exact (primFifoXShadow_reset_keeps_storage_x s _ 0 0 (by simp [s])).1

/-! ## Candidate B2 — Pinned OpenTitan prim_arbiter_ppc mask `$adff` X -/

/-- Pinned image metadata for the adapted OpenTitan `prim_arbiter_ppc`
(N = 4, DW = 32, EnDataPort = 0). -/
def primArbPpcN4PinnedJsonSha256 : String :=
  "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"

def primArbPpcN4PinnedCells : Nat := 18
def primArbPpcMaskAdffCell : NetCellId := "$procdff$71"

/-- Four-state shadow state of the pinned `prim_arbiter_ppc` image: the sole
4-bit rotating mask `$adff` lifted to four-state lanes. -/
structure PpcXShadowState where
  mask : Fin 4 → FourState

def xor4 (a b : FourState) : FourState :=
  or4 (and4 a (not4 b)) (and4 (not4 a) b)

def ppcOrAll (f : Fin 4 → FourState) : FourState :=
  or4 (or4 (f 0) (f 1)) (or4 (f 2) (f 3))

def ppcPrefixOr (f : Fin 4 → FourState) (i : Fin 4) : FourState :=
  if i.val = 0 then f 0
  else if i.val = 1 then or4 (f 0) (f 1)
  else if i.val = 2 then or4 (or4 (f 0) (f 1)) (f 2)
  else or4 (or4 (or4 (f 0) (f 1)) (f 2)) (f 3)

/-- Four-state analogue of `arbReq`: masked request with zero-mask fallback,
using frozen `and4`/`not4`/`mux4`. -/
def ppcArbReqX (s : PpcXShadowState) (req : Fin 4 → FourState) :
    Fin 4 → FourState :=
  let masked : Fin 4 → FourState := fun i => and4 (s.mask i) (req i)
  let zeroCond : FourState := not4 (ppcOrAll masked)
  fun i => mux4 zeroCond (req i) (masked i)

/-- Four-state analogue of the mask update before the async reset. -/
def ppcMaskNextX (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  let p := ppcPrefixOr (ppcArbReqX s req)
  let v := ppcOrAll req
  let shift : Fin 4 → FourState := fun i =>
    if h : i.val = 0 then .zero else p ⟨i.val - 1, by have := i.2; omega⟩
  fun i =>
    mux4 (and4 v ready) (shift i)
      (mux4 (and4 v (not4 ready)) (p i) (s.mask i))

/-- Four-state shadow step of the pinned arbiter: active-low async reset
branch merged lane-wise with frozen `mux4`. -/
def ppcXStep (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState) : PpcXShadowState :=
  { mask := fun i => mux4 rst_n (ppcMaskNextX s req ready i) .zero }

/-- **B2 first lemma.**  On the pinned `prim_arbiter_ppc` image, an asserted
reset clears an X in the mask `$adff` lanes to known zero (its `ARST_VALUE =
0000`), while a deasserted reset leaves the four-state mask update
`ppcMaskNextX` in place. -/
theorem primArbPpcXShadow_reset_clears_mask_x
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState) :
    (∀ i, (ppcXStep s .zero req ready).mask i = .zero) ∧
      (∀ i, (ppcXStep s .one req ready).mask i =
        ppcMaskNextX s req ready i) := by
  constructor <;> intro i <;> simp [ppcXStep, mux4]

/-- Vacuity witness: starting from an all-X mask with an all-one request and
known ready under asserted reset yields a concrete known-zero mask, and with
deasserted reset + backpressure (`ready = .zero`) a lane X is preserved. -/
theorem primArbPpcXShadow_reset_witness :
    let s : PpcXShadowState := { mask := fun _ => .x }
    let req : Fin 4 → FourState := fun _ => .one
    (∀ i, (ppcXStep s .zero req .one).mask i = .zero) ∧
      (ppcXStep s .one req .zero).mask 0 = .x := by
  intro s req
  constructor
  · intro i
    exact (primArbPpcXShadow_reset_clears_mask_x s req .one).1 i
  · simp [s, req, ppcXStep, ppcMaskNextX, ppcOrAll, ppcPrefixOr, ppcArbReqX,
      and4, or4, not4, mux4]

end SilicaMine.Stage0RFC
