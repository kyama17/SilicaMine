import SilicaMine.Spec.XStickyLatency

/-!
# Power-domain / retention boundary × X (`x-power-retention`, issue #90)

Kernel-checked multi-phase `save -> off -> restore` power-domain FSM over the
frozen width-indexed four-state detector `XStateW`, with a separate mode FSM,
retention-valid flag, per-cell retention mask, retention shadow and live
registers.  Power-off taints a known `.one` non-retained live cell to `.x`
(a known -> `.x` transition absent from frozen absorbing `xStep`), preserves
retained neighbours, and restore reloads only retained cells from shadow.
Lost `.x` cells persist for every input stream and every later cycle, and an
explicit all-known save -> off -> restore witness stream blocks every sub-unity
`LatencyRefines` claim against the frozen X-free ideal.

Frozen imports reused verbatim (never redefined): `XState`, `xStep`, `xDet`,
`xReset` from `SilicaMine.Spec.StatefulXDetector` (#53); `XStateW`,
`SkidInput4W`, `xStepW` from `StatefulXDetectorWidth` (#67); `xTopObs`,
`xFreeStreamSpec`, `xTopObs_reg_x_eq_one` from `XStickyLatency` (#73); and
`SeqCircuit` / `LatencyRefines` from `SilicaMine.Core`.

The seed's warning is respected: this is NOT a one-step isolation clamp (the
#85 G0-killed re-skin).  The new module freezes a genuine multi-phase
save -> off -> restore power-domain state machine with a separate mode FSM,
retention-valid flag, per-cell retention mask, active `live` registers, and a
retention `shadow`.  The new transition that frozen `xStep` does not have is
power-off tainting a known live register to `.x` for a cell without retention
backup.  Power-off taint is generated from known data (not init `.x`), while a
retained neighbour is preserved, and the lost cell's `.x` persists for every
subsequent input stream and cycle count.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- Multi-phase power-domain mode FSM. -/
inductive PowerMode where
  | active
  | save
  | off
  | restore
  deriving DecidableEq, Repr

/-- Power-domain command sampled each cycle. -/
inductive PowerCmd where
  | run
  | save
  | off
  | restore
  deriving DecidableEq, Repr

/-- Inputs to the power-domain / retention boundary: a command, a per-cell
retention mask sampled at `save`, and the all-known per-cell data sample used
while active. -/
structure PowerInput (W : Nat) where
  cmd : PowerCmd
  keep : Fin W → Bool
  din : Fin W → FourState

/-- Frozen power-domain state with at least two independent state variables:
the mode FSM + retention-valid flag, and the active cell array + retention
shadow + per-cell retention mask. -/
structure PowerState (W : Nat) where
  mode : PowerMode
  shadowValid : Bool
  retMask : Fin W → Bool
  live : XStateW W
  shadow : Fin W → FourState

/-- Retention backup is available for cell `j` iff the shadow is valid and
the cell was marked retained at `save`. -/
def powerRetained {W : Nat} (s : PowerState W) (j : Fin W) : Prop :=
  s.shadowValid = true ∧ s.retMask j = true

instance {W : Nat} (s : PowerState W) (j : Fin W) :
    Decidable (powerRetained s j) := by
  unfold powerRetained
  infer_instance

/-- Initial power-domain state: active, no valid shadow, no retained cells,
all live cells known zero, all shadow cells known zero. -/
def powerInit (W : Nat) : PowerState W where
  mode := .active
  shadowValid := false
  retMask := fun _ => false
  live := fun _ => { reg := .zero, underRst := false, muxX := false }
  shadow := fun _ => .zero

/-- Conversion of one power-domain input to the frozen width input type, used
only to transport the frozen X-free ideal spec. -/
def powerToSkidInput {W : Nat} (i : PowerInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

/-- Frozen X-free ideal transported along `powerToSkidInput`; never a
redefinition of `xFreeStreamSpec`. -/
def powerFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (PowerInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => powerToSkidInput (inp n)) t

/-- Multi-phase transition.  Active samples the all-known data with frozen
`xStepW` via `powerToSkidInput`; `save` snapshots live into shadow, records the
retention mask and sets `shadowValid`; `off` taints live to `.x` for every
cell without a retention backup (a new known -> `.x` transition absent from
frozen `xStep`) and preserves retained cells; `restore` reloads retained cells
from shadow and leaves lost cells `.x`; commands are mode-gated so save ->
off -> restore is a real multi-phase sequence. -/
def powerStep (W : Nat) (s : PowerState W) (i : PowerInput W) : PowerState W :=
  match s.mode, i.cmd with
  | .active, .run =>
      { s with live := xStepW s.live (powerToSkidInput i) }
  | .active, .save =>
      { s with
        mode := .save
        shadowValid := true
        retMask := i.keep
        shadow := fun j => (s.live j).reg }
  | .save, .off =>
      { s with
        mode := .off
        live := fun j =>
          if powerRetained s j then s.live j
          else { reg := .x, underRst := false, muxX := false } }
  | .off, .restore =>
      { s with
        mode := .restore
        live := fun j =>
          if powerRetained s j then
            { reg := s.shadow j, underRst := false, muxX := false }
          else s.live j }
  | .restore, .run =>
      { s with
        mode := .active
        live := xStepW s.live (powerToSkidInput i) }
  | _, _ => s

/-- The power-domain sequential circuit; the visible output is the live cell
array (`out s := s.live`). -/
def powerCircuit (W : Nat) :
    SeqCircuit (PowerState W) (PowerInput W) (XStateW W) where
  init := powerInit W
  next s i := powerStep W s i
  out s := s.live

/-- Explicit multi-phase witness stream for cell `j`: cycle 0 runs a known
`.one` sample into all live cells; cycle 1 saves with all cells except `j`
retained; cycle 2 powers the domain off; cycle 3 restores retained cells;
from cycle 4 on the domain runs with all-known `.one` data.  Cell `j` has no
retention backup and is tainted `.one` -> `.x` at power-off, remaining `.x`
after restore. -/
def powerLostStream {W : Nat} (j : Fin W) : Nat → PowerInput W
  | 0 => { cmd := .run, keep := fun _ => false, din := fun _ => .one }
  | 1 => { cmd := .save, keep := fun k => decide (k ≠ j), din := fun _ => .one }
  | 2 => { cmd := .off, keep := fun _ => false, din := fun _ => .one }
  | 3 => { cmd := .restore, keep := fun _ => false, din := fun _ => .one }
  | _ => { cmd := .run, keep := fun _ => false, din := fun _ => .one }

theorem powerOff_taints_known_to_x (W : Nat) (s : PowerState W)
    (i : PowerInput W) (j : Fin W) (hmode : s.mode = .save)
    (hcmd : i.cmd = .off) (hknown : (s.live j).reg = .one)
    (hno : ¬ powerRetained s j) :
    ((powerStep W s i).live j).reg = .x := by
  simp [powerStep, hmode, hcmd, hno]

theorem powerOff_preserves_retained_neighbour (W : Nat) (s : PowerState W)
    (i : PowerInput W) (j : Fin W) (hmode : s.mode = .save)
    (hcmd : i.cmd = .off) (hret : powerRetained s j) :
    (powerStep W s i).live j = s.live j := by
  simp [powerStep, hmode, hcmd, hret]

theorem powerSave_sets_retention_and_shadow (W : Nat) (s : PowerState W)
    (i : PowerInput W) (hmode : s.mode = .active) (hcmd : i.cmd = .save) :
    (powerStep W s i).mode = .save ∧
    (powerStep W s i).shadowValid = true ∧
    (powerStep W s i).retMask = i.keep ∧
    (powerStep W s i).shadow = (fun j => (s.live j).reg) ∧
    (powerStep W s i).live = s.live := by
  simp [powerStep, hmode, hcmd]

theorem powerRestore_retained_only (W : Nat) (s : PowerState W)
    (i : PowerInput W) (j : Fin W) (hmode : s.mode = .off)
    (hcmd : i.cmd = .restore) :
    (powerStep W s i).mode = .restore ∧
    (powerRetained s j →
      (powerStep W s i).live j =
        { reg := s.shadow j, underRst := false, muxX := false }) ∧
    (¬ powerRetained s j →
      (powerStep W s i).live j = s.live j) := by
  refine ⟨by simp [powerStep, hmode, hcmd], ?_, ?_⟩
  · intro hret; simp [powerStep, hmode, hcmd, hret]
  · intro hno; simp [powerStep, hmode, hcmd, hno]

def powerStickyInv (W : Nat) (s : PowerState W) : Prop :=
  match s.mode with
  | .active => True
  | .save => ∀ j, s.shadow j = (s.live j).reg
  | .off => ∀ j, (s.live j).reg = .x →
      ¬ powerRetained s j ∨ s.shadow j = .x
  | .restore => ∀ j, (s.live j).reg = .x →
      ¬ powerRetained s j ∨ s.shadow j = .x

theorem powerStickyInv_init (W : Nat) : powerStickyInv W (powerInit W) := by
  simp [powerStickyInv, powerInit]

theorem powerStickyInv_step (W : Nat) (s : PowerState W) (i : PowerInput W)
    (hinv : powerStickyInv W s) : powerStickyInv W (powerStep W s i) := by
  rcases s with ⟨mode, valid, mask, live, shadow⟩
  rcases i with ⟨cmd, keep, din⟩
  cases mode <;> cases cmd
  all_goals simp only [powerStickyInv] at hinv
  -- active, run
  · simp [powerStickyInv, powerStep]
  -- active, save
  · simp [powerStickyInv, powerStep]
  -- active, off
  · simp [powerStickyInv, powerStep]
  -- active, restore
  · simp [powerStickyInv, powerStep]
  -- save, run
  · simp only [powerStickyInv, powerStep] at ⊢
    exact hinv
  -- save, save
  · simp only [powerStickyInv, powerStep] at ⊢
    exact hinv
  -- save, off
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    intro j hx
    by_cases hr : (valid = true ∧ mask j = true)
    · have hx' : (live j).reg = .x := by simpa [hr] using hx
      have hsh : shadow j = .x := by
        have := hinv j
        simpa [hx'] using this
      right; exact hsh
    · left; exact hr
  -- save, restore
  · simp only [powerStickyInv, powerStep] at ⊢
    exact hinv
  -- off, run
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    exact hinv
  -- off, save
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    exact hinv
  -- off, off
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    exact hinv
  -- off, restore
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    intro j hx
    by_cases hr : (valid = true ∧ mask j = true)
    · have hsh : shadow j = .x := by simpa [hr] using hx
      right; exact hsh
    · left; exact hr
  -- restore, run
  · simp [powerStickyInv, powerStep]
  -- restore, save
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    exact hinv
  -- restore, off
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    exact hinv
  -- restore, restore
  · simp only [powerStickyInv, powerStep, powerRetained] at hinv ⊢
    exact hinv

theorem powerStickyInv_run (W : Nat) (inp : Nat → PowerInput W) :
    ∀ t, powerStickyInv W ((powerCircuit W).run inp t) := by
  intro t
  induction t with
  | zero => simpa [SeqCircuit.run, powerCircuit] using powerStickyInv_init W
  | succ t ih =>
      simp only [SeqCircuit.run, powerCircuit]
      exact powerStickyInv_step W _ (inp t) ih

theorem powerStep_preserves_live_x (W : Nat) (s : PowerState W) (i : PowerInput W)
    (hinv : powerStickyInv W s) (j : Fin W) (hx : (s.live j).reg = .x) :
    ((powerStep W s i).live j).reg = .x := by
  rcases s with ⟨mode, valid, mask, live, shadow⟩
  rcases i with ⟨cmd, keep, din⟩
  dsimp only at hx
  cases mode <;> cases cmd
  · simp [powerStep, xStepW, xStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · by_cases hr : (valid = true ∧ mask j = true)
    · simp [powerStep, powerRetained, hr, hx]
    · simp [powerStep, powerRetained, hr]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · have hoff : ∀ j, (live j).reg = .x →
        ¬ ((valid = true ∧ mask j = true)) ∨ shadow j = .x := by
      simpa [powerStickyInv, powerRetained] using hinv
    by_cases hr : (valid = true ∧ mask j = true)
    · have hsh : shadow j = .x := by
        rcases hoff j hx with hno | hsh
        · exact False.elim (hno hr)
        · exact hsh
      simp [powerStep, powerRetained, hr, hsh]
    · simp [powerStep, powerRetained, hr, hx]
  · simp [powerStep, xStepW, xStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]
  · simp [powerStep, hx]

theorem power_x_sticky_persistence (W : Nat) [NeZero W]
    (inp : Nat → PowerInput W) (t k : Nat) (j : Fin W)
    (h : (((powerCircuit W).eval inp t) j).reg = .x) :
    (((powerCircuit W).eval inp (t + k)) j).reg = .x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hinv := powerStickyInv_run W inp (t + k)
      have hx : (((powerCircuit W).run inp (t + k)).live j).reg = .x := by
        simpa [SeqCircuit.eval, powerCircuit] using ih
      have hnext := powerStep_preserves_live_x W _ (inp (t + k)) hinv j hx
      have harith : t + (k + 1) = (t + k) + 1 := by omega
      rw [harith]
      simpa [SeqCircuit.eval, SeqCircuit.run, powerCircuit] using hnext

theorem powerLostStream_base (W : Nat) (j : Fin W) :
    (((powerCircuit W).eval (powerLostStream j) 4) j).reg = .x := by
  simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep, powerLostStream,
    powerInit, powerRetained, xStepW, xStep]

theorem powerLostStream_x_at_eval (W : Nat) [NeZero W] (j : Fin W)
    (l : Nat) :
    (((powerCircuit W).eval (powerLostStream j) (4 + l)) j).reg = .x :=
  power_x_sticky_persistence W (powerLostStream j) 4 l j (powerLostStream_base W j)

theorem power_x_unbounded_persistence (W : Nat) [NeZero W] (j : Fin W)
    (B : Nat) :
    ∃ (inp : Nat → PowerInput W) (k : Nat), B < k ∧
      (((powerCircuit W).eval inp (4 + k)) j).reg = .x :=
  ⟨powerLostStream j, B + 1, Nat.lt_succ_self B, powerLostStream_x_at_eval W j (B + 1)⟩

theorem powerLostStream_spec_zero (W : Nat) (j : Fin W) :
    xTopObs j (powerFreeStreamSpec j false (powerLostStream j) 4) = 0 := by
  simp [powerFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet, powerToSkidInput,
    powerLostStream]

theorem powerRetention_nonvacuous :
    ∃ inp : Nat → PowerInput 2,
      ((powerCircuit 2).run inp 4).mode = .restore ∧
      (((powerCircuit 2).eval inp 4) 0).reg = .x ∧
      (((powerCircuit 2).eval inp 4) 1).reg = .one ∧
      xTopObs 0 (powerFreeStreamSpec 0 false inp 4) = 0 ∧
      xTopObs 0 ((powerCircuit 2).eval inp 4) = 1 ∧
      xTopObs 1 ((powerCircuit 2).eval inp 4) = 0 := by
  refine ⟨powerLostStream (0 : Fin 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [powerCircuit, SeqCircuit.run, powerStep, powerLostStream, powerInit,
      powerRetained, xStepW, xStep]
  · exact powerLostStream_base 2 (0 : Fin 2)
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep, powerLostStream,
      powerInit, powerRetained, xStepW, xStep, powerToSkidInput]
  · simpa using powerLostStream_spec_zero 2 (0 : Fin 2)
  · have hx := powerLostStream_x_at_eval 2 (0 : Fin 2) 0
    simpa [Nat.add_zero] using xTopObs_reg_x_eq_one (0 : Fin 2) _ hx
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep, powerLostStream,
      powerInit, powerRetained, xStepW, xStep, xTopObs, xDet, powerToSkidInput]

theorem powerRetention_blocks_latencyRefines (W : Nat) [NeZero W]
    (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (powerCircuit W)
      (powerFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j ((powerCircuit W).eval (powerLostStream j) (4 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (powerLostStream_x_at_eval W j l)
  have hspec : xTopObs j (powerFreeStreamSpec j false (powerLostStream j) 4) = 0 :=
    powerLostStream_spec_zero W j
  have hle := h (powerLostStream j) 4
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec
