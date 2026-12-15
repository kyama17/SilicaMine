import SilicaMine.Spec.XStickyLatency

/-!
# G2 skeleton for `x-power-retention` (issue #90, power-domain / retention × X)

Status: **G2 typecheck sketch only — no G3 proof exists yet.** The frozen
signatures from `contract.json` are reproduced verbatim with intentionally
open `by sorry` bodies. This file lives outside `SilicaMine/` in
`research/tasks/x-power-retention/sketches/` so an open proof never pollutes
the production build; the closed module will be
`SilicaMine.Spec.XPowerRetention` (Stage 3).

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

namespace SilicaMine.Spec.Skeleton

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

-- L1: power-off known -> .x leaf ----------------------------------------------

/-- **New transition leaf.**  At a power-off command from the saved phase, a
known live cell without a retention backup is tainted to `.x` (known `.one`
-> `.x`), a transition frozen absorbing `xStep` cannot produce from known
inputs. -/
theorem powerOff_taints_known_to_x (W : Nat) (s : PowerState W)
    (i : PowerInput W) (j : Fin W) (hmode : s.mode = .save)
    (hcmd : i.cmd = .off) (hknown : (s.live j).reg = .one)
    (hno : ¬ powerRetained s j) :
    ((powerStep W s i).live j).reg = .x := by
  sorry

-- L2: retained neighbour preserved at power-off -------------------------------

/-- At the same power-off step, a retained cell (neighbour) is preserved
cell-for-cell; only the non-retained target is tainted. -/
theorem powerOff_preserves_retained_neighbour (W : Nat) (s : PowerState W)
    (i : PowerInput W) (j : Fin W) (hmode : s.mode = .save)
    (hcmd : i.cmd = .off) (hret : powerRetained s j) :
    (powerStep W s i).live j = s.live j := by
  sorry

-- L3: save snapshots shadow and records mode/retention flag -------------------

/-- `save` from active enters the saved phase, validates the retention
shadow, records the input mask, snapshots live data registers into the
separate shadow, and leaves live untouched (mode/flag/data separation). -/
theorem powerSave_sets_retention_and_shadow (W : Nat) (s : PowerState W)
    (i : PowerInput W) (hmode : s.mode = .active) (hcmd : i.cmd = .save) :
    (powerStep W s i).mode = .save ∧
    (powerStep W s i).shadowValid = true ∧
    (powerStep W s i).retMask = i.keep ∧
    (powerStep W s i).shadow = (fun j => (s.live j).reg) ∧
    (powerStep W s i).live = s.live := by
  sorry

-- L4: restore reloads retained cells from shadow only -------------------------

/-- `restore` from off enters the restore phase: a retained cell reloads its
shadow data, while a non-retained lost cell is left unchanged (`.x`). -/
theorem powerRestore_retained_only (W : Nat) (s : PowerState W)
    (i : PowerInput W) (j : Fin W) (hmode : s.mode = .off)
    (hcmd : i.cmd = .restore) :
    (powerStep W s i).mode = .restore ∧
    (powerRetained s j →
      (powerStep W s i).live j =
        { reg := s.shadow j, underRst := false, muxX := false }) ∧
    (¬ powerRetained s j →
      (powerStep W s i).live j = s.live j) := by
  sorry

-- L5: seed first lemma: forall-input multi-cycle X persistence ----------------

/-- **Seed first lemma `power_x_sticky_persistence`.**  Once a live cell holds
`.x` at any cycle of any run of the power-domain circuit, it still holds `.x`
for every input stream and every `k` cycles later.  The proof needs a
multi-branch state invariant over the mode FSM, retention mask, shadow and live
data (not pointwise frozen `xStepW` re-application). -/
theorem power_x_sticky_persistence (W : Nat) [NeZero W]
    (inp : Nat → PowerInput W) (t k : Nat) (j : Fin W)
    (h : (((powerCircuit W).eval inp t) j).reg = .x) :
    (((powerCircuit W).eval inp (t + k)) j).reg = .x := by
  sorry

-- L6: unbounded persistence contrast -----------------------------------------

/-- For every bound `B` there is a stream and a cycle beyond `B` that still
holds `.x` in the lost cell. -/
theorem power_x_unbounded_persistence (W : Nat) [NeZero W] (j : Fin W)
    (B : Nat) :
    ∃ (inp : Nat → PowerInput W) (k : Nat), B < k ∧
      (((powerCircuit W).eval inp (4 + k)) j).reg = .x := by
  sorry

-- L7: multi-phase witness stream persistence to the evaluation cycle ---------

/-- On the explicit save -> off -> restore -> run stream `powerLostStream j`,
the lost cell `j` is `.x` at every cycle `4 + l` (including after restore). -/
theorem powerLostStream_x_at_eval (W : Nat) [NeZero W] (j : Fin W)
    (l : Nat) :
    (((powerCircuit W).eval (powerLostStream j) (4 + l)) j).reg = .x := by
  sorry

-- L8: spec companion on the all-known witness stream -------------------------

/-- The frozen transported X-free ideal observes a known bit (observation 0)
at cell `j` at cycle 4 on the all-known witness stream. -/
theorem powerLostStream_spec_zero (W : Nat) (j : Fin W) :
    xTopObs j (powerFreeStreamSpec j false (powerLostStream j) 4) = 0 := by
  sorry

-- L9: vacuity / non-vacuity witness at W = 2 ---------------------------------

/-- G4/F2 witness at `W = 2`: on `powerLostStream 0`, cell 0 is tainted known
`.one` -> `.x` at power-off and stays `.x` after restore, while retained
neighbour cell 1 is restored to known `.one` from shadow; the phase reaches
`.restore`; the ideal observes 0 at cell 0 and the circuit observes 1 at cell
0 and 0 at cell 1. -/
theorem powerRetention_nonvacuous :
    ∃ inp : Nat → PowerInput 2,
      ((powerCircuit 2).run inp 4).mode = .restore ∧
      (((powerCircuit 2).eval inp 4) 0).reg = .x ∧
      (((powerCircuit 2).eval inp 4) 1).reg = .one ∧
      xTopObs 0 (powerFreeStreamSpec 0 false inp 4) = 0 ∧
      xTopObs 0 ((powerCircuit 2).eval inp 4) = 1 ∧
      xTopObs 1 ((powerCircuit 2).eval inp 4) = 0 := by
  sorry

-- L10: headline latency obstruction ------------------------------------------

/-- **Power-domain retention blind spot.**  For every positive width `W`,
component `j`, shift `l` and `ε < 1`, `LatencyRefines` fails against the
frozen transported X-free ideal: on the explicit all-known save -> off ->
restore witness stream the circuit observes 1 at cell `j` at cycle `4 + l`
(the lost cell stays `.x` after power-off and restore), while the ideal
observes 0 at cycle 4, so the gap is exactly 1 and `1 ≤ ε` contradicts `hε`. -/
theorem powerRetention_blocks_latencyRefines (W : Nat) [NeZero W]
    (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (powerCircuit W)
      (powerFreeStreamSpec j false) := by
  sorry

end SilicaMine.Spec.Skeleton
