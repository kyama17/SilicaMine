import SilicaMine.Spec.XPowerRetention

/-!
# Vacuity witnesses for `x-power-retention` (issue #90)

Concrete `W = 2, j = 0` instantiations of the frozen power-domain theorems.
The witness stream `powerLostStream 0` is all-known (no input ever supplies
`.x`): cycle 0 runs `.one` into both cells, cycle 1 saves retaining cell 1
only, cycle 2 powers off, cycle 3 restores cell 1, cycles >= 4 run `.one`.

* multi-phase witness at cycle 4: mode `.restore`, lost cell 0 is `.x`,
  retained neighbour cell 1 is restored to known `.one`;
* new off taint leaf on a concrete known `.one` state without backup;
* retained-neighbour preservation, save separation and restore separation;
* forall-input persistence at cycles `4 + l` and unbounded persistence beyond
  bound 50;
* observation gap exactly 1: ideal observation 0 at cycle 4, circuit top
  observations 1 at lost cell 0 and 0 at retained cell 1, blocking every
  sub-unity `LatencyRefines` budget.

These are concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- Concrete save-phase state over `W = 2`: live .one, shadow .zero, no
retained cells yet. -/
def vacSaveState : PowerState 2 where
  mode := .save
  shadowValid := false
  retMask := fun _ => false
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .zero

/-- Concrete save-phase state with both cells retained and shadow `.one`. -/
def vacRetainedSaveState : PowerState 2 where
  mode := .save
  shadowValid := true
  retMask := fun _ => true
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .one

/-- Concrete active state with live `.one` and stale shadow `.zero`. -/
def vacActiveState : PowerState 2 where
  mode := .active
  shadowValid := false
  retMask := fun _ => false
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .zero

/-- Concrete off state with both cells retained and shadow `.one`. -/
def vacOffRestoreState : PowerState 2 where
  mode := .off
  shadowValid := true
  retMask := fun k => decide (k = 1)
  live := fun k =>
    if k = 0 then { reg := .x, underRst := false, muxX := false }
    else { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .one

/-- Concrete off command with a known `.one` sample. -/
def vacOffInput : PowerInput 2 where
  cmd := .off
  keep := fun _ => false
  din := fun _ => .one

/-- Concrete save command retaining cell 1 only. -/
def vacSaveInput : PowerInput 2 where
  cmd := .save
  keep := fun k => decide (k = 1)
  din := fun _ => .one

/-- Concrete restore command. -/
def vacRestoreInput : PowerInput 2 where
  cmd := .restore
  keep := fun _ => false
  din := fun _ => .one

/-! ## W = 2 non-vacuity witness from the frozen theorem -/

/-- The seed witness theorem instantiates at `W = 2`: mode restore, lost cell
0 is `.x`, retained neighbour cell 1 is `.one`, ideal observes 0 and circuit
top observations are 1 at cell 0 and 0 at cell 1. -/
example : ∃ inp : Nat → PowerInput 2,
      ((powerCircuit 2).run inp 4).mode = .restore ∧
      (((powerCircuit 2).eval inp 4) 0).reg = .x ∧
      (((powerCircuit 2).eval inp 4) 1).reg = .one ∧
      xTopObs 0 (powerFreeStreamSpec 0 false inp 4) = 0 ∧
      xTopObs 0 ((powerCircuit 2).eval inp 4) = 1 ∧
      xTopObs 1 ((powerCircuit 2).eval inp 4) = 0 :=
  powerRetention_nonvacuous

/-- Explicit witness stream `powerLostStream 0` reaches `.restore` at cycle 4
with the lost target `.x` and retained neighbour `.one`. -/
example :
    ((powerCircuit 2).run (powerLostStream (0 : Fin 2)) 4).mode = .restore ∧
    (((powerCircuit 2).eval (powerLostStream (0 : Fin 2)) 4) 0).reg = .x ∧
    (((powerCircuit 2).eval (powerLostStream (0 : Fin 2)) 4) 1).reg = .one := by
  have h := powerRetention_nonvacuous
  rcases h with ⟨inp, hmode, h0, h1, _, _, _⟩
  -- Direct concrete instantiation on the canonical witness stream.
  refine ⟨?_, powerLostStream_x_at_eval 2 (0 : Fin 2) 0, ?_⟩
  · simp [powerCircuit, SeqCircuit.run, powerStep, powerLostStream, powerInit,
      powerRetained, xStepW, xStep]
  · simp [powerCircuit, SeqCircuit.eval, SeqCircuit.run, powerStep, powerLostStream,
      powerInit, powerRetained, xStepW, xStep, powerToSkidInput]

/-! ## New known -> .x off transition and neighbour separation -/

/-- At save+off a known live `.one` cell without retention backup becomes
`.x`: the transition frozen `xStep` cannot produce from known data. -/
example : ((powerStep 2 vacSaveState vacOffInput).live 0).reg = .x :=
  powerOff_taints_known_to_x 2 vacSaveState vacOffInput 0 rfl rfl rfl
    (by simp [powerRetained, vacSaveState])

/-- A retained cell is preserved cell-for-cell at the same off step. -/
example : (powerStep 2 vacRetainedSaveState vacOffInput).live 1 =
    vacRetainedSaveState.live 1 :=
  powerOff_preserves_retained_neighbour 2 vacRetainedSaveState vacOffInput 1
    rfl rfl (by simp [powerRetained, vacRetainedSaveState])

/-- Save separation: mode, validity flag, mask, shadow and live are separate. -/
example :
    (powerStep 2 vacActiveState vacSaveInput).mode = .save ∧
    (powerStep 2 vacActiveState vacSaveInput).shadowValid = true ∧
    (powerStep 2 vacActiveState vacSaveInput).retMask = vacSaveInput.keep ∧
    (powerStep 2 vacActiveState vacSaveInput).shadow =
      (fun j => (vacActiveState.live j).reg) ∧
    (powerStep 2 vacActiveState vacSaveInput).live = vacActiveState.live :=
  powerSave_sets_retention_and_shadow 2 vacActiveState vacSaveInput rfl rfl

/-- Restore reloads a retained cell (cell 1) from shadow. -/
example :
    (powerStep 2 vacOffRestoreState vacRestoreInput).mode = .restore ∧
    (powerRetained vacOffRestoreState 1 →
      (powerStep 2 vacOffRestoreState vacRestoreInput).live 1 =
        { reg := vacOffRestoreState.shadow 1, underRst := false, muxX := false }) := by
  have h := powerRestore_retained_only 2 vacOffRestoreState vacRestoreInput 1 rfl rfl
  exact ⟨h.1, h.2.1⟩

/-- Restore leaves a lost non-retained cell (cell 0) unchanged (`.x`). -/
example :
    ¬ powerRetained vacOffRestoreState 0 →
      (powerStep 2 vacOffRestoreState vacRestoreInput).live 0 =
        vacOffRestoreState.live 0 := by
  have h := powerRestore_retained_only 2 vacOffRestoreState vacRestoreInput 0 rfl rfl
  exact h.2.2

/-! ## Multi-cycle and unbounded persistence -/

/-- Forall-input persistence instantiated at arbitrary stream and duration. -/
example (inp : Nat → PowerInput 2) (t k : Nat) (j : Fin 2)
    (h : (((powerCircuit 2).eval inp t) j).reg = .x) :
    (((powerCircuit 2).eval inp (t + k)) j).reg = .x :=
  power_x_sticky_persistence 2 inp t k j h

/-- The witness stream keeps cell 0 `.x` at every cycle `4 + l`. -/
example (l : Nat) :
    (((powerCircuit 2).eval (powerLostStream (0 : Fin 2)) (4 + l)) 0).reg = .x :=
  powerLostStream_x_at_eval 2 (0 : Fin 2) l

/-- Unbounded persistence: some cycle beyond bound 50 still holds `.x`. -/
example : ∃ (inp : Nat → PowerInput 2) (k : Nat), 50 < k ∧
    (((powerCircuit 2).eval inp (4 + k)) 0).reg = .x :=
  power_x_unbounded_persistence 2 (0 : Fin 2) 50

/-! ## Observation gap exactly 1 and headline obstruction -/

/-- Frozen transported ideal observes 0 at the lost cell at cycle 4. -/
example :
    xTopObs 0 (powerFreeStreamSpec 0 false (powerLostStream (0 : Fin 2)) 4) = 0 :=
  powerLostStream_spec_zero 2 (0 : Fin 2)

/-- Circuit top observation at the lost cell is 1 at cycle `4 + l`. -/
example (l : Nat) :
    xTopObs 0 ((powerCircuit 2).eval (powerLostStream (0 : Fin 2)) (4 + l)) = 1 :=
  xTopObs_reg_x_eq_one 0 _ (powerLostStream_x_at_eval 2 (0 : Fin 2) l)

/-- The blind spot instantiates for every sub-unity budget, e.g. `1/2`. -/
example : ¬ LatencyRefines (xTopObs 0) (1 / 2 : ℝ) 3
    (powerCircuit 2) (powerFreeStreamSpec 0 false) :=
  powerRetention_blocks_latencyRefines 2 0 3 (by norm_num)

end SilicaMine.Spec
