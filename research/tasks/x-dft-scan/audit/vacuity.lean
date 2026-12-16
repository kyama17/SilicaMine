import SilicaMine.Spec.XDftScan

/-!
# Vacuity witnesses for `x-dft-scan` (issue #96)

Concrete `W = 2` instantiations of the frozen DFT scan-boundary theorems.
The witness stream `dftXSelectStream 0` has known `sin` and known `din` at
every cycle; only the cycle-0 scan-enable boundary sample is `.x`, which
latches an unknown registered mode while the cycle-0 chain samples known
`.zero`.  At cycle 2 the unknown registered mode merges the known `.zero`
shift source with known `.one` functional data at target cell 0, tainting it
to `.x` while clean neighbour cell 1 stays known `.zero`; registered mode
`seQ` returns to known `.zero`.

* `dft_x_nonvacuous`: target cell 0 `.x`, clean neighbour cell 1 `.zero`,
  `seQ = .zero`, ideal observation 0, circuit top observations 1/0;
* concrete new unknown-select known -> `.x` taint leaf and scan-shift
  X-bleed leaf on non-vacuous `W = 2` states;
* mode/chain state separation and functional-mode sampling;
* forall-input multi-cycle persistence at `2 + l` and unbounded persistence
  beyond bound 50 on the witness stream;
* observation gap exactly 1 realising the headline obstruction for `ε = 1/2`.

These are concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- Concrete `W = 2` state in unknown registered scan mode with a clean chain:
both cells are known `.zero`. -/
def vacDftUnknownModeState : DftState 2 where
  seQ := .x
  chain := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Concrete scan-mode state with cell 0 already `.x` and clean neighbour
cell 1 known `.zero`. -/
def vacDftScanBleedState : DftState 2 where
  seQ := .one
  chain := fun k =>
    if k = 0 then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Concrete unknown-registered-mode state where target cell 0 is clean but
neighbour cell 1 is already `.x` (mode/data separation witness). -/
def vacDftModeSepState : DftState 2 where
  seQ := .x
  chain := fun k =>
    if k = 0 then { reg := .zero, underRst := false, muxX := false }
    else { reg := .x, underRst := false, muxX := false }

/-- Concrete functional-mode state with known `.zero` mode and clean chain. -/
def vacDftFunctionalState : DftState 2 where
  seQ := .zero
  chain := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Input with known zero shift source and known `.one` functional data at
cell 0, `.zero` at cell 1. -/
def vacDftTaintInput : DftInput 2 where
  scanEn := .zero
  sin := .zero
  din := fun k => if k = 0 then .one else .zero

/-- Known scan-enable `.one` input with all-known zero functional data. -/
def vacDftScanInput : DftInput 2 where
  scanEn := .one
  sin := .zero
  din := fun _ => .zero

/-- Known scan-enable `.zero` functional input with `.one` data at cell 0. -/
def vacDftFunctionalInput : DftInput 2 where
  scanEn := .zero
  sin := .zero
  din := fun k => if k = 0 then .one else .zero

/-! ## `W = 2` non-vacuity witness from the frozen theorem -/

example : ∃ inp : Nat → DftInput 2,
      (((dftCircuit 2).eval inp 2) 0).reg = .x ∧
      (((dftCircuit 2).eval inp 2) 1).reg = .zero ∧
      ((dftCircuit 2).run inp 2).seQ = .zero ∧
      xTopObs 0 (dftFreeStreamSpec 0 false inp 2) = 0 ∧
      xTopObs 0 ((dftCircuit 2).eval inp 2) = 1 ∧
      xTopObs 1 ((dftCircuit 2).eval inp 2) = 0 :=
  dft_x_nonvacuous

/-- The witness stream supplies known `sin` and known `din` at every cycle;
only the cycle-0 `scanEn` boundary sample is `.x`. -/
example (n : Nat) (k : Fin 2) :
    (dftXSelectStream (0 : Fin 2) n).sin ≠ .x ∧
    (dftXSelectStream (0 : Fin 2) n).sin ≠ .z ∧
    ((dftXSelectStream (0 : Fin 2) n).din k ≠ .x ∧
      (dftXSelectStream (0 : Fin 2) n).din k ≠ .z) := by
  match n with
  | 0 => simp [dftXSelectStream]
  | 1 =>
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with hk | hk
      · have hk0 : k = (0 : Fin 2) := Fin.ext hk
        subst hk0
        simp [dftXSelectStream]
      · have hk1 : k = (1 : Fin 2) := Fin.ext hk
        subst hk1
        simp [dftXSelectStream]
  | _ + 2 => simp [dftXSelectStream]

/-- On the witness stream the cycle-0 scan-enable sample is `.x`, while every
later scan-enable sample is known `.zero`. -/
example :
    (dftXSelectStream (0 : Fin 2) 0).scanEn = .x ∧
    (dftXSelectStream (0 : Fin 2) 1).scanEn = .zero ∧
    (dftXSelectStream (0 : Fin 2) 2).scanEn = .zero := by
  simp [dftXSelectStream]

/-- Explicit witness stream `dftXSelectStream 0` stores unknown mode after
cycle 1 and known `.zero` after cycle 2, while chain cell 0 is `.x` at
cycle 2 and neighbour cell 1 is known `.zero`. -/
example :
    ((dftCircuit 2).run (dftXSelectStream (0 : Fin 2)) 1).seQ = .x ∧
    ((dftCircuit 2).run (dftXSelectStream (0 : Fin 2)) 2).seQ = .zero ∧
    (((dftCircuit 2).eval (dftXSelectStream (0 : Fin 2)) 2) 0).reg = .x ∧
    (((dftCircuit 2).eval (dftXSelectStream (0 : Fin 2)) 2) 1).reg = .zero := by
  simp [dftCircuit, SeqCircuit.run, SeqCircuit.eval, dftStep, dftInit,
    dftShiftSource, dftXSelectStream, mux4]

/-! ## Concrete new known -> .x taint and shift-bleed leaves -/

/-- Unknown registered scan-enable mode `.x` merges known `.zero` shift source
with known `.one` functional data to taint clean cell 0 known -> `.x` (absent
from frozen absorbing `xStep`). -/
example :
    ((dftStep 2 vacDftUnknownModeState vacDftTaintInput).chain 0).reg = .x :=
  dft_x_scan_enable_taint 2 vacDftUnknownModeState vacDftTaintInput 0
    rfl (by simp [vacDftUnknownModeState])
    (by simp [dftShiftSource, vacDftTaintInput])
    (by simp [vacDftTaintInput])

/-- In scan mode `.one`, cell 0 `.x` bleeds into clean neighbour cell 1 via
the shift-source coupling. -/
example :
    ((dftStep 2 vacDftScanBleedState vacDftScanInput).chain 1).reg = .x :=
  dft_x_shift_bleeds_next_cell 2 vacDftScanBleedState vacDftScanInput
    0 1 (by decide) rfl (by simp [vacDftScanBleedState])
    (by simp [vacDftScanBleedState])

/-! ## Mode/chain state separation and functional sampling -/

/-- Sampling known scan-enable `.one` updates registered `seQ` to `.one`
while already-`.x` chain cell 1 remains `.x`. -/
example :
    (dftStep 2 vacDftModeSepState vacDftScanInput).seQ = .one ∧
    ((dftStep 2 vacDftModeSepState vacDftScanInput).seQ = .zero ∨
      (dftStep 2 vacDftModeSepState vacDftScanInput).seQ = .one) ∧
    ((dftStep 2 vacDftModeSepState vacDftScanInput).chain 1).reg = .x :=
  dft_x_mode_separation 2 vacDftModeSepState vacDftScanInput 1
    (by decide) (by simp [vacDftModeSepState])

/-- In known functional mode `.zero`, clean cell 0 samples its functional
`.one` data directly instead of shifting. -/
example :
    ((dftStep 2 vacDftFunctionalState vacDftFunctionalInput).chain 0).reg = .one :=
  dft_functional_mode_samples_din 2 vacDftFunctionalState vacDftFunctionalInput 0
    rfl (by simp [vacDftFunctionalState])

/-! ## Multi-cycle and unbounded persistence on the witness stream -/

/-- Forall-input persistence instantiated at arbitrary stream, start, duration
and cell. -/
example (inp : Nat → DftInput 2) (t k : Nat) (j : Fin 2)
    (h : (((dftCircuit 2).eval inp t) j).reg = .x) :
    (((dftCircuit 2).eval inp (t + k)) j).reg = .x :=
  dft_x_sticky_persistence 2 inp t k j h

/-- On the explicit witness stream, cell 0 is `.x` at every cycle `2 + l`. -/
example (l : Nat) :
    (((dftCircuit 2).eval (dftXSelectStream (0 : Fin 2)) (2 + l)) 0).reg = .x :=
  dftXSelectStream_x_at_eval 2 (0 : Fin 2) l

/-- Unbounded persistence: some cycle beyond bound 50 still holds `.x`. -/
example : ∃ (inp : Nat → DftInput 2) (k : Nat), 50 < k ∧
    (((dftCircuit 2).eval inp (2 + k)) 0).reg = .x :=
  dft_x_unbounded_persistence 2 (0 : Fin 2) 50

/-! ## Observation gap exactly 1 and headline obstruction -/

/-- Frozen transported ideal observes 0 at target cell 0 at cycle 2. -/
example :
    xTopObs 0 (dftFreeStreamSpec 0 false
      (dftXSelectStream (0 : Fin 2)) 2) = 0 :=
  dftXSelectStream_spec_zero 2 (0 : Fin 2)

/-- Circuit top observation at target cell 0 is 1 at cycle `2 + l`. -/
example (l : Nat) :
    xTopObs 0 ((dftCircuit 2).eval (dftXSelectStream (0 : Fin 2)) (2 + l)) = 1 :=
  xTopObs_reg_x_eq_one 0 _
    (dftXSelectStream_x_at_eval 2 (0 : Fin 2) l)

/-- Definitional transport certificate at `W = 2`. -/
example (inp : Nat → DftInput 2) (t : Nat) :
    dftFreeStreamSpec 0 false inp t =
      xFreeStreamSpec 0 false (fun n => dftToSkidInput (inp n)) t :=
  dftFreeStreamSpec_apply 2 0 false inp t

/-- The headline blind spot instantiates at `ε = 1 / 2`, shift 3. -/
example : ¬ LatencyRefines (xTopObs 0) (1 / 2 : ℝ) 3
    (dftCircuit 2) (dftFreeStreamSpec 0 false) :=
  dftScan_blocks_latencyRefines 2 0 3 (by norm_num)

end SilicaMine.Spec
