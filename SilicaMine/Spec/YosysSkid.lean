import SilicaMine.Spec.Gen.SkidDw1

/-!
# Translation validation: Yosys JSON → Lean `Rtl` at `DATA_W = 1`

This module is the *bridge* half of the `yosys-translator` task.  The netlist
model lives in `SilicaMine/Spec/Gen/SkidDw1.lean`, which is emitted
deterministically by `scripts/yosys_to_lean.py` from the checked-in Yosys 0.33
JSON (`research/tasks/yosys-translator/data/skid_dw1.json`, sha256
`71ebba82…6f26265d`).  This file adds the trajectory and proves, in the kernel,
that the generated transition system equals the independently hand-written
shallow model `Spec/RtlSkid.lean` at `BitVec 1`:

* `yosysSkid_step` — with reset deasserted, `genStep s true i = rtlSkidStep s i`
  for all 16 states and 8 inputs (128 pairs);
* `yosysSkid_reset` — with reset asserted, `genStep s false i = genInit`;
* `yosysSkid_init` — `genInit = rtlSkidInit`;
* `yosysSkid_out` — `genOut s = rtlSkidOut s`;
* `yosysSkid_run` / `yosysSkid_trace` — the generated trajectory abstracts to
  `(skidCircuit (BitVec 1)).run` for every cycle and input stream;
* the abstract invariant, backpressure stability, data integrity and two-beat
  occupancy bound transfer to the generated model.

Every finite equality is closed by `decide` (no `bv_decide`, no
`native_decide`, no custom axiom), so the axiom footprint is
`[propext, Quot.sound]`.

The residual trusted base is Yosys 0.33 + its JSON serialisation, the frozen
ten-name map, and the emitter's six cell rules.  The kernel proves the
*instance*, not the translator.  The equality is at `DATA_W = 1` only: no
width-parametric claim, no claim about bit-level truncation within a word, no
claim about the SystemVerilog standard.  The `∀ w` lift is follow-up F1.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Generated transition (the `$adff` next-state cones with `rst_n`). -/
abbrev genStep := Gen.SkidDw1.step

/-- Generated combinational output. -/
abbrev genOut := Gen.SkidDw1.out

/-- Generated post-reset state (the record of every `ARST_VALUE`). -/
abbrev genInit := Gen.SkidDw1.init

/-- `RtlSkidState` is a four-field record; this is the only instance needed by
the `decide` checks (the hand model deliberately derives only `Repr`). -/
instance : DecidableEq (RtlSkidState (BitVec 1)) := fun a b =>
  decidable_of_iff
    ((a.mainValid, a.skidValid, a.mainData, a.skidData) =
      (b.mainValid, b.skidValid, b.mainData, b.skidData))
    (by
      rcases a with ⟨a1, a2, a3, a4⟩
      rcases b with ⟨b1, b2, b3, b4⟩
      simp [RtlSkidState.mk.injEq, and_left_comm])

/-- Generated state trajectory; reset is deasserted on every step. -/
def genSkidRun (inp : Nat → SkidInput (BitVec 1)) : Nat → RtlSkidState (BitVec 1)
  | 0 => genInit
  | t + 1 => genStep (genSkidRun inp t) true (inp t)

/-- **Translation equality (step).**  At `DATA_W = 1`, with reset deasserted,
the netlist transition is the hand-written transition for every state and
input (128 pairs, `decide`). -/
theorem yosysSkid_step (s : RtlSkidState (BitVec 1)) (i : SkidInput (BitVec 1)) :
    genStep s true i = rtlSkidStep s i := by
  obtain ⟨mv, md, sv, sd⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  revert mv md sv sd iv id ory
  decide

/-- **Reset equality.**  The `$adff` asynchronous reset is observable: with
`rst_n = false` the generated step loads every `ARST_VALUE`, for every state
and input. -/
theorem yosysSkid_reset (s : RtlSkidState (BitVec 1)) (i : SkidInput (BitVec 1)) :
    genStep s false i = genInit := by
  obtain ⟨mv, md, sv, sd⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  revert mv md sv sd iv id ory
  decide

/-- **Translation equality (init).** -/
theorem yosysSkid_init : genInit = rtlSkidInit (α := BitVec 1) := by
  decide

/-- **Translation equality (output).** -/
theorem yosysSkid_out (s : RtlSkidState (BitVec 1)) : genOut s = rtlSkidOut s := by
  obtain ⟨mv, md, sv, sd⟩ := s
  revert mv md sv sd
  decide

/-- **One-step simulation, generated side.**  The generated transition
commutes with the abstraction into `skidStep`. -/
theorem yosysSkid_one_step (s : RtlSkidState (BitVec 1)) (i : SkidInput (BitVec 1)) :
    rtlSkidAbs (genStep s true i) = skidStep (rtlSkidAbs s) i := by
  rw [yosysSkid_step]
  exact rtlSkid_one_step s i

/-- **Trajectory equality.**  The generated run is the hand-model run at every
cycle (induction on `t`, using the step and init equalities). -/
theorem yosysSkid_run (inp : Nat → SkidInput (BitVec 1)) :
    ∀ t, genSkidRun inp t = rtlSkidRun inp t := by
  intro t
  induction t with
  | zero => simp [genSkidRun, rtlSkidRun, yosysSkid_init]
  | succ t ih =>
      simp [genSkidRun, rtlSkidRun, ih, yosysSkid_step]

/-- **Trace equivalence (headline).**  The abstraction of the generated
trajectory is the abstract `skidCircuit` trajectory, for every cycle and every
input stream. -/
theorem yosysSkid_trace (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    rtlSkidAbs (genSkidRun inp t) = (skidCircuit (BitVec 1)).run inp t := by
  rw [yosysSkid_run]
  exact rtlSkid_trace inp t

/-! ## Property transfer to the generated model -/

/-- **Structural invariant.** -/
theorem yosysSkid_inv (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    (rtlSkidAbs (genSkidRun inp t)).inv := by
  rw [yosysSkid_trace]
  exact skid_inv_holds inp t

/-- **Output transfer.**  The generated output at cycle `t` is the abstract
output of the abstract trajectory. -/
theorem yosysSkid_output (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    genOut (genSkidRun inp t) = (skidCircuit (BitVec 1)).eval inp t := by
  rw [yosysSkid_run, yosysSkid_out]
  exact rtlSkid_output inp t

/-- **Accepted-step list.**  The accepted beat read from the generated state is
the abstract `inStepList`. -/
theorem yosysSkid_inStepList_eq (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    rtlInStepList (genSkidRun inp t) (inp t) =
      inStepList (rtlSkidAbs (genSkidRun inp t)) (inp t) := by
  rw [yosysSkid_run]
  exact rtlInStepList_eq _ _

/-- **Emitted-step list.**  The emitted beat read from the generated state is
the abstract `outStepList`. -/
theorem yosysSkid_outStepList_eq (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    rtlOutStepList (genSkidRun inp t) (inp t) =
      outStepList (rtlSkidAbs (genSkidRun inp t)) (inp t) := by
  rw [yosysSkid_run]
  exact rtlOutStepList_eq _ _

/-- Cumulative accepted inputs of the generated model. -/
def genAcceptedTrace (inp : Nat → SkidInput (BitVec 1)) : Nat → List (BitVec 1)
  | 0 => []
  | t + 1 => genAcceptedTrace inp t ++ rtlInStepList (genSkidRun inp t) (inp t)

/-- Cumulative emitted outputs of the generated model. -/
def genEmittedTrace (inp : Nat → SkidInput (BitVec 1)) : Nat → List (BitVec 1)
  | 0 => []
  | t + 1 => genEmittedTrace inp t ++ rtlOutStepList (genSkidRun inp t) (inp t)

/-- **Backpressure stability, generated side.**  While the downstream is not
ready, the generated output valid and data are stable. -/
theorem yosysSkid_output_stable (inp : Nat → SkidInput (BitVec 1)) (t : Nat)
    (hval : (genOut (genSkidRun inp t)).outValid = true)
    (hnr : (inp t).outReady = false) :
    (genOut (genSkidRun inp (t + 1))).outValid = true ∧
      (genOut (genSkidRun inp (t + 1))).outData =
        (genOut (genSkidRun inp t)).outData := by
  have hval' : (rtlSkidOut (rtlSkidRun inp t)).outValid = true := by
    simpa only [← yosysSkid_run, ← yosysSkid_out] using hval
  have h := rtlSkid_output_stable inp t hval' hnr
  simpa only [yosysSkid_run, yosysSkid_out] using h

/-- **Data integrity, generated side.**  Emitted beats are a prefix of accepted
beats up to the buffered queue, for the generated trajectory. -/
theorem yosysSkid_data_integrity (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    genEmittedTrace inp t ++ (rtlSkidAbs (genSkidRun inp t)).queue =
      genAcceptedTrace inp t := by
  have hEA :
      ∀ t, genEmittedTrace inp t = rtlEmittedTrace inp t ∧
        genAcceptedTrace inp t = rtlAcceptedTrace inp t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
        obtain ⟨ihE, ihA⟩ := ih
        constructor <;>
          simp [genEmittedTrace, rtlEmittedTrace, genAcceptedTrace,
            rtlAcceptedTrace, ihE, ihA, yosysSkid_run]
  obtain ⟨hE, hA⟩ := hEA t
  rw [hE, hA, yosysSkid_run]
  exact rtlSkid_data_integrity inp t

/-- **Bounded occupancy, generated side.**  The abstract queue of the generated
trajectory never holds more than two beats. -/
theorem yosysSkid_bounded_occupancy (inp : Nat → SkidInput (BitVec 1)) (t : Nat) :
    (rtlSkidAbs (genSkidRun inp t)).queue.length ≤ 2 := by
  rw [yosysSkid_trace]
  exact skid_bounded_occupancy inp t

end SilicaMine.Spec
