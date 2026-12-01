import SilicaMine.Spec.YosysSkidParam

/-!
# Translation validation at a symbolic data width: `skid_buffer`

This is the *bridge* half of task `yosys-param` (follow-up F1 of issue #23).
The netlist model lives in `SilicaMine/Spec/YosysSkidParam.lean`, emitted once
at `{W : Nat}` by `scripts/yosys_to_lean.py --width-symbol` from a checked-in
family of six Yosys 0.33 JSONs (`DATA_W in {1,2,3,5,8,32}`, see
`research/tasks/yosys-param/data/manifest.json`).  The free symbol `W` is the
module parameter `DATA_W` of that family, not a hard-coded letter: the emitter
fits a width law over the family (every width parameter and every word source
is either a constant `c` or `k * DATA_W`, `1 <= k <= 16`), refuses on any
violation, and `--check-family` requires the rendered template to be
byte-identical from every member.

The theorems below prove, in the kernel, that the generated transition system
equals the independently hand-written shallow model `Spec/RtlSkid.lean` at
*every* `W : Nat`:

* `yosysSkidParam_step` — with reset deasserted, `genStepParam s true i =
  rtlSkidStep s i`;
* `yosysSkidParam_reset` — with reset asserted, `genStepParam s false i =
  genInitParam W`;
* `yosysSkidParam_init` — `genInitParam W = rtlSkidInit`;
* `yosysSkidParam_out` — `genOutParam s = rtlSkidOut s`;
* `yosysSkidParam_run` / `yosysSkidParam_trace` — the generated trajectory
  abstracts to `(skidCircuit (BitVec W)).run` for every cycle and input stream;
* `yosysSkidParam_one_step`, `_output`, `_inv`, `_output_stable`,
  `_data_integrity`, `_bounded_occupancy` — the abstract properties transfer.

Proof shape: `obtain` the four state fields and three input fields, then
`cases` on the two valid bits, `inValid` and `outReady` (16 control cases) and
`simp`.  In every case both sides carry the *same atomic* `BitVec W` leaf
(`mainData`, `skidData`, `inData`, `BitVec.ofNat W 0`), because the netlist never
inspects a bit inside a payload word (the emitter refuses a data-class
comparator/adder, contract L5).  That is why the equality is width-uniform and
why no `BitVec.ext`, `decide`, `bv_decide` or `native_decide` is used, and why
the axiom footprint is `[propext]` or `[propext, Quot.sound]`.

The residual trusted base is Yosys 0.33 + its JSON serialisation, the frozen
ten-name map and the emitter's width-law checks.  The kernel proves the *image*
of the checked-in family, not the translator.  Fidelity outside
`F = {1,2,3,5,8,32}` is a hypothesis on Yosys stated in the non-claims;
`DATA_W = 0` is refused by the law (Yosys elaborates the payload as 2 bits) and
is outside the fidelity claim, though the theorems hold at `W = 0` too.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Generated transition at a symbolic data width (the `$adff` next-state cones
with `rst_n`).  `W` stays implicit: it is inferred from the state. -/
abbrev genStepParam {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  YosysSkidParam.step s rst_n i

/-- Generated combinational output at a symbolic data width. -/
abbrev genOutParam {W : Nat} (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=
  YosysSkidParam.out s

/-- Generated post-reset state: the record of every `$adff` `ARST_VALUE`. -/
abbrev genInitParam (W : Nat) : RtlSkidState (BitVec W) :=
  YosysSkidParam.init W

/-- Generated state trajectory at a symbolic data width; reset is deasserted on
every step. -/
def genParamRun {W : Nat} (inp : Nat → SkidInput (BitVec W)) :
    Nat → RtlSkidState (BitVec W)
  | 0 => genInitParam W
  | t + 1 => genStepParam (genParamRun inp t) true (inp t)

/-- **Translation equality (step), for every data width.**  With reset
deasserted, the netlist transition is the hand-written transition for every
`W : Nat`, every state and every input (16 control cases; the payload is a
whole-word leaf). -/
theorem yosysSkidParam_step (W : Nat) (s : RtlSkidState (BitVec W))
    (i : SkidInput (BitVec W)) :
    genStepParam s true i = rtlSkidStep s i := by
  obtain ⟨mv, md, sv, sd⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  cases mv <;> cases sv <;> cases iv <;> cases ory <;>
    simp [genStepParam, YosysSkidParam.step, rtlSkidStep]

/-- **Reset equality, for every data width.**  The `$adff` asynchronous reset is
observable: with `rst_n = false` the generated step loads every `ARST_VALUE`,
for every state and input, at every `W`. -/
theorem yosysSkidParam_reset (W : Nat) (s : RtlSkidState (BitVec W))
    (i : SkidInput (BitVec W)) :
    genStepParam s false i = genInitParam W := by
  obtain ⟨mv, md, sv, sd⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  cases mv <;> cases sv <;> cases iv <;> cases ory <;>
    simp [genStepParam, YosysSkidParam.step, genInitParam,
      YosysSkidParam.init]

/-- **Translation equality (init), for every data width.**  The generated
post-reset state is the hand model's reset state; the payload constants are
`BitVec.ofNat W 0` (contract L6/L7, all-zero data-class `ARST_VALUE`). -/
theorem yosysSkidParam_init (W : Nat) :
    genInitParam W = rtlSkidInit (α := BitVec W) := by
  rfl

/-- **Translation equality (output), for every data width.**  The generated
combinational output is the hand model's output; `outData` is the `out_valid`
gated `Option` of the frozen `SkidOutput` interface. -/
theorem yosysSkidParam_out (W : Nat) (s : RtlSkidState (BitVec W)) :
    genOutParam s = rtlSkidOut s := by
  obtain ⟨mv, md, sv, sd⟩ := s
  cases mv <;> cases sv <;> simp [genOutParam, YosysSkidParam.out, rtlSkidOut]

/-- **One-step simulation, generated side, for every data width.**  The
generated transition commutes with the abstraction into `skidStep`. -/
theorem yosysSkidParam_one_step (W : Nat) (s : RtlSkidState (BitVec W))
    (i : SkidInput (BitVec W)) :
    rtlSkidAbs (genStepParam s true i) = skidStep (rtlSkidAbs s) i := by
  rw [yosysSkidParam_step]
  exact rtlSkid_one_step s i

/-- **Trajectory equality, for every data width.**  The generated run is the
hand-model run at every cycle (induction on `t`, using the step and init
equalities). -/
theorem yosysSkidParam_run (W : Nat) (inp : Nat → SkidInput (BitVec W)) :
    ∀ t, genParamRun inp t = rtlSkidRun inp t := by
  intro t
  induction t with
  | zero => simp [genParamRun, rtlSkidRun, yosysSkidParam_init]
  | succ t ih => simp [genParamRun, rtlSkidRun, ih, yosysSkidParam_step]

/-- **Trace equivalence (headline), for every data width.**  The abstraction of
the generated trajectory is the abstract `skidCircuit` trajectory at
`BitVec W`, for every cycle and every input stream. -/
theorem yosysSkidParam_trace (W : Nat) (inp : Nat → SkidInput (BitVec W))
    (t : Nat) :
    rtlSkidAbs (genParamRun inp t) = (skidCircuit (BitVec W)).run inp t := by
  rw [yosysSkidParam_run]
  exact rtlSkid_trace (α := BitVec W) inp t

/-! ## Property transfer to the generated model, at every width -/

/-- **Structural invariant.** -/
theorem yosysSkidParam_inv (W : Nat) (inp : Nat → SkidInput (BitVec W))
    (t : Nat) : (rtlSkidAbs (genParamRun inp t)).inv := by
  rw [yosysSkidParam_trace]
  exact skid_inv_holds inp t

/-- **Output transfer.**  The generated output at cycle `t` is the abstract
output of the abstract trajectory. -/
theorem yosysSkidParam_output (W : Nat) (inp : Nat → SkidInput (BitVec W))
    (t : Nat) : genOutParam (genParamRun inp t) =
      (skidCircuit (BitVec W)).eval inp t := by
  rw [yosysSkidParam_run, yosysSkidParam_out]
  exact rtlSkid_output inp t

/-- **Accepted-step list.** -/
theorem yosysSkidParam_inStepList_eq (W : Nat)
    (inp : Nat → SkidInput (BitVec W)) (t : Nat) :
    rtlInStepList (genParamRun inp t) (inp t) =
      inStepList (rtlSkidAbs (genParamRun inp t)) (inp t) := by
  rw [yosysSkidParam_run]
  exact rtlInStepList_eq _ _

/-- **Emitted-step list.** -/
theorem yosysSkidParam_outStepList_eq (W : Nat)
    (inp : Nat → SkidInput (BitVec W)) (t : Nat) :
    rtlOutStepList (genParamRun inp t) (inp t) =
      outStepList (rtlSkidAbs (genParamRun inp t)) (inp t) := by
  rw [yosysSkidParam_run]
  exact rtlOutStepList_eq _ _

/-- Cumulative accepted inputs of the generated model. -/
def genParamAcceptedTrace {W : Nat} (inp : Nat → SkidInput (BitVec W)) :
    Nat → List (BitVec W)
  | 0 => []
  | t + 1 => genParamAcceptedTrace inp t ++ rtlInStepList (genParamRun inp t) (inp t)

/-- Cumulative emitted outputs of the generated model. -/
def genParamEmittedTrace {W : Nat} (inp : Nat → SkidInput (BitVec W)) :
    Nat → List (BitVec W)
  | 0 => []
  | t + 1 => genParamEmittedTrace inp t ++ rtlOutStepList (genParamRun inp t) (inp t)

/-- **Backpressure stability, generated side, at every width.**  While the
downstream is not ready, the generated output valid and data are stable. -/
theorem yosysSkidParam_output_stable (W : Nat)
    (inp : Nat → SkidInput (BitVec W)) (t : Nat)
    (hval : (genOutParam (genParamRun inp t)).outValid = true)
    (hnr : (inp t).outReady = false) :
    (genOutParam (genParamRun inp (t + 1))).outValid = true ∧
      (genOutParam (genParamRun inp (t + 1))).outData =
        (genOutParam (genParamRun inp t)).outData := by
  have hval' : (rtlSkidOut (rtlSkidRun inp t)).outValid = true := by
    simpa only [← yosysSkidParam_run, ← yosysSkidParam_out] using hval
  have h := rtlSkid_output_stable inp t hval' hnr
  simpa only [yosysSkidParam_run, yosysSkidParam_out] using h

/-- **Data integrity, generated side, at every width.**  Emitted beats are a
prefix of accepted beats up to the buffered queue. -/
theorem yosysSkidParam_data_integrity (W : Nat)
    (inp : Nat → SkidInput (BitVec W)) (t : Nat) :
    genParamEmittedTrace inp t ++ (rtlSkidAbs (genParamRun inp t)).queue =
      genParamAcceptedTrace inp t := by
  have hEA :
      ∀ t, genParamEmittedTrace inp t = rtlEmittedTrace inp t ∧
        genParamAcceptedTrace inp t = rtlAcceptedTrace inp t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
        obtain ⟨ihE, ihA⟩ := ih
        constructor <;>
          simp [genParamEmittedTrace, rtlEmittedTrace, genParamAcceptedTrace,
            rtlAcceptedTrace, ihE, ihA, yosysSkidParam_run]
  obtain ⟨hE, hA⟩ := hEA t
  rw [hE, hA, yosysSkidParam_run]
  exact rtlSkid_data_integrity inp t

/-- **Bounded occupancy, generated side, at every width.**  The abstract queue
of the generated trajectory never holds more than two beats. -/
theorem yosysSkidParam_bounded_occupancy (W : Nat)
    (inp : Nat → SkidInput (BitVec W)) (t : Nat) :
    (rtlSkidAbs (genParamRun inp t)).queue.length ≤ 2 := by
  rw [yosysSkidParam_trace]
  exact skid_bounded_occupancy inp t

end SilicaMine.Spec
