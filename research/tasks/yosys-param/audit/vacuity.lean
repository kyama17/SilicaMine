import SilicaMine.Spec.YosysSkidParamLink

/-!
# Vacuity witness for `yosys-param` (symbolic `DATA_W`)

These are concrete evaluations of the **generated** model
(`SilicaMine/Spec/YosysSkidParam.lean`, emitted at `{W : Nat}` from the
six-member Yosys family).  They are not `rfl` against the hand model: each
`example` is closed by `decide` on a fully concrete state/input/run, so a
vacuous or width-collapsed generated model cannot pass.

Two widths are exercised, `W = 1` and `W = 5` (contract
`acceptance.two_width_requirement`), so neither the model nor the audit can be
an artefact of a single width.  `W = 5` is the width used by the mutant
witnesses; `W = 1` is the already-frozen `DATA_W = 1` instance.

Matches `contract.json` `acceptance.vacuity_content`:

1. `W = 5`, state `{true,5,false,0}` with input `{true,31,false}` (a
   backpressured accept at `2'b10`) gives `{true,5,true,31}`;
2. the same state with `rst_n = false` gives `genInitParam 5`;
3. `genOutParam {true,19,false,0} = {outValid=true, outData=some 19,
   inReady=true}`, and the `none` side of the gate
   (`{false,19,false,0}` gives `outData = none`);
4. the three-cycle stream `3 / 21 / drain` at `W = 5` gives
   `{true,3,false,0}` at `t = 1`, `{true,21,false,0}` at `t = 2`, and the
   output `{true, some 21, true}` at `t = 2`;
5. the `W = 1` analogues of the accept, the reset, the `some`/`none` gate and
   the three-cycle stream, so the file is not an artefact of the larger width.
-/

set_option autoImplicit false

namespace YosysSkidParamAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- `RtlSkidState` is a four-field record; this is the only instance `decide`
needs here (neither the hand model nor the generated one derives it). -/
instance (W : Nat) : DecidableEq (RtlSkidState (BitVec W)) := fun a b =>
  decidable_of_iff
    ((a.mainValid, a.skidValid, a.mainData, a.skidData) =
      (b.mainValid, b.skidValid, b.mainData, b.skidData))
    (by
      rcases a with ⟨a1, a2, a3, a4⟩
      rcases b with ⟨b1, b2, b3, b4⟩
      simp [RtlSkidState.mk.injEq, and_left_comm])

/-! ## `W = 5` -/

/-- (1) Accept under backpressure at `2'b10`: `{true,5,false,0}` and
`{true,31,false}` give `{true,5,true,31}` (the payload register holds, the new
beat fills the skid register). -/
example :
    genStepParam (W := 5)
        { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        true { inValid := true, inData := 31, outReady := false } =
      { mainValid := true, mainData := 5, skidValid := true, skidData := 31 } := by
  decide

/-- (2) Reset on a non-initial state loads `genInitParam 5` (four zero/false
fields; the two data fields are `BitVec.ofNat W 0`). -/
example :
    genStepParam (W := 5)
        { mainValid := true, mainData := 31, skidValid := true, skidData := 7 }
        false { inValid := true, inData := 12, outReady := true } =
      genInitParam 5 := by
  decide

/-- (2') The value of `genInitParam 5`, written out. -/
example :
    genInitParam 5 =
      { mainValid := false, mainData := 0, skidValid := false, skidData := 0 } := by
  decide

/-- (3) The `some` side of the `out_data` gate. -/
example :
    genOutParam (W := 5)
        { mainValid := true, mainData := 19, skidValid := false, skidData := 0 } =
      { outValid := true, outData := some 19, inReady := true } := by
  decide

/-- (3') The `none` side of the gate: `mainValid = false` hides the payload. -/
example :
    genOutParam (W := 5)
        { mainValid := false, mainData := 19, skidValid := false, skidData := 0 } =
      { outValid := false, outData := none, inReady := true } := by
  decide

/-- The three-cycle stream `3 / 21 / drain`. -/
def stream5 : Nat → SkidInput (BitVec 5)
  | 0 => { inValid := true, inData := 3, outReady := false }
  | 1 => { inValid := true, inData := 21, outReady := true }
  | _ => { inValid := false, inData := 0, outReady := true }

/-- (4a) After the first cycle the queue holds `3`. -/
example : genParamRun stream5 1 =
    { mainValid := true, mainData := 3, skidValid := false, skidData := 0 } := by
  decide

/-- (4b) Cycle 1 accepts `21` and drains `3`, so the state at `t = 2` is `21`. -/
example : genParamRun stream5 2 =
    { mainValid := true, mainData := 21, skidValid := false, skidData := 0 } := by
  decide

/-- (4c) The output at `t = 2` presents the accepted beat. -/
example : genOutParam (genParamRun stream5 2) =
    { outValid := true, outData := some 21, inReady := true } := by
  decide

/-- (4d) The drain at `t = 3` clears `mainValid`; the abstract queue is empty
(the payload register keeps `21`, which the abstraction discards). -/
example : genParamRun stream5 3 =
    { mainValid := false, mainData := 21, skidValid := false, skidData := 0 } := by
  decide

example : (rtlSkidAbs (genParamRun stream5 3)).queue = [] := by
  decide

/-! ## `W = 1` (the frozen `DATA_W = 1` instance) -/

/-- (5a) The `W = 1` analogue of (1). -/
example :
    genStepParam (W := 1)
        { mainValid := true, mainData := 1, skidValid := false, skidData := 0 }
        true { inValid := true, inData := 1, outReady := false } =
      { mainValid := true, mainData := 1, skidValid := true, skidData := 1 } := by
  decide

/-- (5b) The `W = 1` analogue of (2). -/
example :
    genStepParam (W := 1)
        { mainValid := true, mainData := 1, skidValid := true, skidData := 1 }
        false { inValid := true, inData := 0, outReady := true } =
      genInitParam 1 := by
  decide

/-- (5c) The `W = 1` analogue of (3) and (3'): both sides of the gate. -/
example :
    genOutParam (W := 1)
        { mainValid := true, mainData := 1, skidValid := false, skidData := 0 } =
      { outValid := true, outData := some 1, inReady := true } := by
  decide

example :
    genOutParam (W := 1)
        { mainValid := false, mainData := 1, skidValid := true, skidData := 0 } =
      { outValid := false, outData := none, inReady := false } := by
  decide

/-- The three-cycle stream `1 / 1 / drain`. -/
def stream1 : Nat → SkidInput (BitVec 1)
  | 0 => { inValid := true, inData := 1, outReady := false }
  | 1 => { inValid := true, inData := 1, outReady := true }
  | _ => { inValid := false, inData := 0, outReady := true }

/-- (5d) The `W = 1` analogue of the stream. -/
example : genParamRun stream1 1 =
    { mainValid := true, mainData := 1, skidValid := false, skidData := 0 } := by
  decide

example : genParamRun stream1 2 =
    { mainValid := true, mainData := 1, skidValid := false, skidData := 0 } := by
  decide

example : genOutParam (genParamRun stream1 2) =
    { outValid := true, outData := some 1, inReady := true } := by
  decide

end YosysSkidParamAudit
