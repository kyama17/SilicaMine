import SilicaMine.Spec.YosysSkid

/-!
# Vacuity witness for `yosys-translator`

These are concrete evaluations of the **generated** model (not `rfl` against
the hand model): each `example` is closed by `decide` on a fully concrete
state/input/run, so a vacuous or trivial generated model cannot pass.

Matches `contract.json` `acceptance.vacuity_content`:

1. a backpressured accept at `2'b10` moves `{true,1,false,0}` to
   `{true,1,true,1}`;
2. reset on a non-initial state gives `genInit`;
3. the output of `{true,1,true,0}` is `{outValid=true, outData=some 1, inReady=false}`;
4. a three-cycle run on `1, 1, drain` has queue `[1,1]` after the first two
   cycles and emits `1` at cycle 2, and data integrity holds on that stream.
-/

set_option autoImplicit false

namespace YosysSkidAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The three-cycle stream `1, 1, drain`. -/
def inp3 : Nat → SkidInput (BitVec 1)
  | 0 => { inValid := true, inData := 1, outReady := false }
  | 1 => { inValid := true, inData := 1, outReady := false }
  | _ => { inValid := false, inData := 0, outReady := true }

/-- (1) Accept under backpressure at `2'b10`. -/
example :
    genStep { mainValid := true, mainData := 1, skidValid := false, skidData := 0 }
        true { inValid := true, inData := 1, outReady := false } =
      { mainValid := true, mainData := 1, skidValid := true, skidData := 1 } := by
  decide

/-- (2) Reset on a non-initial state. -/
example :
    genStep { mainValid := true, mainData := 1, skidValid := false, skidData := 0 }
        false { inValid := true, inData := 1, outReady := false } = genInit := by
  decide

/-- (3) Combinational output of `{true,1,true,0}`. -/
example :
    genOut { mainValid := true, mainData := 1, skidValid := true, skidData := 0 } =
      { outValid := true, outData := some 1, inReady := false } := by
  decide

/-- (4a) After the first two cycles the queue holds both beats. -/
example : (rtlSkidAbs (genSkidRun inp3 2)).queue = [1, 1] := by
  decide

/-- (4b) Cycle 2 onwards drains: the output step at cycle 2 emits the beat. -/
example : rtlOutStepList (genSkidRun inp3 2) (inp3 2) = [1] := by
  decide

/-- (4c) The drained state keeps the (now ignored) skid data and has queue `[1]`. -/
example : (rtlSkidAbs (genSkidRun inp3 3)).queue = [1] := by
  decide

/-- (4d) Data integrity holds on the concrete three-cycle stream. -/
example :
    genEmittedTrace inp3 3 ++ (rtlSkidAbs (genSkidRun inp3 3)).queue =
      genAcceptedTrace inp3 3 := by
  decide

/-- The generated init is the reset state (a second, independent check of (2)). -/
example : genInit = { mainValid := false, mainData := 0, skidValid := false, skidData := 0 } := by
  decide

end YosysSkidAudit
