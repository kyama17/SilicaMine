import SilicaMine.Spec.YosysSkidParam

/-!
# G2 skeleton: frozen target statements for `yosys-param`

The six target theorem *types* of `contract.json` (`formal.statement`,
`reset_statement`, `init_statement`, `output_statement`, `run_statement`,
`trace_statement`), elaborated against the generated symbolic module before the
proofs exist.  The bodies are `sorry` on purpose: this file lives outside
`SilicaMine/`, so it is never imported by the library build and cannot pollute
`verify.sh`; it exists only to check that the statements typecheck with
`set_option autoImplicit false` at Gate G2.

    lake env lean research/tasks/yosys-param/sketches/Skeleton.lean
-/

set_option autoImplicit false

namespace SilicaMine.Spec.YosysSkidParamSkeleton

open SilicaMine.Spec SilicaMine.Protocol

abbrev genStepParam {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  YosysSkidParam.step s rst_n i

abbrev genOutParam {W : Nat} (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=
  YosysSkidParam.out s

abbrev genInitParam (W : Nat) : RtlSkidState (BitVec W) :=
  YosysSkidParam.init W

def genParamRun {W : Nat} (inp : Nat → SkidInput (BitVec W)) :
    Nat → RtlSkidState (BitVec W)
  | 0 => genInitParam W
  | t + 1 => genStepParam (genParamRun inp t) true (inp t)

theorem yosysSkidParam_step (W : Nat) (s : RtlSkidState (BitVec W))
    (i : SkidInput (BitVec W)) :
    genStepParam s true i = rtlSkidStep s i := by
  sorry

theorem yosysSkidParam_reset (W : Nat) (s : RtlSkidState (BitVec W))
    (i : SkidInput (BitVec W)) :
    genStepParam s false i = genInitParam W := by
  sorry

theorem yosysSkidParam_init (W : Nat) :
    genInitParam W = rtlSkidInit (α := BitVec W) := by
  sorry

theorem yosysSkidParam_out (W : Nat) (s : RtlSkidState (BitVec W)) :
    genOutParam s = rtlSkidOut s := by
  sorry

theorem yosysSkidParam_run (W : Nat) (inp : Nat → SkidInput (BitVec W)) :
    ∀ t, genParamRun inp t = rtlSkidRun inp t := by
  sorry

theorem yosysSkidParam_trace (W : Nat) (inp : Nat → SkidInput (BitVec W))
    (t : Nat) :
    rtlSkidAbs (genParamRun inp t) = (skidCircuit (BitVec W)).run inp t := by
  sorry

end SilicaMine.Spec.YosysSkidParamSkeleton
