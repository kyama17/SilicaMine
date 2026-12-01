import SilicaMine.Spec.YosysFifoParam

/-!
# G2 skeleton: frozen target statements for `yosys-fifo-param`

The six target theorem *types* of `contract.json` (`formal.statement`,
`reset_statement`, `init_statement`, `output_statement`, `run_statement`,
`trace_statement`), elaborated against the generated symbolic module before the
proofs exist.  The bodies are `sorry` on purpose: this file lives outside
`SilicaMine/`, so it is never imported by the library build and cannot pollute
`verify.sh`; it exists only to check that the statements typecheck with
`set_option autoImplicit false` at Gate G2.

    lake env lean research/tasks/yosys-fifo-param/sketches/Skeleton.lean
-/

set_option autoImplicit false

namespace SilicaMine.Spec.YosysFifoParamSkeleton

open SilicaMine.Spec SilicaMine.Protocol
open SilicaMine.Spec.YosysFifoParam

/-- Decode the generated state into the hand model. -/
def toRtl {W : Nat} (s : GState W) : RtlFifoState (BitVec W) 1 where
  head := s.head.toNat
  tail := s.tail.toNat
  count := s.count.toNat
  mem := s.mem

abbrev gStep {W : Nat} (s : GState W) (rst_n : Bool)
    (i : FifoInput (BitVec W)) : GState W :=
  step s rst_n i

abbrev gOut {W : Nat} (s : GState W) : FifoOutput (BitVec W) :=
  out s

abbrev gInit (W : Nat) : GState W :=
  init W

def gRun {W : Nat} (inp : Nat → FifoInput (BitVec W)) : Nat → GState W
  | 0 => gInit W
  | t + 1 => gStep (gRun inp t) true (inp t)

theorem yosysFifoParam_step (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i := by
  sorry

theorem yosysFifoParam_reset (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    gStep s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  sorry

theorem yosysFifoParam_init (W : Nat) :
    toRtl (gInit W) = rtlFifoInit (α := BitVec W) 1 := by
  sorry

theorem yosysFifoParam_out (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    gOut s = rtlFifoOut 1 (toRtl s) i := by
  sorry

theorem yosysFifoParam_run (W : Nat) (inp : Nat → FifoInput (BitVec W)) :
    ∀ t, toRtl (gRun inp t) = rtlFifoRun 1 inp t := by
  sorry

theorem yosysFifoParam_trace (W : Nat) (inp : Nat → FifoInput (BitVec W))
    (t : Nat) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec W)).run inp t := by
  sorry

end SilicaMine.Spec.YosysFifoParamSkeleton
