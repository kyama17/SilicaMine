import SilicaMine.Spec.YosysPrimFifo
import Mathlib

set_option autoImplicit false

namespace SilicaMine.Spec.Gen.PrimFifoD2

-- Frozen state and step are imported; only the cone observables are new.
def gFull (s : GState) : Bool := s.wptr == s.rptr + 2
def gDepth (s : GState) : Nat := 0 -- placeholder, replaced by the generated cone

end SilicaMine.Spec.Gen.PrimFifoD2

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimFifoD2

theorem primFifo_full_o_iff_count_eq_two (s : GState) (h : primFifoInv s) :
    gFull s = true ↔ (toRtl s).count = 2 := by
  sorry

theorem primFifo_depth_o_eq_count (s : GState) (h : primFifoInv s) :
    gDepth s = (toRtl s).count := by
  sorry

theorem primFifo_full_o_iff_abstract_full
    (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    gFull (gRun inp t) = true ↔
      ((fifoCircuit 1 (BitVec 8)).run inp t).length = fifoDepth 1 := by
  sorry

end SilicaMine.Spec
