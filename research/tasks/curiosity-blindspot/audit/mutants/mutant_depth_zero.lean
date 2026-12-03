import SilicaMine.Spec.PrimFifoObservables
import Mathlib

set_option autoImplicit false

namespace SilicaMine.Spec.BlindspotMutantDepth

open SilicaMine.Spec.Gen.PrimFifoD2
open SilicaMine.Spec.PrimFifoLink
open SilicaMine.Protocol

/-- Mutant `depth_zero`: `depth_o` tied to zero. -/
def badDepth (_s : GState) : Nat := 0

def sFull : GState := ⟨2, 0, false, fun _ => 0⟩

/-- Refuted by the full state: badDepth = 0 but count = 2. -/
theorem mutant_depth_zero :
    badDepth sFull = (toRtl sFull).count := by
  decide

end SilicaMine.Spec.BlindspotMutantDepth
