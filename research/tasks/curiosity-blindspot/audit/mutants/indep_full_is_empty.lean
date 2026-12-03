import SilicaMine.Spec.PrimFifoObservables
import Mathlib

set_option autoImplicit false

namespace SilicaMine.Spec.BlindspotIndep

open SilicaMine.Spec.Gen.PrimFifoD2
open SilicaMine.Spec.PrimFifoLink
open SilicaMine.Protocol

/-- Independent mutant, written from the contract only: `full_o` is the
    empty comparator `wptr == rptr` instead of the wrap comparator. -/
def badFull (s : GState) : Bool := s.wptr == s.rptr

def sFull : GState := ⟨2, 0, false, fun _ => 0⟩

/-- Refuted at the full state: badFull = false but count = 2. -/
theorem indep_full_is_empty :
    badFull sFull = true ↔ (toRtl sFull).count = 2 := by
  decide

end SilicaMine.Spec.BlindspotIndep
