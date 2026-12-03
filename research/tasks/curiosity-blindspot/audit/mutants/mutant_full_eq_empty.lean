import SilicaMine.Spec.PrimFifoObservables
import Mathlib

set_option autoImplicit false

namespace SilicaMine.Spec.BlindspotMutantFull

open SilicaMine.Spec.Gen.PrimFifoD2
open SilicaMine.Spec.PrimFifoLink
open SilicaMine.Protocol

/-- Mutant `full_eq_empty`: `full_o` reads the empty comparator (net 55). -/
def badFull (s : GState) : Bool := s.wptr == s.rptr

def sEmpty : GState := ⟨0, 0, false, fun _ => 0⟩

/-- Refuted by the empty state: badFull = true but count = 0. -/
theorem mutant_full_eq_empty :
    badFull sEmpty = true ↔ (toRtl sEmpty).count = 2 := by
  decide

end SilicaMine.Spec.BlindspotMutantFull
