import SilicaMine.Spec.PrimFifoObservables
import Mathlib

set_option autoImplicit false

namespace SilicaMine.Spec.BlindspotMutantUnder

open SilicaMine.Spec.Gen.PrimFifoD2
open SilicaMine.Spec.PrimFifoLink
open SilicaMine.Protocol

/-- Mutant `under_no_reset`: the `under_rst` ARST is tied off, so the flag
    never clears after reset deassertion. -/
def badStep (s : GState) (_i : FifoInput (BitVec 8)) : GState :=
  { s with underRst := true }

def sPost : GState := ⟨0, 0, true, fun _ => 0⟩

/-- Refuted at the post-reset state: the mutant keeps underRst = true. -/
def iIdle : FifoInput (BitVec 8) := ⟨false, 0, false⟩

theorem mutant_under_no_reset :
    (badStep sPost iIdle).underRst = (gStep sPost true iIdle).underRst := by
  decide

end SilicaMine.Spec.BlindspotMutantUnder
