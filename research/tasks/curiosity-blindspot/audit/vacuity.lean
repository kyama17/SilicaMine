import SilicaMine.Spec.PrimFifoObservables
import Mathlib

set_option autoImplicit false

namespace SilicaMine.Spec.BlindspotVacuity

open SilicaMine.Spec.Gen.PrimFifoD2

def sEmpty : GState := ⟨0, 0, false, fun _ => 0⟩
def sFull : GState := ⟨2, 0, false, fun i => if i = 0 then 0x5A else 0xA5⟩

example : primFifoInv sEmpty := by simp [primFifoInv, sEmpty]
example : primFifoInv sFull := by simp [primFifoInv, sFull]

example : gFull sEmpty = false := by decide
example : gFull sFull = true := by decide
example : gDepth sEmpty = 0 := by rfl
example : gDepth sFull = 2 := by decide

end SilicaMine.Spec.BlindspotVacuity
