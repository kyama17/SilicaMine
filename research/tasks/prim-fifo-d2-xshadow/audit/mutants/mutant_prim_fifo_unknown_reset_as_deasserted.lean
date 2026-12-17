/-
MUTANT (must be rejected): `primFifoXShadowStep` treats `rst_n = .x/.z` as
the deasserted `.one` branch instead of the explicit conservative all-`.x`
branch. Killed by `primFifoXShadow_unknown_reset_all_x`: any reset port value
outside `.zero`/`.one` must set `wptr`, `rptr`, `underRst` and all `mem`
lanes to `.x`, never silently act as deasserted.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: unknown reset values follow the deasserted `.one` branch. -/
def primFifoXShadowStepMut (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    primFifoXShadowStep s .zero i
  else
    primFifoXShadowStep s .one i

/-- The kill: unknown reset must produce the conservative all-`.x` result. -/
theorem mutant_prim_fifo_unknown_reset_as_deasserted
    (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8))
    (hunk : ¬ (rst_n = .zero ∨ rst_n = .one)) :
    (primFifoXShadowStepMut s rst_n i).wptr =
      (fun _ : Fin 2 => FourState.x) := by
  have h0 : rst_n ≠ .zero := by intro h; exact hunk (Or.inl h)
  simp [primFifoXShadowStepMut, h0]

end SilicaMine.Spec.Mutants
