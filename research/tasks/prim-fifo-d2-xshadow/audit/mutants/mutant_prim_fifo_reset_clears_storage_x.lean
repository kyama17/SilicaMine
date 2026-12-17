/-
MUTANT (must be rejected): the reset branch of `primFifoXShadowStep` replaces
the reset-less `$dff` storage with known `.zero` instead of holding `s.mem`.
Killed by `primFifoXShadow_reset_keeps_storage_x` and
`primFifoXShadow_nonvacuous`: an existing `.x` in a `$dff` storage lane must
persist across asserted active-low reset (the pinned `$dff` cell has no ARST
parameter), while the mutant clears it to `.zero`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: reset branch clears the `$dff` storage to `.zero`. -/
def primFifoXShadowStepMut (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := primFifoD2WptrArst
      rptr := primFifoD2RptrArst
      underRst := primFifoD2UnderRstArst
      mem := fun _ _ => .zero }
  else
    primFifoXShadowStep s rst_n i

/-- The kill: reset must preserve an `.x` storage lane, not clear it. -/
theorem mutant_prim_fifo_reset_clears_storage_x
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (lane : Fin 2) (bit : Fin 8) (hx : s.mem lane bit = .x) :
    (primFifoXShadowStepMut s .zero i).mem lane bit = .x := by
  simp [primFifoXShadowStepMut, primFifoD2WptrArst, primFifoD2RptrArst,
    primFifoD2UnderRstArst, hx]

end SilicaMine.Spec.Mutants
