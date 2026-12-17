/-
MUTANT (must be rejected): the reset branch of `ppcXStep` holds the previous
mask instead of clearing to the pinned `$adff` `$procdff$71` `ARST_VALUE = 0000`.
Killed by `primArbPpcXShadow_reset_clears_mask_x` and
`primArbPpcXShadow_reset_witness`: asserted active-low reset must clear every
mask lane to `.zero`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimArbiterPpcXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: asserted active-low reset holds the old mask. -/
def ppcXStepMut (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState) : PpcXShadowState :=
  if rst_n = .zero then
    s
  else if rst_n = .one then
    { mask := ppcMaskNextX s req ready }
  else
    { mask := fun _ => .x }

/-- The kill: asserted reset must clear lane `i` to `.zero`, not hold `s.mask`. -/
theorem mutant_ppc_reset_holds_mask
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (i : Fin 4) :
    (ppcXStepMut s .zero req ready).mask i = .zero := by
  simp [ppcXStepMut]

end SilicaMine.Spec.Mutants
