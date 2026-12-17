/-
MUTANT (must be rejected): `ppcXStep` treats the unknown reset values `.x`/`.z`
as the deasserted `.one` branch instead of taking the explicit conservative
all-`.x` branch.  Killed by `primArbPpcXShadow_unknown_reset_all_x` (F5).

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimArbiterPpcXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: only `.zero` resets; every other port value including `.x`/`.z`
runs the deasserted `ppcMaskNextX` update. -/
def ppcXStepMut (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState) : PpcXShadowState :=
  if rst_n = .zero then
    { mask := ppcN4MaskArst }
  else
    { mask := ppcMaskNextX s req ready }

/-- The kill: unknown reset `.x` must yield the all-`.x` branch. -/
theorem mutant_ppc_unknown_reset_as_deasserted
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState) :
    (ppcXStepMut s .x req ready).mask = (fun _ : Fin 4 => .x) := by
  simp [ppcXStepMut]

end SilicaMine.Spec.Mutants
