/-
MUTANT (must be rejected): the asserted-reset branch of
`primFifoXShadowStep` sets the pinned `$adff` `under_rst` cell
(`$procdff$150`) to known `.zero` instead of its measured active-low
`ARST_VALUE = 1`. Authored at Stage 4 from `contract.json` only.

The pinned JSON parameters require `under_rst` ARST `1`
(`storageHasReset = false` for `$dff` storage, but `underRstArstValue = "1"`
for the `$adff`). Killed by
`primFifoXShadow_reset_keeps_storage_x` / `primFifoXShadow_nonvacuous`
(reset result must have `underRst = FourState.one`) and by the reset
compatibility leaf / headline.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.IndependentReviewMutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: reset branch sets `underRst` to `.zero`, ignoring the pinned
`$adff` `ARST_VALUE = 1`. -/
def primFifoXShadowStepMut (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := primFifoD2WptrArst
      rptr := primFifoD2RptrArst
      underRst := .zero
      mem := s.mem }
  else
    primFifoXShadowStep s rst_n i

/-- The kill: asserted active-low reset must set `underRst` to pinned ARST
value `1` and preserve `$dff` storage, not force `underRst = .zero`. -/
theorem indep_prim_fifo_reset_wrong_underrst_arst
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (lane : Fin 2) (bit : Fin 8) (hx : s.mem lane bit = .x) :
    (primFifoXShadowStepMut s .zero i).mem lane bit = .x ∧
      (primFifoXShadowStepMut s .zero i).wptr =
        (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStepMut s .zero i).rptr =
        (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStepMut s .zero i).underRst = FourState.one := by
  simp [primFifoXShadowStepMut, hx]

end SilicaMine.Spec.IndependentReviewMutants
