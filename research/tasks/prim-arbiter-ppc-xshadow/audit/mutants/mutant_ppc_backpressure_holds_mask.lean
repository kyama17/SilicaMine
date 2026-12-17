/-
MUTANT (must be rejected): `ppcMaskNextX` holds `s.mask` in the
`v && !ready` backpressure branch instead of returning the prefix-OR word `p`
(a misreading of the existing backpressure-lock comment).  Killed by
`primArbPpcXShadow_maskNext_backpressure_branch`,
`primArbPpcXShadow_backpressure_counterexample` and
`primArbPpcXShadow_known_maskNext_compatible`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimArbiterPpcXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant mask update: hold `s.mask` on backpressure instead of `p`. -/
def ppcMaskNextXMut (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  let p := ppcPrefixOr (ppcArbReqX s req)
  let v := ppcOrAll req
  let shift := ppcShiftLeftX p
  fun i =>
    mux4 (and4 v ready) (shift i)
      (mux4 (and4 v (not4 ready)) (s.mask i) (s.mask i))

/-- The kill: with a present request and ready=.zero the next mask is `p`. -/
theorem mutant_ppc_backpressure_holds_mask
    (s : PpcXShadowState) (req : Fin 4 → FourState)
    (hv : ppcOrAll req = .one) :
    ∀ i : Fin 4, ppcMaskNextXMut s req .zero i =
      ppcPrefixOr (ppcArbReqX s req) i := by
  intro i
  simp [ppcMaskNextXMut, hv, and4, not4, mux4]

end SilicaMine.Spec.Mutants
