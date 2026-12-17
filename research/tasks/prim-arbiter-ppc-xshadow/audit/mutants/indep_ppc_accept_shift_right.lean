/-
MUTANT (must be rejected; Stage 4 reviewer-authored from contract semantics
only): in the acceptance branch (`v = .one`, `ready = .one`),
`ppcMaskNextX` uses a right shift `[p1, p2, p3, 0]` instead of the contract's
left shift with zero fill `[0, p0, p1, p2]` (`ppcShiftLeftX`).  The bit order
of the 4-bit mask is lane 0 = LSB, so this shifts the wrong way and changes
which requester is masked next.

Killed by `primArbPpcXShadow_maskNext_accept_branch`,
`primArbPpcXShadow_known_maskNext_compatible` and
`primArbPpcXShadow_known_step_compatible`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimArbiterPpcXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant right shift with zero fill: `[p1, p2, p3, 0]`. -/
def ppcShiftRightXMut (p : Fin 4 → FourState) : Fin 4 → FourState :=
  fun i =>
    if i.val = 0 then p 1
    else if i.val = 1 then p 2
    else if i.val = 2 then p 3
    else .zero

/-- Mutant mask update: wrong shift direction in the acceptance branch. -/
def ppcMaskNextXMut (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  let p := ppcPrefixOr (ppcArbReqX s req)
  let v := ppcOrAll req
  let shift := ppcShiftRightXMut p
  fun i =>
    mux4 (and4 v ready) (shift i)
      (mux4 (and4 v (not4 ready)) (p i) (s.mask i))

/-- The kill: with a present request and ready=.one the next mask must be
`ppcShiftLeftX` (`[0, p0, p1, p2]`), not a right shift. -/
theorem indep_ppc_accept_shift_right
    (s : PpcXShadowState) (req : Fin 4 → FourState)
    (hv : ppcOrAll req = .one) :
    ∀ i : Fin 4, ppcMaskNextXMut s req .one i =
      ppcShiftLeftX (ppcPrefixOr (ppcArbReqX s req)) i := by
  intro i
  simp [ppcMaskNextXMut, ppcShiftRightXMut, ppcShiftLeftX, hv,
    and4, not4, mux4]

end SilicaMine.Spec.Mutants
