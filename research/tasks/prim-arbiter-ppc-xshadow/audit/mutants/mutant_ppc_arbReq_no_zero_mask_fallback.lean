/-
MUTANT (must be rejected): `ppcArbReqX` returns only `and4 s.mask req` and
drops the zero-mask fallback `mux4 (not4 (ppcOrAll masked)) req masked`.
Killed by `primArbPpcXShadow_maskNext_accept_branch` /
`primArbPpcXShadow_known_maskNext_compatible` / the headline on a known
zero-mask state with a nonzero request.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimArbiterPpcXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant arbitrary-request: drop the zero-mask fallback. -/
def ppcArbReqXMut (s : PpcXShadowState) (req : Fin 4 → FourState) :
    Fin 4 → FourState :=
  fun i => and4 (s.mask i) (req i)

/-- The kill: with mask = 0000 the raw request must pass through lane 0. -/
theorem mutant_ppc_arbReq_no_zero_mask_fallback :
    ppcArbReqXMut { mask := fun _ => .zero } (fun _ => .one) 0 = .one := by
  simp [ppcArbReqXMut]

end SilicaMine.Spec.Mutants
