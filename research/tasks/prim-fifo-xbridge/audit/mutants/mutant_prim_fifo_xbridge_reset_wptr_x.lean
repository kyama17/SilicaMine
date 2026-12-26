/-
MUTANT (must be rejected): the asserted-reset branch sets `wptr` to `.x`
instead of the pinned `$adff` ARST value `00` (all lanes `.zero`).
Killed by `primFifoXBridge_clean_inv_after_reset` /
`primFifoXBridge_clean_reset_output_known`: reset state pointers must be
known (`primFifoXBridgePointersKnown`), not `.x`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant transition: asserted reset corrupts `wptr` to `.x`. -/
def primFifoXShadowStepMutResetWptrX (s : PrimFifoXShadowState)
    (rst_n : FourState) (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := fun _ => .x
      rptr := fun _ => .zero
      underRst := .one
      mem := s.mem }
  else
    primFifoXShadowStep s rst_n i

/-- The mutant's reset state fails the pointer-known part of CleanInv. -/
theorem mutant_prim_fifo_xbridge_reset_wptr_x
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)) :
    primFifoXBridgePointersKnown
      (primFifoXShadowStepMutResetWptrX s .zero i) := by
  simp [primFifoXShadowStepMutResetWptrX, primFifoXBridgePointersKnown,
    primFifoXBridgeFourKnown]

end SilicaMine.Spec.Mutants
