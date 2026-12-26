/-
MUTANT (must be rejected): the asserted-reset branch of the pinned FIFO
shadow keeps the current `wptr`/`rptr` registers instead of loading the
measured `$adff` ARST values `00`/`00`. Authored at Stage 4 from
`contract.json` semantics only (independent of the implementer's mutants).

Contract: `primFifoXShadow_reset_keeps_storage_x` / reset branch sets the
pinned reset values (`wptr = 00`, `rptr = 00`, `underRst = 1`) and only the
reset-less `$dff` storage is held.  This mutant violates the pointer-reset
requirement: it leaves `wptr = .one` unchanged after asserted reset, so the
clean invariant after reset (`primFifoXBridgePointersKnown` with ARST pointer
values) cannot hold for arbitrary initial pointer registers.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.IndependentReviewMutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant step: asserted reset holds the old pointer registers instead of
loading the pinned ARST `00` values. -/
def primFifoXShadowStepMutResetHoldsPtrs (s : PrimFifoXShadowState)
    (rst_n : FourState) (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := s.wptr
      rptr := s.rptr
      underRst := .one
      mem := s.mem }
  else
    primFifoXShadowStep s rst_n i

/-- The kill: from an initial `wptr 0 = .one`, asserted reset must load the
pinned ARST low bit `.zero`; holding the old register keeps it `.one`. -/
theorem indep_reset_holds_pointer_regs
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hw0 : s.wptr 0 = .one) :
    (primFifoXShadowStepMutResetHoldsPtrs s .zero i).wptr 0 = .zero := by
  simp [primFifoXShadowStepMutResetHoldsPtrs, hw0]

end SilicaMine.Spec.IndependentReviewMutants
