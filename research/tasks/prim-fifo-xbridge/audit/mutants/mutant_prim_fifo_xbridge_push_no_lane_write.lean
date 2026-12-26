/-
MUTANT (must be rejected): the deasserted push branch holds `mem` instead of
writing the known encoded `inData` bits to the selected lane.
Killed by `primFifoXBridge_clean_inv_step` /
`primFifoXBridge_clean_reset_output_known`: a non-full push must make the
newly occupied lane known (write-before-read).

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant transition: deasserted branch discards the storage write. -/
def primFifoXShadowStepMutHoldMem (s : PrimFifoXShadowState)
    (rst_n : FourState) (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .one then
    { (primFifoXShadowStep s .one i) with mem := s.mem }
  else
    primFifoXShadowStep s rst_n i

/-- The mutant fails the non-full push lane-0 write contract. -/
theorem mutant_prim_fifo_xbridge_push_no_lane_write
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .zero) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) (bit : Fin 8) :
    (primFifoXShadowStepMutHoldMem s .one i).mem 0 bit =
      primFifoBool4 (i.inData.getLsbD bit.val) := by
  simp [primFifoXShadowStepMutHoldMem, hunder, hin, hnotfull, hw0]

end SilicaMine.Spec.Mutants
