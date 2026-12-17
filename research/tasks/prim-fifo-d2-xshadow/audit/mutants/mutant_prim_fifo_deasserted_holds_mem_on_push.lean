/-
MUTANT (must be rejected): the deasserted branch of `primFifoXShadowStep`
always holds the old `s.mem` and ignores the push-selected lane update.
Killed by `primFifoXShadow_deasserted_push_writes_lane0` and
`primFifoXShadow_deasserted_step_compatible` / the headline compatibility
theorem: a non-full push must overwrite storage lane 0 with the encoded
`inData` bits.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: deasserted branch holds storage on a push. -/
def primFifoXShadowStepMut (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .one then
    { (primFifoXShadowStep s .one i) with mem := s.mem }
  else
    primFifoXShadowStep s rst_n i

/-- The kill: non-full push must write lane 0, not hold `s.mem`. -/
theorem mutant_prim_fifo_deasserted_holds_mem_on_push
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .zero) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) (bit : Fin 8) :
    (primFifoXShadowStepMut s .one i).mem 0 bit =
      primFifoBool4 (i.inData.getLsbD bit.val) := by
  simp [primFifoXShadowStepMut, hunder, hin, hnotfull, hw0]

end SilicaMine.Spec.Mutants
