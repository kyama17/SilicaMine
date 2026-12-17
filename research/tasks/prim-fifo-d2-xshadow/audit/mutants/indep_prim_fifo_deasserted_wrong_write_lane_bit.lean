/-
MUTANT (must be rejected): in the deasserted branch of
`primFifoXShadowStep`, the storage lane-match equality uses pointer bit 1
(`s.wptr 1`, the MSB) instead of the low pointer bit 0 (`s.wptr 0`, the LSB).
Authored at Stage 4 from `contract.json` only.

The contract requires storage update per lane/bit by `mux4` over the push
condition and lane-match equality with low pointer bit `s.wptr 0`, matching
`Function.update` on `wptr.toNat % 2` and the frozen generated
`Gen.PrimFifoD2.step`. Killed by
`primFifoXShadow_deasserted_push_writes_lane0` and by
`primFifoXShadow_deasserted_step_compatible` /
`primFifoXShadow_known_step_compatible`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.IndependentReviewMutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: deasserted storage lane match is driven by pointer bit 1
rather than the contract's low pointer bit 0. -/
def primFifoXShadowStepMut (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    primFifoXShadowStep s .zero i
  else if rst_n = .one then
    let push : FourState :=
      and4 (primFifoBool4 i.inValid)
        (and4 (not4 (primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)))
          (not4 s.underRst))
    let pop : FourState :=
      and4 (primFifoBool4 i.outReady)
        (and4 (not4 (primFifoEq2Vec s.wptr s.rptr))
          (not4 s.underRst))
    { wptr := fun k => mux4 push (primFifoInc2Vec s.wptr k) (s.wptr k)
      rptr := fun k => mux4 pop (primFifoInc2Vec s.rptr k) (s.rptr k)
      underRst := .zero
      mem := fun lane bit =>
        mux4 push
          (mux4 (primFifoEq4 (s.wptr 1) (primFifoFin2Bit4 lane))
            (primFifoBool4 (i.inData.getLsbD bit.val))
            (s.mem lane bit))
          (s.mem lane bit) }
  else
    { wptr := fun _ => .x
      rptr := fun _ => .x
      underRst := .x
      mem := fun _ _ => .x }

/-- The kill: a non-full push with low pointer bit `.zero` must overwrite lane
0 with the encoded input word bits; matching on pointer bit 1 does not. -/
theorem indep_prim_fifo_deasserted_wrong_write_lane_bit
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .zero) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) (bit : Fin 8) :
    (primFifoXShadowStepMut s .one i).mem 0 bit =
      primFifoBool4 (i.inData.getLsbD bit.val) := by
  simp [primFifoXShadowStepMut, primFifoBool4, primFifoFin2Bit4, primFifoEq4,
    primFifoXor4, hunder, hin, hnotfull, hw0, and4, or4, not4, mux4]

end SilicaMine.Spec.IndependentReviewMutants
