/-
MUTANT (must be rejected): the deasserted push/pop conditions replace the
four-state `not4 s.underRst` control path with a two-state test
`primFifoBool4 (decide (s.underRst != .one))`, so `underRst = .x` is treated
as known `.one` and no longer taints known pointer bits via frozen `mux4`.
Killed by `primFifoXShadow_deasserted_underRstX_taints_wptr` (and the
known-state compatibility theorem stays valid for `.zero`/`.one`).

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: two-state test of `underRst` suppresses `.x` taint. -/
def primFifoXShadowStepMut (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := primFifoD2WptrArst
      rptr := primFifoD2RptrArst
      underRst := primFifoD2UnderRstArst
      mem := s.mem }
  else if rst_n = .one then
    let underNot : FourState := primFifoBool4 (decide (s.underRst != .one))
    let push : FourState :=
      and4 (primFifoBool4 i.inValid)
        (and4 (not4 (primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)))
          underNot)
    let pop : FourState :=
      and4 (primFifoBool4 i.outReady)
        (and4 (not4 (primFifoEq2Vec s.wptr s.rptr)) underNot)
    { wptr := fun k => mux4 push (primFifoInc2Vec s.wptr k) (s.wptr k)
      rptr := fun k => mux4 pop (primFifoInc2Vec s.rptr k) (s.rptr k)
      underRst := .zero
      mem := fun lane bit =>
        mux4 push
          (mux4 (primFifoEq4 (s.wptr 0) (primFifoFin2Bit4 lane))
            (primFifoBool4 (i.inData.getLsbD bit.val))
            (s.mem lane bit))
          (s.mem lane bit) }
  else
    { wptr := fun _ => .x
      rptr := fun _ => .x
      underRst := .x
      mem := fun _ _ => .x }

/-- The kill: an unknown `underRst` control must taint `.zero` to `.x`. -/
theorem mutant_prim_fifo_underRstX_no_taint
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .x) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) :
    (primFifoXShadowStepMut s .one i).wptr 0 = .x := by
  simp [primFifoXShadowStepMut, primFifoInc2Vec, primFifoBool4, hunder, hin,
    hnotfull, hw0, and4, not4, mux4]

end SilicaMine.Spec.Mutants
