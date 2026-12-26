/-
MUTANT (must be rejected): the read-lane mux selects the storage lane using
the write pointer low bit (`s.wptr 0`) instead of the read pointer low bit
(`s.rptr 0`). Authored at Stage 4 from `contract.json` semantics only
(independent of the implementer's mutants).

Contract: `primFifoXBridgeReadBit` reads via `mux4`/`primFifoEq4` with the low
bit of the read pointer (`rptr 0`) selecting the lane, matching
`mem (rptr.toNat % 2)` (the lane holding the oldest entry / next output word).
With `wptr = 1`, `rptr = 0`, lane 0 known `.one`, lane 1 known `.zero`, the
contract output data bit must be `.one`; the wptr-selected mutant reads lane 1
and returns `.zero`, breaking data-value recovery.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.IndependentReviewMutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant read lane: uses `wptr 0` instead of `rptr 0` for lane selection. -/
def primFifoXBridgeReadBitMutWptr (s : PrimFifoXShadowState)
    (bit : Fin 8) : FourState :=
  mux4 (primFifoEq4 (s.wptr 0) (primFifoFin2Bit4 0)) (s.mem 0 bit)
    (mux4 (primFifoEq4 (s.wptr 0) (primFifoFin2Bit4 1)) (s.mem 1 bit) .x)

/-- Mutant output using the `wptr`-selected read lane. -/
def primFifoXBridgeOutputMutWptr (s : PrimFifoXShadowState) :
    PrimFifoXBridgeOut :=
  let empty := primFifoEq2Vec s.wptr s.rptr
  let full := primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)
  let outValid := and4 (not4 empty) (not4 s.underRst)
  let inReady := and4 (not4 full) (not4 s.underRst)
  { outValid := outValid
    outData := fun bit =>
      mux4 outValid (primFifoXBridgeReadBitMutWptr s bit) .zero
    inReady := inReady }

/-- The kill: on a one-entry state with `rptr = 0` and lane 0 `.one`, the
output data bit must select `rptr` lane 0 (`.one`), not `wptr` lane 1
(`.zero`). -/
theorem indep_read_lane_select_uses_rptr
    (s : PrimFifoXShadowState)
    (hw0 : s.wptr 0 = .one) (hw1 : s.wptr 1 = .zero)
    (hr0 : s.rptr 0 = .zero) (hr1 : s.rptr 1 = .zero)
    (hunder : s.underRst = .zero)
    (hmem1 : s.mem 1 0 = .zero) :
    (primFifoXBridgeOutputMutWptr s).outData 0 = .one := by
  simp [primFifoXBridgeOutputMutWptr, primFifoXBridgeReadBitMutWptr,
    primFifoEq2Vec, primFifoEq4, primFifoXor4, primFifoFin2Bit4,
    and4, or4, not4, mux4, hw0, hw1, hr0, hr1, hunder, hmem1]

end SilicaMine.Spec.IndependentReviewMutants
