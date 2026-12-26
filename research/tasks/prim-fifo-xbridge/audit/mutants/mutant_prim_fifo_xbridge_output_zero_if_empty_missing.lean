/-
MUTANT (must be rejected): `primFifoXBridgeOutput` leaves `outData` as the
raw `primFifoXBridgeReadBit` word without the pinned `OutputZeroIfEmpty=1`
mask `mux4 outValid readBit .zero`.  On a reset/empty state with all-`.x`
storage and `underRst = 1`, `outValid = .zero` yet the raw read path exposes
`.x` on `outData`.
Killed by `primFifoXBridge_clean_reset_output_known` /
`primFifoXBridge_clean_out_compatible`: on the initial all-`.x` storage empty
state every output component must be known.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant output without the `OutputZeroIfEmpty=1` mask on `outData`. -/
def primFifoXBridgeOutputMutRawRead (s : PrimFifoXShadowState) :
    PrimFifoXBridgeOut :=
  let empty := primFifoEq2Vec s.wptr s.rptr
  let full := primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)
  let outValid := and4 (not4 empty) (not4 s.underRst)
  let inReady := and4 (not4 full) (not4 s.underRst)
  { outValid := outValid
    outData := fun bit => primFifoXBridgeReadBit s bit
    inReady := inReady }

/-- Concrete post-reset empty all-`.x` storage state (`$adff` ARST
`wptr=00, rptr=00, underRst=1`, reset-less `$dff` storage held `.x`). -/
private def resetAllX : PrimFifoXShadowState :=
  { wptr := fun _ => .zero
    rptr := fun _ => .zero
    underRst := .one
    mem := fun _ _ => .x }

/-- Without the OutputZeroIfEmpty mask, even bit 0 of `outData` is `.x`
rather than the required known `.zero`, so the output-known requirement fails. -/
theorem mutant_prim_fifo_xbridge_output_zero_if_empty_missing :
    primFifoXBridgeFourKnown
      ((primFifoXBridgeOutputMutRawRead resetAllX).outData 0) := by
  simp [primFifoXBridgeOutputMutRawRead, primFifoXBridgeFourKnown,
    resetAllX, primFifoXBridgeReadBit, primFifoEq4, primFifoXor4,
    primFifoFin2Bit4, and4, or4, not4, mux4]

end SilicaMine.Spec.Mutants
