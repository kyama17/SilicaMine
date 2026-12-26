/-
MUTANT (must be rejected): the read-lane mux returns `.x` for every bit and
state, ignoring the pinned `rptr`-selected known storage lane.
Killed by `primFifoXBridge_clean_reset_output_known` /
`primFifoXBridge_clean_out_compatible`: on a known non-empty state the output
data must be known, not `.x`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant read lane: always `.x`. -/
def primFifoXBridgeReadBitMutAlwaysX (_s : PrimFifoXShadowState)
    (_bit : Fin 8) : FourState :=
  .x

/-- Mutant output using the always-`.x` read lane. -/
def primFifoXBridgeOutputMutReadX (s : PrimFifoXShadowState) :
    PrimFifoXBridgeOut :=
  let empty := primFifoEq2Vec s.wptr s.rptr
  let full := primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)
  let outValid := and4 (not4 empty) (not4 s.underRst)
  let inReady := and4 (not4 full) (not4 s.underRst)
  { outValid := outValid
    outData := fun bit =>
      mux4 outValid (primFifoXBridgeReadBitMutAlwaysX s bit) .zero
    inReady := inReady }

/-- On any non-empty valid output (`outValid = .one`), the always-`.x` read
mutant makes output data unknown, so it cannot satisfy output-known. -/
theorem mutant_prim_fifo_xbridge_read_always_x
    (s : PrimFifoXShadowState) (bit : Fin 8)
    (hout : (primFifoXBridgeOutputMutReadX s).outValid = .one) :
    primFifoXBridgeFourKnown
      ((primFifoXBridgeOutputMutReadX s).outData bit) := by
  simp [primFifoXBridgeOutputMutReadX, primFifoXBridgeReadBitMutAlwaysX,
    primFifoXBridgeFourKnown, hout, mux4]

end SilicaMine.Spec.Mutants
