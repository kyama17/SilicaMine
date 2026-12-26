/-
MUTANT (must be rejected): `outValid` and `inReady` are forced to `.zero`
instead of the pinned empty/full/underRst formula.
Killed by `primFifoXBridge_clean_out_compatible`: on the concrete non-empty
known state `Gen.PrimFifoD2.out` asserts `outValid = true`, while the mutant
forces `.zero`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant output: `outValid`/`inReady` always `.zero`. -/
def primFifoXBridgeOutputMutZero (s : PrimFifoXShadowState) :
    PrimFifoXBridgeOut :=
  { outValid := .zero
    outData := fun bit => mux4 .zero (primFifoXBridgeReadBit s bit) .zero
    inReady := .zero }

/-- Concrete known non-empty state (`wptr = 1`, `rptr = 0`, storage known). -/
private def nonemptyKnown : PrimFifoXShadowState :=
  { wptr := fun k => if k.val = 0 then .one else .zero
    rptr := fun _ => .zero
    underRst := .zero
    mem := fun _ _ => .one }

/-- The forced-zero mutant disagrees with `Gen.PrimFifoD2.out` on the concrete
non-empty state. -/
theorem mutant_prim_fifo_xbridge_output_zero_always :
    primFifoXBridgeOutToFifo
        (primFifoXBridgeOutputMutZero nonemptyKnown) =
      Gen.PrimFifoD2.out
        (primFifoXShadowToGState nonemptyKnown) := by
  simp [primFifoXBridgeOutputMutZero, primFifoXBridgeOutToFifo,
    Gen.PrimFifoD2.out, nonemptyKnown, primFifoXShadowToGState,
    primFifoXVec2ToBitVec2, primFifoXWordToBitVec8, primFifoXBitNat,
    primFifoXBridgeBitBool, mux4]

end SilicaMine.Spec.Mutants
