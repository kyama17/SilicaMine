import SilicaMine.Protocol.TileLinkUL

/-!
# Mutant: `PutPartialData` ignores the byte mask

This file models the mask-dropping bug in which every write stores the full
data word.  The accompanying claim says a masked partial write preserves the
masked-off bits, which the real (masked) register-file write guarantees but the
buggy full write violates.  This file MUST FAIL `lake env lean`.
-/

open SilicaMine.Protocol

namespace MutantPartialWriteMask

/-- Buggy register-file update: writes all ones-masked data on every put. -/
def buggyMemNext {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW) :
    BitVec AddrW → BitVec DataW :=
  if s.aAccept inp = true then
    (if inp.a.opcode = tlGet then s.mem
     else writeMemMasked s.mem inp.a.address inp.a.data (BitVec.allOnes DataW))
  else s.mem

/-- A concrete `PutPartialData` of `0xAB` with mask `0x0F` into a zeroed word. -/
def partialWriteInput : TLSlaveInput 8 8 4 :=
  { a := { opcode := tlPutPartialData, size := 0, source := 0, address := 0,
           mask := 0x0F#8, data := 0xAB#8, valid := true }
    dready := true }

/-- Mutant claim: the masked-off high nibble survives the partial write. -/
theorem buggy_partial_write_preserves_high_nibble :
    buggyMemNext (TLSlaveState.init : TLSlaveState 8 8 4) partialWriteInput (0x00#8) =
      0x0B#8 := by
  decide

end MutantPartialWriteMask
