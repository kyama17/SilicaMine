import SilicaMine.Protocol.TileLinkUL

/-!
# Mutant: `Get` answered with `AccessAck`

This file models the opcode-matching bug in which every accepted request is
answered with the data-less `AccessAck`, including reads.  The accompanying
claim says a `Get` yields `AccessAckData`.  That claim is false for the buggy
update, so this file MUST FAIL `lake env lean`.
-/

open SilicaMine.Protocol

namespace MutantGetAck

/-- Buggy D-opcode update: always answers with `AccessAck`. -/
def buggyDopcodeNext {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW) : BitVec 3 :=
  if s.aAccept inp = true then tlAccessAck else s.dopcode

/-- Mutant claim: an accepted `Get` is answered with `AccessAckData`. -/
theorem buggy_get_returns_ack_data {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hacc : s.aAccept inp = true) (hget : inp.a.opcode = tlGet) :
    buggyDopcodeNext s inp = tlAccessAckData := by
  simp [buggyDopcodeNext, hacc]

end MutantGetAck
