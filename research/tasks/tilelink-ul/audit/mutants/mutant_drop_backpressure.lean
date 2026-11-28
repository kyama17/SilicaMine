import SilicaMine.Protocol.TileLinkUL

/-!
# Mutant: dropped Channel D backpressure

This file models the classic TL-UL bug in which the D-valid register is
recomputed from the request handshake alone, forgetting that an unaccepted
response must be held.  The accompanying claim says a stalled D response stays
valid.  That claim is false for the buggy update, so this file MUST FAIL
`lake env lean`.
-/

open SilicaMine.Protocol

namespace MutantDropBackpressure

/-- Buggy D-valid update: ignores `dvalid` and `dready`. -/
def buggyDValidNext {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW) : Bool :=
  s.aAccept inp

/-- Mutant claim: a stalled D response remains valid. -/
theorem buggy_d_stable {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hv : s.dvalid = true) (hr : inp.dready = false) :
    buggyDValidNext s inp = true := by
  simp [buggyDValidNext, TLSlaveState.aAccept, TLSlaveState.aready, hv]

end MutantDropBackpressure
