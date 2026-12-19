/-
MUTANT (must be rejected): `xbarOutMut` broadcasts the response to every
master (`mresp i := s.resp`) instead of decoding only `respOwner`.  On the
concrete `N = 2` witness response at cycle 3, `mresp 1` would be true instead
of false.  Killed by `xbar_response_exactly_one`,
`xbar_nonpreempt_response_to_locked_owner` and `xbar_witness`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

private def xbarOutMut (s : XbarState) : XbarOutput :=
  { mresp := fun _ => s.resp }

/-- The kill: at the witness response cycle 3, non-owner `mresp 1` must be
false; the broadcast mutant asserts it true. -/
theorem mutant_mresp_broadcast :
    (xbarOutMut (xbarRun 2 xbar_witness_input 3)).mresp 1 = false := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
