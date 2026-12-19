/-
MUTANT (must be rejected): `xbarOutMut` returns `mresp i := false` for every
master.  Even when `resp = true` at the concrete `N = 2` witness cycle 3, no
master receives the response.  Killed by `xbar_response_exactly_one`,
`xbar_nonpreempt_response_to_locked_owner` and `xbar_witness`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

private def xbarOutMut (_s : XbarState) : XbarOutput :=
  { mresp := fun _ => false }

/-- The kill: the witness requires `mresp 0 = true` at cycle 3; the
always-false mutant cannot provide it. -/
theorem mutant_mresp_always_false :
    (xbarOutMut (xbarRun 2 xbar_witness_input 3)).mresp 0 = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
