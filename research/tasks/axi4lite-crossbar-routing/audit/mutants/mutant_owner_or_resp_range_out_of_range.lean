/-
MUTANT (must be rejected): the idle grant branch records `owner := N` and the
busy `slaveResp` branch records `respOwner := N`, so the in-range owner and
response-owner invariants fail.  With `N = 2`, the granted/response owner is 2
(out of range).  Killed by `xbar_idle_grant_spec`, `xbar_step_inv`,
`xbar_resp_is_completed_owner` and the headline.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

private def xbarStepMut (N : Nat) (s : XbarState) (inp : XbarInput) : XbarState :=
  if s.busy = true then
    if inp.slaveResp = true then
      { s with busy := false, resp := true, respOwner := N }
    else
      { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := N, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

/-- The kill: both the granted owner and the completed response owner must be
strictly below `N = 2`; the out-of-range mutant sets them to 2. -/
theorem mutant_owner_or_resp_range_out_of_range :
    (xbarStepMut 2 xbarInit (xbar_witness_input 0)).owner < 2 ∧
      (xbarStepMut 2 (xbarRun 2 xbar_witness_input 2) (xbar_witness_input 2)).respOwner < 2 := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
