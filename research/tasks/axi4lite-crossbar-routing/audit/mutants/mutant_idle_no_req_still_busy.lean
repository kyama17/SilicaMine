/-
MUTANT (must be rejected): when `findGrant` returns `none`, the idle branch
still enters a fixed grant (`busy := true`, `owner := s.ptr`) instead of
staying idle with no response.  Killed by `xbar_idle_no_req_stays_idle` and the
headline.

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
      { s with busy := false, resp := true, respOwner := s.owner }
    else
      { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with busy := true, owner := s.ptr, resp := false }

private def xbarNoReqInput : XbarInput :=
  { req := fun _ => false, slaveResp := false }

/-- The kill: with all requests false on an idle state, the no-request
contract requires `busy = false`; the mutant asserts busy. -/
theorem mutant_idle_no_req_still_busy :
    (xbarStepMut 2 xbarInit xbarNoReqInput).busy = false := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
