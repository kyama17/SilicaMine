/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: in the idle-grant branch (`findGrant = some j`), the mutated
next state fails to clear the previous response pulse `resp`.

Contract `nl_spec` / `xbar_idle_grant_spec` requires an idle grant to produce
`resp = false` (and `respOwner = j`), so that a stale response is never
presented alongside a newly busy transaction.  Here, starting from a concrete
idle state whose `resp` is still true (e.g. the cycle right after a completed
transaction), the grant leaves `resp = true`, violating both the grant
specification and `XbarInv`'s `resp = true → busy = false` clause.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.IndepMutants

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
        -- Bug: keeps the previous `s.resp` instead of clearing it to false.
        { s with busy := true, owner := j, ownerReq := (inp.req j), ptr := (j + 1) % N, respOwner := j }
    | none => { s with resp := false }

/-- Concrete idle state with a stale response pulse from the prior cycle. -/
private def staleRespState : XbarState :=
  { busy := false, owner := 0, ownerReq := false, ptr := 0,
    resp := true, respOwner := 0 }

private def reqMaster0 : XbarInput :=
  { req := fun i => decide (i = 0), slaveResp := false }

/-- Contract kill: an idle grant must clear `resp` to false; the mutant keeps
the stale `resp = true`. -/
theorem indep_idle_grant_stale_resp_not_cleared :
    (xbarStepMut 2 staleRespState reqMaster0).resp = false := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.IndepMutants
