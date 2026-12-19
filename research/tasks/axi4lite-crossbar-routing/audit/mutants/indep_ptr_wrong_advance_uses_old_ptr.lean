/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: in the idle-grant branch (`findGrant = some j`), the mutated
next state advances the round-robin pointer from the old pointer `s.ptr`
(`(s.ptr + 1) % N`) instead of from the granted owner `j` (`(j + 1) % N`).

Contract `nl_spec` / `xbar_idle_grant_spec` requires `ptr = (j + 1) % N`.
With `N = 3`, an idle state at `ptr = 2`, and only master 0 requesting,
`findGrant 3 2 req` scans `2, 0, 1` and returns `j = 0`; the contract
requires the next pointer `(0 + 1) % 3 = 1`, whereas the mutant yields
`(2 + 1) % 3 = 0`.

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
        -- Bug: advances from old pointer instead of the granted owner j.
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (s.ptr + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

/-- Idle state at `ptr = 2` for `N = 3`; only master 0 requests. -/
private def statePtr2 : XbarState :=
  { busy := false, owner := 0, ownerReq := false, ptr := 2,
    resp := false, respOwner := 0 }

private def reqMaster0 : XbarInput :=
  { req := fun i => decide (i = 0), slaveResp := false }

/-- Contract kill: granting `j = 0` from `ptr = 2` with `N = 3` must set
`ptr = (0 + 1) % 3 = 1`; the mutant sets `(2 + 1) % 3 = 0`. -/
theorem indep_ptr_wrong_advance_uses_old_ptr :
    (xbarStepMut 3 statePtr2 reqMaster0).ptr = (0 + 1) % 3 := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.IndepMutants
