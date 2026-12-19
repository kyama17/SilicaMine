/-
MUTANT (must be rejected): the idle grant branch latches `ownerReq := false`
instead of `inp.req j`, leaving `ownerReq` unused and breaking `XbarInv` and
the idle-grant specification.  At cycle 0 of the concrete `N = 2` witness,
`ownerReq` is false instead of true.  Killed by `xbar_idle_grant_spec`,
`xbar_step_inv` and the headline.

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
        { busy := true, owner := j, ownerReq := false,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

/-- The kill: the idle-grant specification requires `ownerReq = true` after
granting master 0 at cycle 0; the mutant sets it false. -/
theorem mutant_idle_grant_ownerReq_false :
    (xbarStepMut 2 xbarInit (xbar_witness_input 0)).ownerReq = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
