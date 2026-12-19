/-
MUTANT (must be rejected): the idle grant branch sets `ptr := j + 1` without
the `% N` modulo.  For `N = 1` granting master `j = 0`, the pointer becomes 1
instead of `(0 + 1) % 1 = 0`, violating `xbar_idle_grant_spec` and the
`XbarInv` pointer bound.  Killed by `xbar_idle_grant_spec`, `xbar_step_inv`
and the headline.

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
          ptr := j + 1, resp := false, respOwner := j }
    | none => { s with resp := false }

private def inpOne : XbarInput :=
  { req := fun i => decide (i = 0), slaveResp := false }

/-- The kill: with `N = 1`, the grant spec requires `ptr = (0 + 1) % 1 = 0`;
the no-modulo mutant sets pointer 1. -/
theorem mutant_ptr_no_modulo :
    (xbarStepMut 1 xbarInit inpOne).ptr = (0 + 1) % 1 := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
