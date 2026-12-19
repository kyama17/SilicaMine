/-
MUTANT (must be rejected): the idle grant branch sets `ptr := j` instead of
`(j + 1) % N`, so the round-robin pointer does not advance past the granted
master.  On the concrete `N = 2` witness, granting master 0 at cycle 0 leaves
`ptr = 0` instead of 1.  Killed by `xbar_idle_grant_spec` and the headline.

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
          ptr := j, resp := false, respOwner := j }
    | none => { s with resp := false }

/-- The kill: the grant spec requires `ptr = (0 + 1) % 2 = 1` after granting
master 0; the no-increment mutant leaves pointer 0. -/
theorem mutant_ptr_no_increment :
    (xbarStepMut 2 xbarInit (xbar_witness_input 0)).ptr = (0 + 1) % 2 := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
