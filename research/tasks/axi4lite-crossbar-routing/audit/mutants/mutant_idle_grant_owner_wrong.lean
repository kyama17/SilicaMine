/-
MUTANT (must be rejected): the idle grant branch records
`owner := (j + 1) % N` instead of the frozen `findGrant` result `j`.  On the
concrete `N = 2` witness, master 0's cycle-0 grant would lock owner 1 instead
of 0.  Killed by `xbar_idle_grant_spec`, `xbar_witness` and the headline.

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
        { busy := true, owner := (j + 1) % N, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

private def xbarRunMut (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStepMut N (xbarRunMut N inp t) (inp t)

/-- The kill: the idle grant spec requires `owner = j = 0` at cycle 0; the
mutant records owner 1. -/
theorem mutant_idle_grant_owner_wrong :
    (xbarRunMut 2 xbar_witness_input 1).owner = 0 := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
