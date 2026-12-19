/-
MUTANT (must be rejected): the busy branch overwrites the locked owner with a
requesting master on busy cycles (here master 1 when it requests), instead of
holding `s.owner` until `slaveResp`.  On the concrete `N = 2` witness, master
1's cycle-1 request preempts master 0, so cycle 2 has owner 1 instead of the
locked owner 0.  Killed by `xbar_busy_lock_until_resp`,
`xbar_nonpreempt_response_to_locked_owner` and `xbar_witness`.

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
      { s with owner := (if inp.req 1 = true then 1 else s.owner), resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

private def xbarRunMut (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStepMut N (xbarRunMut N inp t) (inp t)

/-- The kill: non-preemption requires the cycle-2 owner to equal the cycle-1
locked owner; the preempting mutant changes it to 1. -/
theorem mutant_busy_preempts_owner_overwrite :
    (xbarRunMut 2 xbar_witness_input 2).owner =
      (xbarRunMut 2 xbar_witness_input 1).owner := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
