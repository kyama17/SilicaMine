/-
MUTANT (must be rejected): the busy `slaveResp` branch sets
`respOwner := s.ptr` instead of the locked `s.owner`.  On the concrete
`N = 2` witness, the pointer at cycle 2 is 1, so the cycle-3 response is
tagged to owner 1 instead of owner 0.  Killed by
`xbar_resp_is_completed_owner`, `xbar_nonpreempt_response_to_locked_owner`
and `xbar_witness`.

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
      { s with busy := false, resp := true, respOwner := s.ptr }
    else
      { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

private def xbarRunMut (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStepMut N (xbarRunMut N inp t) (inp t)

/-- The kill: the completed-owner response must tag the locked owner 0; the
mutant tags `s.ptr = 1` instead. -/
theorem mutant_busy_slaveResp_wrong_respOwner :
    (xbarRunMut 2 xbar_witness_input 3).respOwner = 0 := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
