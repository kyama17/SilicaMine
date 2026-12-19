/-
MUTANT (must be rejected): the busy `slaveResp` branch sets `resp := true` and
`respOwner := s.owner` but leaves `busy := true`, so a response is asserted
while the slave is still busy and `XbarInv` fails.  On the concrete `N = 2`
witness, cycle 3 remains busy.  Killed by `xbar_resp_is_completed_owner`,
`xbar_nonpreempt_response_to_locked_owner`, `xbar_step_inv` and
`xbar_witness`.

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
      { s with busy := true, resp := true, respOwner := s.owner }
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

/-- The kill: the witness requires `busy = false` at cycle 3; the mutant
leaves it true. -/
theorem mutant_busy_slaveResp_leaves_busy :
    (xbarRunMut 2 xbar_witness_input 3).busy = false := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
