/-
MUTANT (must be rejected): the concrete witness input is altered so cycle 1
requests master 0 instead of master 1 (master 1's request is shifted off cycle
1).  The witness assertion `(xbar_witness_input 1).req 1 = true` then fails,
and the non-preemption witness no longer exercises a competing requester.
Killed by `xbar_witness` and the vacuity non-preemption assertions.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

private def xbarWitnessInputMut (t : Nat) : XbarInput :=
  if t = 0 then { req := fun i => decide (i = 0), slaveResp := false }
  else if t = 1 then { req := fun i => decide (i = 0), slaveResp := false }
  else { req := fun _ => false, slaveResp := true }

/-- The kill: the contract witness requires master 1 to request at cycle 1;
the altered stream requests only master 0 there. -/
theorem mutant_witness_input_altered :
    (xbarWitnessInputMut 1).req 1 = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.Mutants
