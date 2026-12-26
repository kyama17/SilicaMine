/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: a cycle-0-only persistence checker ignores the arbitrary start
time `t0` in `XbarPersistentReq inp i t0 := ∀ t, t0 ≤ t → (inp t).req i = true`
and demands the request be held from cycle 0 onward.

Contract semantics allow a delayed stream that asserts master 0's request only
from `t0 = 5` onward to satisfy `XbarPersistentReq inp 0 5` (nothing is
required at cycles `t < 5`).  The cycle-0-only mutant also inspects cycle 0 and
rejects that contract-valid stream, so the arbitrary-t0 strengthening is not
captured.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

private def xbarDelayedInput (t : Nat) : XbarInput :=
  { req := fun i => decide (i = 0 ∧ 5 ≤ t), slaveResp := false }

/-- Contract fact: requests only from `t0 = 5` onward are persistent from 5. -/
private theorem contract_xbar_persistent_from_5 :
    XbarPersistentReq xbarDelayedInput 0 5 := by
  intro t ht
  simp [xbarDelayedInput, ht]

/-- Bug: ignores the `t0` start bound and requires the request from cycle 0. -/
private def xbarPersistentReqMut (inp : Nat → XbarInput) (i : Nat) (t0 : Nat) :
    Bool :=
  (List.range (t0 + 1)).all (fun t => (inp t).req i)

/-- The kill: the delayed stream is contract-persistent from `t0 = 5`, but the
`t0`-ignoring predicate inspects cycles below `t0` (including cycle 0) and
returns false, so the mutant fails to accept a contract-valid persistent
stream. -/
theorem indep_xbar_t0_persistence_ignored :
    xbarPersistentReqMut xbarDelayedInput 0 5 = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants
