/-
MUTANT (must be rejected): `XbarFairSlave` drops the busy/`slaveResp`
obligation and becomes trivially true for every stream.  Then the constant
false `slaveResp` unfair stream would count as fair, contradicting
`xbar_unfair_not_fair` and making the persistence liveness claim false over
the unfair stream.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

private def XbarFairSlaveMut (_N : Nat) (_inp : Nat → XbarInput) : Prop :=
  -- Bug: drops the fair-slave busy/slaveResp obligation.
  True

/-- The kill: master 0 persistently requests under `xbarUnfairInput` from
`t0 = 0` (and every `t0`), yet the contract requires the unfair constant-false
stream not to be fair; the mutant accepts every stream. -/
theorem mutant_xbar_unfair_counts_as_fair :
    XbarPersistentReq xbarUnfairInput 0 0 ∧
      ¬ XbarFairSlaveMut 2 xbarUnfairInput := by
  constructor
  · intro t _ht
    rfl
  · intro h
    unfold XbarFairSlaveMut at h
    exact h

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants
