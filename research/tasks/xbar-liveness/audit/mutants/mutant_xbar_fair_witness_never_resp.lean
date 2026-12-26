/-
MUTANT (must be rejected): the `N = 2` witness stream is mutated so that
`slaveResp` is always false instead of alternating on odd cycles.  Then the
mutated stream does not satisfy `XbarFairSlave 2`, contradicting
`xbar_fair_witness_is_fair`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

private def xbarFairWitnessInputMut (_t : Nat) : XbarInput :=
  -- Bug: witness slave never responds.
  { req := fun _ => true, slaveResp := false }

/-- The kill: the frozen contract witness stream asserts `slaveResp` on odd
cycles (`t = 1`) and persistently requests master 0 from every `t0` including
`t0 = 1`; the always-false mutant fails that concrete witness fact and hence
cannot satisfy `XbarFairSlave 2` (busy at cycle 1 has no future `slaveResp`). -/
theorem mutant_xbar_fair_witness_never_resp :
    XbarPersistentReq xbarFairWitnessInputMut 0 1 ∧
      (xbarFairWitnessInputMut 1).slaveResp = true := by
  constructor
  · intro t _ht
    rfl
  · decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants
