/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: the concrete `N = 2` witness stream parity is flipped, putting
`slaveResp` on even cycles instead of odd cycles.  The contract freezes
`xbarFairWitnessInput` as all requests true with `slaveResp` on odd cycles and
records concrete service at cycle 2 for master 0 (and cycle 4 for master 1).

With flipped parity, cycle 1 is spent busy with `slaveResp = false` and cycle 2
still has `resp = false` (master 0's response moves to cycle 3), so the
contract's concrete cycle-2 service witness fails.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

private def xbarFairWitnessInputMut (t : Nat) : XbarInput :=
  -- Bug: witness parity flipped (slaveResp on even instead of odd cycles).
  { req := fun _ => true, slaveResp := decide (t % 2 = 0) }

private def xbarOutMut (s : XbarState) : XbarOutput :=
  { mresp := fun i => s.resp && decide (i = s.respOwner) }

/-- The kill: contract witness service for master 0 at cycle 2 is lost when
the alternating parity is flipped. -/
theorem indep_xbar_fair_witness_parity_flipped :
    (xbarOutMut (xbarRun 2 xbarFairWitnessInputMut 2)).mresp 0 = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants
