/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: the fair-slave predicate is mutated to look backwards in time
(`∃ u, u < t` / strictly earlier `slaveResp`) instead of requiring a future
response (`∃ u, t ≤ u ∧ slaveResp u = true`).

Contract `nl_spec` / `xbar_fair_witness_is_fair` requires the concrete `N = 2`
witness stream (`xbarFairWitnessInput`: all requests true, `slaveResp` on odd
cycles) to satisfy fairness.  That stream is busy at cycle 1 but has
`slaveResp = false` at cycle 0, so the past-only orientation rejects the
contract witness (wrong quantification / wrong time direction).

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

/-- Does the stream assert `slaveResp` at some strictly earlier cycle? -/
private def xbarHasEarlierResp (inp : Nat → XbarInput) (t : Nat) : Bool :=
  (List.range t).any (fun u => (inp u).slaveResp)

/-- Bug: fairness requires a past response instead of a future one. -/
private def XbarFairSlaveMut (N : Nat) (inp : Nat → XbarInput) : Prop :=
  ∀ t, (xbarRun N inp t).busy = true → xbarHasEarlierResp inp t = true

/-- The kill: the contract witness is busy at cycle 1; the past-only mutant
fairness obligation demands an earlier (`u < 1`) `slaveResp`, which is absent. -/
theorem indep_xbar_fairness_past_only_wrong_orientation :
    (xbarRun 2 xbarFairWitnessInput 1).busy = true →
      xbarHasEarlierResp xbarFairWitnessInput 1 = true := by
  intro _
  decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants
