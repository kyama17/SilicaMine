/-
Independent Stage 4 mutant (must be rejected): the positive recovery theorem
is scoped to `ResetSyncCleanProtocol`; it must not upgrade to the frozen
unrestricted `LatencyRefines` relation, because the frozen window stream is a
counterexample for every `ε < 1`.  This mutant conflates the concrete clean
witness with an arbitrary input stream and tries to derive the unscoped claim.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.ReviewMutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant claim: the clean-release positive theorem can be promoted to
unrestricted frozen `LatencyRefines` at zero error (false; window stream
blocks all `ε < 1`). -/
theorem indep_clean_protocol_upgrades_to_unscoped
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    LatencyRefines (xTopObs j) 0 l (resetSyncCircuit W S)
      (resetSyncFreeStreamSpec j false) := by
  intro inp t
  have hclean : ResetSyncCleanProtocol (W := W) inp :=
    resetSyncCleanProtocol_witness (W := W)
  exact resetSync_scoped_clean_release_latencyRefines W S j l inp hclean t

end SilicaMine.Spec.ScopedLatencyRefines.ReviewMutants
