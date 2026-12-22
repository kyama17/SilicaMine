/-
Independent Stage 4 mutant (must be rejected): `ResetSyncProtocolWithoutNearEdge`
drops only the `nearEdge = false` clause but still requires `arstN = .one` and
known `din`.  Frozen `resetSyncWindowStream` violates the `arstN = .one`
clause at cycle 0 (`arstN = .zero`) as well as the omitted `nearEdge` clause at
cycle 2, so it must NOT be admitted by the nearEdge-omitted protocol.  This
mutant encodes the old confound (assuming omitting `nearEdge` admits the
frozen window stream).
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.ReviewMutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant claim: the nearEdge-omitted protocol admits the frozen window
stream (false because of its cycle-0 `arstN = .zero` violation). -/
theorem indep_without_nearEdge_admits_frozen_window
    (W : Nat) (j : Fin W) :
    ResetSyncProtocolWithoutNearEdge (W := W)
      (resetSyncWindowStream (W := W) (S := 2) j) := by
  refine ⟨?_, ?_⟩
  · intro t
    unfold resetSyncWindowStream
    split_ifs <;> rfl
  · intro t k
    unfold resetSyncWindowStream
    split_ifs <;> simp

end SilicaMine.Spec.ScopedLatencyRefines.ReviewMutants
