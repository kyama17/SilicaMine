/-
MUTANT (must be rejected): `ResetSyncProtocolWithoutNearEdge` is mutated to
add back the `nearEdge = false` clause (becoming the full clean protocol), so
the nearEdge-only witness is no longer admitted.  The proof attempt asks the
mutated omission protocol to admit the nearEdge-only stream and fails at the
missing `nearEdge = false` clause.  Killed by
`resetSyncNearEdgeOnlyStream_clauses`,
`resetSync_scoped_blocks_if_admits_nearEdge_only` and
`resetSync_drops_nearEdge_counterexample`.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant protocol: the `nearEdge` clause is not actually omitted. -/
def ResetSyncProtocolWithoutNearEdgeMut {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncCleanProtocol inp

/-- The kill: the mutated "without nearEdge" protocol must admit the
nearEdge-only witness, which is false because that witness has
`nearEdge = true` at cycle 1. -/
theorem mutant_sharpness_weakens_to_nearEdge_clean (W S : Nat) [NeZero S]
    (j : Fin W) :
    ResetSyncProtocolWithoutNearEdgeMut (W := W)
      (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) := by
  refine ⟨(resetSyncNearEdgeOnlyStream_clauses (W := W) (S := S) j).1, ?_, ?_⟩
  · exact (resetSyncNearEdgeOnlyStream_clauses (W := W) (S := S) j).2.2.1
  · exact (resetSyncNearEdgeOnlyStream_clauses (W := W) (S := S) j).2.1

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
