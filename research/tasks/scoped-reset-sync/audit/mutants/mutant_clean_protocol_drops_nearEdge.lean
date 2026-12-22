/-
MUTANT (must be rejected): `ResetSyncCleanProtocol` omits the
`nearEdge = false` clause (becomes `arstN = .one ∧ known din`), so the frozen
nearEdge-only witness stream is admitted.  The proof attempt asks the mutated
clean protocol to reject that witness and fails because the witness satisfies
both remaining clauses.  Killed by `resetSyncNearEdgeOnlyStream_clauses`,
`resetSync_scoped_blocks_if_admits_nearEdge_only` and
`resetSync_drops_nearEdge_counterexample`.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant clean protocol: `nearEdge = false` clause dropped. -/
def ResetSyncCleanProtocolMut {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncDinKnown inp

/-- The kill: the mutated clean protocol must still reject the nearEdge-only
witness, which is false (it satisfies `arstN = .one` and known din). -/
theorem mutant_clean_protocol_drops_nearEdge (W S : Nat) [NeZero S] (j : Fin W) :
    ¬ ResetSyncCleanProtocolMut (W := W)
      (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) := by
  intro h
  exact (resetSyncNearEdgeOnlyStream_clauses (W := W) (S := S) j).2.2.1 h

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
