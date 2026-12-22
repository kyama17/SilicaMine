/-
MUTANT (must be rejected): `ResetSyncCleanProtocol` omits the
`arstN = .one` clause (becomes `nearEdge = false ∧ known din`), so the
arstN-only witness stream is admitted.  The proof attempt asks the mutated
clean protocol to reject that witness and fails because the witness satisfies
the two remaining clauses.  Killed by `resetSyncArstOnlyStream_clauses`,
`resetSync_scoped_blocks_if_admits_arst_only` and
`resetSync_drops_arst_counterexample`.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant clean protocol: `arstN = .one` clause dropped. -/
def ResetSyncCleanProtocolMut {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncNearEdgeClean inp ∧ ResetSyncDinKnown inp

/-- The kill: the mutated clean protocol must still reject the arstN-only
witness, which is false (it satisfies `nearEdge = false` and known din). -/
theorem mutant_clean_protocol_drops_arst (W : Nat) (j : Fin W) :
    ¬ ResetSyncCleanProtocolMut (W := W)
      (resetSyncArstOnlyStream (W := W) j) := by
  intro h
  exact (resetSyncArstOnlyStream_clauses (W := W) j).2.2.1 h

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
