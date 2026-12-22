/-
MUTANT (must be rejected): `ResetSyncCleanProtocol` omits the known-`din`
clause (becomes `arstN = .one ∧ nearEdge = false`), so the known-din-only
witness stream is admitted.  The proof attempt asks the mutated clean protocol
to reject that witness and fails because the witness satisfies the two
remaining control clauses.  Killed by `resetSyncDinOnlyStream_clauses`,
`resetSync_scoped_blocks_if_admits_din_only` and
`resetSync_drops_din_counterexample`.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant clean protocol: known-`din` clause dropped. -/
def ResetSyncCleanProtocolMut {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncNearEdgeClean inp

/-- The kill: the mutated clean protocol must still reject the din-only
witness, which is false (it satisfies `arstN = .one` and `nearEdge = false`
on every cycle). -/
theorem mutant_clean_protocol_drops_din (W S : Nat) [NeZero S] (j : Fin W) :
    ¬ ResetSyncCleanProtocolMut (W := W)
      (resetSyncDinOnlyStream (W := W) (S := S) j) := by
  intro h
  exact (resetSyncDinOnlyStream_clauses (W := W) (S := S) j).2.2.1 h

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
