/-
MUTANT (must be rejected): attempt positive zero-error scoped recovery under
only `ResetSyncArstClean` (dropping the `nearEdge = false` and known-din
clauses).  The proof attempt needs the dropped clauses to obtain the
clean-release knownness invariant and cannot close; the contract refuses the
same weakened protocol for every `ε < 1` because it admits the nearEdge-only
and arst-only witnesses.  Killed by
`resetSync_scoped_clean_release_latencyRefines` vs
`resetSync_scoped_blocks_if_admits_nearEdge_only`.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant protocol: only the `arstN = .one` clause is kept. -/
def ResetSyncArstOnlyProtocolMut {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp

/-- The kill: zero-error positive recovery cannot hold under the weakened
protocol; the attempt is missing the dropped `nearEdge` and known-din
hypotheses. -/
theorem mutant_positive_drops_protocol_clauses
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    ScopedLatencyRefines (ResetSyncArstOnlyProtocolMut (W := W)) (xTopObs j) 0 l
      (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro inp hP t
  refine resetSync_scoped_clean_release_latencyRefines W S j l inp
    ⟨hP, ?_, ?_⟩ t

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
