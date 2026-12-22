/-
MUTANT (must be rejected): mutate `resetSyncNearEdgeOnlyStream` so cycle 1 has
`nearEdge := false`, removing the pending-resolution window event.  The proof
attempt asserts the contract's clause-isolation fact `(stream 1).nearEdge =
true` and fails because the mutant cleared the event.  Killed by
`resetSyncNearEdgeOnlyStream_clauses` and
`resetSync_scoped_blocks_if_admits_nearEdge_only`.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant nearEdge-only stream: the cycle-1 window event is cleared. -/
def resetSyncNearEdgeOnlyStreamMut {W S : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = 1 then
      { arstN := .one, nearEdge := false, din := fun _ => .zero }
    else if n = S + 1 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-- The kill: the contract requires the nearEdge-only witness to have
`nearEdge = true` at cycle 1. -/
theorem mutant_nearEdge_event_cleared (W S : Nat) [NeZero S] (j : Fin W) :
    (resetSyncNearEdgeOnlyStreamMut (W := W) (S := S) j 1).nearEdge = true := by
  simp [resetSyncNearEdgeOnlyStreamMut]

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
