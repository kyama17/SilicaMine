/-
Independent Stage 4 mutant (must be rejected): the known-din-only witness
stream has `din j = .x` at input cycle `S + 1`, and the clean-release live
register samples it at run `S + 2`, not run `S + 1`.  At run `S + 1` all prior
inputs have known `.zero` data and the lane is still known.  This mutant makes
the off-by-one sampling-cycle mistake.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.ReviewMutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant claim: the din-only witness already taints lane `j` at run `S + 1`
(false; taint first appears at run `S + 2`). -/
theorem indep_din_only_taints_one_cycle_early
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) :
    (((resetSyncCircuit W S).run
      (resetSyncDinOnlyStream (W := W) (S := S) j) (S + 1)).live j).reg =
        .x := by
  have hdin := (resetSyncDinOnlyStream_clauses (W := W) (S := S) j).2.2.2
  simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, hdin]

end SilicaMine.Spec.ScopedLatencyRefines.ReviewMutants
