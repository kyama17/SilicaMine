/-
MUTANT (must FAIL typecheck): shorten `prim_flop_2sync` to one stage, so the
stale bound becomes k <= 1.  The contract's trace 2 has a resolved first
stage that is still old; the two-stage snapshot is exactly k = 2 stale.  The
killer is `primFifoAsync_stale_invariant`.
-/

import SilicaMine.Spec.CdcFifoAsync

set_option autoImplicit false

namespace SilicaMine.Spec

def staleOneStage (p sync : Fin 8) : Prop :=
  ∃ k : Nat, k ≤ 1 ∧ sync.val = (p.val + 8 - k) % 8

-- BUG: one-stage bound on the concrete two-stage stale witness (p = 2,
-- decoded sync = 0, i.e. k = 2).
example : staleOneStage (2 : Fin 8) (0 : Fin 8) := by
  decide

-- BUG: the two-stage trace of the pinned model violates the one-stage bound.
example : staleOneStage
    (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 8).wptr
    (primFifoAsync_gray2bin
      (asyncRun (fun _ => Clock.writer) (fun t => BitVec.ofNat 8 (t + 7)) 8).rsync) := by
  decide

end SilicaMine.Spec
