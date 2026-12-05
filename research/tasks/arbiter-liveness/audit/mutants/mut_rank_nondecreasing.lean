/-
MUTANT (must FAIL typecheck): the rank certificate ignores the mask, so the
strict-decrease disjunct is false.  Contract witness: mask=0000, req=0011,
i=1, ready=true -- requester 1 is not granted, and the correct rank drops
1 -> 0, whereas the mutant rank stays at 1.
-/

import SilicaMine.Spec.YosysPrimArbiterPpc

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimArbiterPpcN4

def ppcRank4Mut (m : BitVec 4) (i : Fin 4) : Nat := i.val % 4 -- BUG: mask ignored

example : (out ({ mask := 0 } : GState) 0b0011 true).gnt.getLsbD 1 = true ∨
    ppcRank4Mut (step ({ mask := 0 } : GState) true 0b0011 true).mask ⟨1, by omega⟩ <
      ppcRank4Mut (0 : BitVec 4) ⟨1, by omega⟩ := by
  decide

end SilicaMine.Spec
