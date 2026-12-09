/-
MUTANT (must FAIL typecheck): drop the `gnt_i` disjunct from `ppcRank_step`,
asserting only `rank(mask') < rank(mask)`.  Contract witness: N=8,
mask=10000000, req=00000011, i=0, ready=true -- requester 0 IS granted, but
the rank goes 1 -> 7 (the rotated mask has popcount 7), so the bare strict
inequality is false.  The example asserts the buggy claim, hence `decide`
must reject it.
-/

import Mathlib
import SilicaMine.Spec.PpcArbiterGeneric

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PpcArbiterGenericMutRankBareLt

open SilicaMine.Spec.PpcArbiterGeneric

def s8 : PpcState 8 := { mask := 0b10000000, idx := 0 }

example : ppcRank 8 (ppcStep 8 s8 true 0b00000011 true).mask ⟨0, by decide⟩ <
    ppcRank 8 s8.mask ⟨0, by decide⟩ := by
  decide

end PpcArbiterGenericMutRankBareLt
