/-
MUTANT (must FAIL typecheck): `maskNext` is defined from `req` alone, skipping
the prefix-OR / `mask &&& req` merge, so the rotated mask need not be
top-closed.  Contract witness: N=4, mask=1000 (top-closed), req=0010,
ready=true -- the correct prefix-OR mask 1100 is top-closed, the mutant's
`req <<< 1` = 0100 is not (bit 2 asserted, bit 3 clear).  The example below
asserts the buggy claim, hence `decide` must reject it.
-/

import Mathlib
import SilicaMine.Spec.PpcArbiterGeneric

set_option autoImplicit false
set_option linter.unusedVariables false

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace PpcArbiterGenericMutPrefixOrDropped

open SilicaMine.Spec.PpcArbiterGeneric

def maskNextMut (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N)
    (ready : Bool) : BitVec N :=
  if req != 0 && ready then req <<< 1 else s.mask -- BUG: no prefix-OR merge

def s4 : PpcState 4 := { mask := 0b1000, idx := 0 }

example : ppcMaskTop 4 (maskNextMut 4 s4 0b0010 true) := by
  unfold ppcMaskTop maskNextMut
  decide

end PpcArbiterGenericMutPrefixOrDropped
