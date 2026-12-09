/-
MUTANT (must FAIL typecheck): `ppcMaskTop N m` checks `m[i] -> m[i+2]`
instead of `m[i] -> m[i+1]` (out-of-range bits read as false).  Contract
witness: N=3, mask=110 (bits 1/2 set) satisfies the correct invariant via
1 -> 2, but the mutant fails at i=1 because bit 3 does not exist.  The
example asserts the buggy mutant invariant at that witness, so `decide`
must reject it.
-/

import Mathlib
import SilicaMine.Spec.PpcArbiterGeneric

set_option autoImplicit false
set_option linter.unusedVariables false

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace PpcArbiterGenericMutTopClosedOffByOne

open SilicaMine.Spec.PpcArbiterGeneric

def ppcMaskTopMut (N : Nat) (m : BitVec N) : Prop :=
  ∀ i : Fin (N - 1), m.getLsbD i.val = true → m.getLsbD (i.val + 2) = true -- BUG

example : ppcMaskTopMut 3 (0b110 : BitVec 3) := by
  unfold ppcMaskTopMut
  decide

end PpcArbiterGenericMutTopClosedOffByOne
