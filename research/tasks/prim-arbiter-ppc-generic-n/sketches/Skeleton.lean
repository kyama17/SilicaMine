/-
Frozen G2 skeleton for `prim-arbiter-ppc-generic-n` (issue #66).

This file lives outside `SilicaMine/`, is NOT part of the production build,
and records the exact Stage-1 signature of the first lemma from `contract.json`
(`formal.statement`).  The `sorry` below only elaborates the frozen type; the
production module `SilicaMine.Spec.PpcArbiterGeneric` has no `sorry`, no
`admit`, no `native_decide` and no custom axiom.  Definitions are imported
from the completed module rather than re-declared, so this sketch cannot
drift from the production signatures.
-/

import Mathlib
import SilicaMine.Spec.PpcArbiterGeneric

set_option autoImplicit false
set_option linter.unusedVariables false

namespace PpcArbiterGenericFrozenSketch

/-! Exact frozen first lemma (verbatim apart from the enclosing sketch
namespace).  The generic proof uses Fin N prefix-OR induction, not an
instantiation of the N=4 / N=8 generated-model mask-top theorems. -/
theorem ppcMaskTop_step (N : Nat) [NeZero N]
    (s : SilicaMine.Spec.PpcArbiterGeneric.PpcState N)
    (req : BitVec N) (ready : Bool)
    (hM : SilicaMine.Spec.PpcArbiterGeneric.ppcMaskTop N s.mask) :
    SilicaMine.Spec.PpcArbiterGeneric.ppcMaskTop N
      (SilicaMine.Spec.PpcArbiterGeneric.ppcStep N s true req ready).mask := by
  sorry

end PpcArbiterGenericFrozenSketch
