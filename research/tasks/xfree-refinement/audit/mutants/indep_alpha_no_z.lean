/-
INDEPENDENT MUTANT (Stage-4 reviewer, must be rejected).

Misreading, from the contract only: the contract says "`Z` is treated as
undriven and is out of scope beyond `alpha`".  A plausible reading is that
"undriven" means the bit reads as `0` in the two-state world, so `alpha .z =
some false`, while only `X` stays unknown.

Refuting value: `Z` under `!`.  The mutated value map gives
`zZeroAlpha (not4 .z) = zZeroAlpha .x = none`, while the two-state negation of
`zZeroAlpha .z = some false` is `some true`.  So the expression homomorphism
`alpha_eval4` fails on `!Z`: `Z` must abstract to `none`, exactly like `X`
(the frozen `alpha` sends both to `none`).
-/
import SilicaMine.Spec.XFreeRefinement

namespace SilicaMine.Spec

/-- Mutated value map: `Z` counted as a defined zero. -/
def zZeroAlpha : FourState → Option Bool
  | .zero => some false
  | .one => some true
  | .x => none
  | .z => some false

/-- The claimed (false) homomorphism instance `alpha (!Z) = !(alpha Z)` under
the misreading.  Left side is `none`, right side is `some true`. -/
theorem indep_alpha_no_z : zZeroAlpha (not4 .z) = not2 (zZeroAlpha .z) := by
  decide

end SilicaMine.Spec
