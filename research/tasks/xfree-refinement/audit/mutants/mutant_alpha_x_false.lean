/-
MUTANT (must be rejected): `alpha` collapses `X` to `some false`.

Refuting value: `X`.  Under the mutant `badAlpha .x = some false`, but the
X-optimism witness requires the four-state observation at `t = 1` to be
unknown, i.e. `alpha .x = none`.  A total collapse to `false` is exactly the
kind of X-optimism the necessity theorem rules out, and it also breaks
`alpha_eval4` on `!X`.
-/
import SilicaMine.Spec.XFreeRefinement

namespace SilicaMine.Spec

def badAlpha : FourState → Option Bool
  | .zero => some false
  | .one => some true
  | .x => some false
  | .z => some false

theorem mutant_alpha_x_false : badAlpha .x = none := by
  decide

end SilicaMine.Spec
