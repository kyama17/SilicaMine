/-
MUTANT (must be rejected): `taint` returns `top` for every expression.

This is the degenerate checker: it is sound (it accepts nothing) but useless.
It is killed by the precision specification `taint (.lit .zero) = .cst false`
and by the classification table, whose accepted count must be 1,716 rather
than 0.  This is a *precision* mutant, not a soundness mutant.
-/
import SilicaMine.Spec.XOptimismCheck

set_option autoImplicit false
set_option maxRecDepth 1000000

namespace SilicaMine.Spec

/-- Mutant checker: always `top`. -/
def taint_mut (_ : Expr) : Dom := .top

/-- The kill: the constant `0` is not accepted by the mutant. -/
theorem mutant_taint_top : taint_mut (.lit .zero) = .cst false := by decide

/-- The classification kill: the accepted count would be zero. -/
theorem mutant_taint_top_count :
    (allExprs.filter (fun e => taint_mut e != .top)).length = 1716 := by
  decide

end SilicaMine.Spec
