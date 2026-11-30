/-
INDEPENDENT MUTANT (Stage-4 reviewer, must be rejected).

Misreading, from the contract only: the scoped predicate is read as covering
the sampled controls (`inValid`, `outReady`) and nothing else, i.e. data in a
`valid = 1` register is assumed harmless.  Under that reading the X-optimism
stream `xInp` (one beat with `inData = X` under `inValid = 1`) would still have
a two-state abstraction at `t = 1`.

Refuting value: `xInp 0 = { inValid := 1, inData := X, outReady := 0 }` at
`t = 1`.  The frozen `rtlSkidAbs4` returns `none` there (a `valid = 1` register
holds `X`), so `isSome` is `false`, not `true`.  Dropping the `valid = 1` data
guard is exactly what `rtlSkid_xfree_necessary` rules out.
-/
import SilicaMine.Spec.XFreeRefinement

namespace SilicaMine.Spec

/-- The claimed (false) statement: with only the controls constrained, the
four-state run of `xInp` still has a two-state abstraction. -/
theorem indep_xfree_inputs_only :
    (rtlSkidAbs4 (rtlSkidRun4 xInp 1)).isSome = true := by
  rfl

end SilicaMine.Spec
