/-
MUTANT (must be rejected): `rtlSkidAbs4` ignores the `valid = 1` data guard and
always uses `(alpha data).getD false`.

Refuting values: `xInp 0 = { inValid := 1, inData := X, outReady := 0 }` and
`t = 1`.  The real abstraction is `none` at that cycle because the main
register is valid with data `X`; the mutant instead returns
`some { mainValid := true, mainData := false, ... }`, so the necessity witness
is destroyed.
-/
import SilicaMine.Spec.XFreeRefinement

namespace SilicaMine.Spec

open SilicaMine.Protocol

def badAbs4 (s : RtlSkidState4) : Option (RtlSkidState Bool) :=
  match alpha s.mainValid, alpha s.skidValid with
  | some mv, some sv =>
      some { mainValid := mv, mainData := ((alpha s.mainData).getD false), skidValid := sv, skidData := ((alpha s.skidData).getD false) }
  | _, _ => none

theorem mutant_abs4_ignores_data : badAbs4 (rtlSkidRun4 xInp 1) = none := by
  decide

end SilicaMine.Spec
