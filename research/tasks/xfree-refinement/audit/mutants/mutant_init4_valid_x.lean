/-
MUTANT (must be rejected): `rtlSkidInit4` starts with an unknown valid bit
(`mainValid = X`) instead of `0`.

Refuting value: the reset state itself.  `rtlSkidAbs4 badInit4` is `none`
because the main valid bit is unknown, while the trace base case requires it to
be `some (rtlSkidInit (α := Bool))`.
-/
import SilicaMine.Spec.XFreeRefinement

namespace SilicaMine.Spec

open SilicaMine.Protocol

def badInit4 : RtlSkidState4 where
  mainValid := .x
  mainData := .zero
  skidValid := .zero
  skidData := .zero

theorem mutant_init4_valid_x :
    rtlSkidAbs4 badInit4 = some (rtlSkidInit (α := Bool)) := by
  rfl

end SilicaMine.Spec
