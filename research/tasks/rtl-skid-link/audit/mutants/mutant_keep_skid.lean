/-
MUTANT (must be rejected): on a `main && skid && out_ready` cycle the step
moves `skid` to `main` but forgets to clear `skid_valid`.

The mutant keeps the same beat in both registers, so the abstraction has a
non-empty `skid` where the abstract model has `none`.
-/
import SilicaMine.Spec.RtlSkid

namespace SilicaMine.Spec
open SilicaMine.Protocol

def badStep [Inhabited α] (s : RtlSkidState α) (i : SkidInput α) : RtlSkidState α :=
  if s.mainValid && s.skidValid && i.outReady then
    { s with mainValid := true, mainData := s.skidData }
  else
    rtlSkidStep s i

theorem mutant_keep_skid :
    rtlSkidAbs
        (badStep (α := Nat) { mainValid := true, mainData := 7, skidValid := true, skidData := 9 }
          { inValid := false, inData := 0, outReady := true }) =
      skidStep
        (rtlSkidAbs { mainValid := true, mainData := 7, skidValid := true, skidData := 9 })
        { inValid := false, inData := 0, outReady := true } := by
  decide

end SilicaMine.Spec
