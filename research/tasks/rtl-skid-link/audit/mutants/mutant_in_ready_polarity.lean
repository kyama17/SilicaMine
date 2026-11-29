/-
MUTANT (must be rejected): `in_ready` is the skid-valid bit instead of its
negation.

With an empty skid register (skidValid = false) the RTL model claims in_ready =
false, while the abstract model has in_ready = true.
-/
import SilicaMine.Spec.RtlSkid

namespace SilicaMine.Spec
open SilicaMine.Protocol

def badOut (s : RtlSkidState Nat) : SkidOutput Nat where
  outValid := s.mainValid
  outData := if s.mainValid then some s.mainData else none
  inReady := s.skidValid

theorem mutant_in_ready_polarity :
    badOut { mainValid := true, mainData := 7, skidValid := false, skidData := 0 } =
      SkidState.out
        (rtlSkidAbs { mainValid := true, mainData := 7, skidValid := false, skidData := 0 }) := by
  decide

end SilicaMine.Spec
