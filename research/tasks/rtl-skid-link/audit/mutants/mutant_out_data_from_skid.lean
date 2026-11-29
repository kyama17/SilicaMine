/-
MUTANT (must be rejected): the output data register is the skid register
instead of the main register.

When main holds 7 and skid holds 9 the mutant emits 9, while the abstract model
emits 7.
-/
import SilicaMine.Spec.RtlSkid

namespace SilicaMine.Spec
open SilicaMine.Protocol

def badOutSkid (s : RtlSkidState Nat) : SkidOutput Nat where
  outValid := s.mainValid
  outData := if s.mainValid then some s.skidData else none
  inReady := !s.skidValid

theorem mutant_out_data_from_skid :
    badOutSkid { mainValid := true, mainData := 7, skidValid := true, skidData := 9 } =
      SkidState.out
        (rtlSkidAbs { mainValid := true, mainData := 7, skidValid := true, skidData := 9 }) := by
  decide

end SilicaMine.Spec
