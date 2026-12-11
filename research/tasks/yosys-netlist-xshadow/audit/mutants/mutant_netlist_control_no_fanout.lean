import SilicaMine.Spec.YosysNetlistXShadow

/-!
# Mutant: the W=2 control X reaches only one lane

The shadow is mutated so an X on the control mux select (`inValid`) taints only
data lane 0.  The frozen novelty-core theorem `xControlFanoutW_w2` requires
`xTaintCountW = 2` on the pinned W=2 image, so this mutant MUST FAIL
`lake env lean`.
-/

set_option autoImplicit false

open SilicaMine.Spec

example (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .x)
    (hbr : ∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) :
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 1 := by
  have h2 := xControlFanoutW_w2 s i hsel hbr
  rw [h2]
  exact (by decide : (2 : Nat) = 1)
