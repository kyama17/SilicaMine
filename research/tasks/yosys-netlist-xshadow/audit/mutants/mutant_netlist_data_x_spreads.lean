import SilicaMine.Spec.YosysNetlistXShadow

/-!
# Mutant: a data-bit X spreads across both W=2 lanes

The shadow is mutated so an X on data bit 0 also taints lane 1.  The frozen
companion theorem `xControlFanoutW_w2_data_single` keeps lane 1 at `.cst true`,
so this mutant MUST FAIL `lake env lean`.
-/

set_option autoImplicit false

open SilicaMine.Spec

example (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .one) (hd0 : (i.inData 0).reg = .x)
    (hd1 : (i.inData 1).reg = .one) :
    xDet ((netShadowOutData (netShadowStep s .one i)) 1) = .top := by
  have h := xControlFanoutW_w2_data_single s i hsel hd0 hd1
  rw [h.2]
  exact (by decide : Dom.cst true = Dom.top)
