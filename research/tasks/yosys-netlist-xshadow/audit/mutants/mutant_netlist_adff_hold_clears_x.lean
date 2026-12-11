import SilicaMine.Spec.YosysNetlistXShadow

/-!
# Mutant: the pinned $adff main-valid carrier is CLEARED instead of held

`netShadowStep` is mutated so that with `rst_n = .one` the main-valid carrier
becomes `.zero` rather than holding `.x`.  The frozen enabling bridge
`netlistXShadow_adff_hold` rejects this mutant: its pinned-DW1 witness forces
`.x`, so the mutated claim `.zero` is contradictory.  This file MUST FAIL
`lake env lean`.
-/

set_option autoImplicit false

open SilicaMine.Spec

example (s : NetShadowState 1) (i : NetShadowInput 1)
    (hcell : cellShadowedX s netlistPinDw1.mainValidCell) :
    (netShadowStep s .one i).mainValid.reg = .zero := by
  have h := netlistXShadow_adff_hold s i hcell
  rw [h.1]
  exact (by decide : (.x : FourState) = .zero)
