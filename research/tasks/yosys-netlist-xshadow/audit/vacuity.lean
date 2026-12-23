import SilicaMine.Spec.YosysNetlistXShadow

/-!
# G4 vacuity witnesses for `yosys-netlist-xshadow` (issue #70)

Four concrete witnesses required by `contract.json#acceptance.vacuity_witness`:
(a) the pinned DW1 `$procdff$58` main-valid carry holds X even though the
    sampled data would be a known `.one`;
(b) the pinned W=2 image with an X control select and differing branches gives
    `xTaintCountW = 2`;
(c) a W=2 single data-bit X gives count `1` and leaves lane 1 `.cst true`;
(d) the checked-in W=0 refusal SHA (`2f6fc131…`) is exhibited as a pin.

This file must compile with exit 0.
-/

set_option autoImplicit false

namespace Vacuity

open SilicaMine.Spec

/-! (a) Non-vacuous DW1 hold: known sample, X carry. -/

example : ∃ (s : NetShadowState 1) (i : NetShadowInput 1),
    cellShadowedX s netlistPinDw1.mainValidCell ∧
    netShadowLaneData i = .one ∧
    (netShadowStep s .one i).mainValid.reg = .x ∧
    xDet (netShadowStep s .one i).mainValid = .top := by
  let s : NetShadowState 1 :=
    { mainValid := { reg := .x, underRst := false, muxX := false }
      mainData := fun _ => { reg := .zero, underRst := false, muxX := false }
      skidValid := { reg := .zero, underRst := false, muxX := false }
      skidData := fun _ => { reg := .zero, underRst := false, muxX := false } }
  let i : NetShadowInput 1 :=
    { inValid := { reg := .one, underRst := false, muxX := false }
      inData := fun _ => { reg := .one, underRst := false, muxX := false }
      outReady := { reg := .one, underRst := false, muxX := false } }
  refine ⟨s, i, ?_, ?_, ?_, ?_⟩
  · simp [cellShadowedX, netCellCarrier, netlistPinDw1, s]
  · simp [netShadowLaneData, i]
  · exact (netlistXShadow_adff_hold s i (by
      simp [cellShadowedX, netCellCarrier, netlistPinDw1, s])).1
  · exact (netlistXShadow_adff_hold s i (by
      simp [cellShadowedX, netCellCarrier, netlistPinDw1, s])).2

/-! (b) Non-vacuous W=2 control-X witness: count 2, not 1. -/

example : ∃ (s : NetShadowState 2) (i : NetShadowInput 2),
    (i.inValid).reg = .x ∧ (∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) ∧
      xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 2 := by
  exact netlistXShadow_w2_nonvacuous

/-! (c) W=2 data-X witness: count 1, lane 1 stays known. -/

example : ∃ (s : NetShadowState 2) (i : NetShadowInput 2),
    (i.inValid).reg = .one ∧ (i.inData 0).reg = .x ∧ (i.inData 1).reg = .one ∧
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 1 ∧
      xDet ((netShadowOutData (netShadowStep s .one i)) 1) = .cst true := by
  let s : NetShadowState 2 :=
    { mainValid := { reg := .zero, underRst := false, muxX := false }
      mainData := fun _ => { reg := .zero, underRst := false, muxX := false }
      skidValid := { reg := .zero, underRst := false, muxX := false }
      skidData := fun _ => { reg := .zero, underRst := false, muxX := false } }
  let i : NetShadowInput 2 :=
    { inValid := { reg := .one, underRst := false, muxX := false }
      inData := fun j => if j = 0 then
        { reg := .x, underRst := false, muxX := false }
        else { reg := .one, underRst := false, muxX := false }
      outReady := { reg := .one, underRst := false, muxX := false } }
  refine ⟨s, i, rfl, ?_, ?_, ?_, ?_⟩
  · simp [i]
  · simp [i]
  · exact (xControlFanoutW_w2_data_single s i rfl (by simp [i]) (by simp [i])).1
  · exact (xControlFanoutW_w2_data_single s i rfl (by simp [i]) (by simp [i])).2

/-! (d) W=0 refusal witness pinned from the checked-in manifest. -/

/-- The SHA-256 of `research/tasks/yosys-param/data/skid_w0_refused.json`. -/
def w0RefusedSha : String :=
  "2f6fc131ecd1e54b2ee37e807e841b006c60a74f57d852ee346415fcf19e797d"

example : w0RefusedSha =
    "2f6fc131ecd1e54b2ee37e807e841b006c60a74f57d852ee346415fcf19e797d" := rfl

example : netlistPinDw1.jsonSha256 =
    "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d" := rfl

example : netlistPinW2.jsonSha256 =
    "7d871c15c276c08f297b3f8705c4a948a6fee5fd020bfe1094994d86c568829a" := rfl

example : netlistPinDw1.mainValidCell = "$procdff$58" ∧
    netlistPinW2.mainValidCell = "$procdff$58" ∧
    netlistPinDw1.cells = 32 ∧ netlistPinW2.cells = 32 ∧
    netlistPinDw1.dataWidth = 1 ∧ netlistPinW2.dataWidth = 2 := by
  simp [netlistPinDw1, netlistPinW2]

end Vacuity
