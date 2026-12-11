import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth

/-!
# G2 skeleton for `yosys-netlist-xshadow` (issue #70)

The five target signatures frozen in `contract.json` are reproduced here
verbatim, each with an intentionally open `by sorry` body.  This file lives
outside `SilicaMine/` so an open proof never pollutes the production build;
the closed proofs live in the new additive module
`SilicaMine.Spec.YosysNetlistXShadow`.

The new L1 definitions (`NetCellId`, `NetPin`, `netlistPinDw1`, `netlistPinW2`,
`NetShadowState`, `NetShadowInput`, `cellShadowedX`, `netShadowStep`,
`netShadowOutData`) are repeated with the same shapes so the frozen statements
elaborate exactly as contracted.  The target statement types contain no
`True`/`False`/`sorry`/`admit`; the `sorry` occurs only in the sketch bodies.
A clean `lake env lean` exits 0 with only the expected `declaration uses 'sorry'`
warnings.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## L1 definitions (new module only, frozen at G1) -/

abbrev NetCellId := String

structure NetPin where
  jsonSha256 : String
  yosysVersion : String
  yosysSha1 : String
  cells : Nat
  dataWidth : Nat
  mainValidCell : NetCellId
  adffCells : List NetCellId

def netlistPinDw1 : NetPin :=
  { jsonSha256 := "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
    yosysVersion := "0.33"
    yosysSha1 := "2584903a060"
    cells := 32
    dataWidth := 1
    mainValidCell := "$procdff$58"
    adffCells := ["$procdff$58", "$procdff$59", "$procdff$60", "$procdff$61"] }

def netlistPinW2 : NetPin :=
  { jsonSha256 := "7d871c15c276c08f297b3f8705c4a948a6fee5fd020bfe1094994d86c568829a"
    yosysVersion := "0.33"
    yosysSha1 := "2584903a060"
    cells := 32
    dataWidth := 2
    mainValidCell := "$procdff$60"
    adffCells := ["$procdff$58", "$procdff$59", "$procdff$60", "$procdff$61"] }

structure NetShadowState (W : Nat) where
  mainValid : XState
  mainData : Fin W → XState
  skidValid : XState
  skidData : Fin W → XState

structure NetShadowInput (W : Nat) where
  inValid : XState
  inData : Fin W → XState
  outReady : XState

def netCellCarrier {W : Nat} (s : NetShadowState W) (c : NetCellId) : FourState :=
  if c = netlistPinDw1.mainValidCell || c = netlistPinW2.mainValidCell then s.mainValid.reg
  else s.skidValid.reg

def cellShadowedX {W : Nat} (s : NetShadowState W) (c : NetCellId) : Prop :=
  netCellCarrier s c = .x

def netSelect {W : Nat} (rst_n : FourState) (i : NetShadowInput W) : FourState :=
  and4 rst_n (i.inValid).reg

def netShadowLaneData {W : Nat} (i : NetShadowInput W) : FourState :=
  if h : W = 0 then .zero else (i.inData ⟨0, Nat.pos_of_ne_zero h⟩).reg

def netShadowStep {W : Nat} (s : NetShadowState W) (rst_n : FourState)
    (i : NetShadowInput W) : NetShadowState W where
  mainValid := xStep s.mainValid
    { inValid := netSelect rst_n i, inData := netShadowLaneData i, outReady := (i.outReady).reg }
  mainData := fun j =>
    { reg := mux4 (netSelect rst_n i) (i.inData j).reg (s.mainData j).reg
      underRst := false
      muxX := false }
  skidValid := xStep s.skidValid
    { inValid := or4 (i.inValid).reg (not4 (i.outReady).reg)
      inData := netShadowLaneData i
      outReady := (i.outReady).reg }
  skidData := fun j =>
    { reg := mux4 (netSelect rst_n i) (i.inData j).reg (s.skidData j).reg
      underRst := false
      muxX := false }

def netShadowOutData {W : Nat} (s : NetShadowState W) : Fin W → XState := s.mainData

/-! ## Frozen theorem signatures (G2 gate) -/

theorem netlistXShadow_adff_hold (s : NetShadowState 1) (i : NetShadowInput 1)
    (hcell : cellShadowedX s netlistPinDw1.mainValidCell) :
    (netShadowStep s .one i).mainValid.reg = .x ∧
      xDet (netShadowStep s .one i).mainValid = .top := by
  sorry

theorem xControlFanoutW_w2 (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .x)
    (hbr : ∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) :
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 2 := by
  sorry

theorem xControlFanoutW_w2_data_single (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .one) (hd0 : (i.inData 0).reg = .x)
    (hd1 : (i.inData 1).reg = .one) :
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 1 ∧
      xDet ((netShadowOutData (netShadowStep s .one i)) 1) = .cst true := by
  sorry

theorem netlistXShadow_det_sound_w2 (s : NetShadowState 2) :
    ∀ j : Fin 2, Dom.gamma (xDet ((netShadowOutData s) j)) ((netShadowOutData s j).reg) := by
  sorry

theorem netlistXShadow_w2_nonvacuous : ∃ (s : NetShadowState 2) (i : NetShadowInput 2),
    (i.inValid).reg = .x ∧ (∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) ∧
      xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 2 := by
  sorry

end SilicaMine.Spec.Skeleton
