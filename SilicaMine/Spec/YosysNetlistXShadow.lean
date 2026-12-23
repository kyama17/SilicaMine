import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth

/-!
# Cell-level X-shadow of the pinned Yosys netlist images (issue #70)

An **additive** library artifact: a cell-level four-state shadow of the two
already checked-in 32-cell `skid_buffer` netlist images of Yosys 0.33
(`2584903a060`) — `DATA_W = 1` (`skid_dw1.json`, sha256 `71ebba82…`) and
`DATA_W = 2` (`skid_w2.json`, sha256 `7d871c15…`).  No existing definition,
signature or proof is edited; the frozen Paper 8 detector API
(`FourState`/`and4`/`or4`/`not4`/`mux4`, `XState`/`xStep`/`xDet`,
`xTaintCountW`) is reused unchanged.

The shadow is an **assumption/injection justified only on the two pinned
images** and only for the register/data carries: a named `$adff` carrying X
persists across one deasserted-reset shadow step, and an X on the control mux
select taints **both** `W = 2` data lanes (`xTaintCountW = 2`) whereas a single
data-bit X taints one lane (`= 1`).  There is no full Verilog X semantics (no
Z strength, tri-state resolution, multiple drivers, delay, event scheduling or
IEEE-1800 conformance), no new pin/parser/emitter, no external tool, no
`bv_decide`/`native_decide`, and no synthesis or mathematical-novelty claim.
Classification: `REFORMALIZATION` / artifact-library extension of
`spec_yosys_skid`.

Erratum (#137, Option A1, 2026-12-23): `netlistPinW2.mainValidCell` is
corrected from `$procdff$60` (2-bit `main_data_q`) to `$procdff$58` (1-bit
`main_valid_q` in both images).  Metadata and documentation only; theorem
names, signatures and proofs are unchanged.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## L1 — frozen pin records and shadow layer (new module only) -/

/-- A netlist cell identifier, e.g. the checked-in `$procdff$58`. -/
abbrev NetCellId := String

/-- A frozen record naming one checked-in netlist image.  The strings are the
*measured* pins from `contract.json`, not a claim about Yosys itself. -/
structure NetPin where
  jsonSha256 : String
  yosysVersion : String
  yosysSha1 : String
  cells : Nat
  dataWidth : Nat
  mainValidCell : NetCellId
  adffCells : List NetCellId

/-- Pin of `research/tasks/yosys-translator/data/skid_dw1.json`: 32 cells,
four `$adff` (`$procdff$58..61`), `WIDTH = 1` at the main-valid cell. -/
def netlistPinDw1 : NetPin :=
  { jsonSha256 := "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
    yosysVersion := "0.33"
    yosysSha1 := "2584903a060"
    cells := 32
    dataWidth := 1
    mainValidCell := "$procdff$58"
    adffCells := ["$procdff$58", "$procdff$59", "$procdff$60", "$procdff$61"] }

/-- Pin of `research/tasks/yosys-param/data/skid_w2.json`: 32 cells, four
`$adff`, main-valid `$procdff$58` at `WIDTH = 1` (as in the DW1 image) and
`$procdff$60/$61` at `WIDTH = 2` (14 `$mux`, 3 `$pmux`). -/
def netlistPinW2 : NetPin :=
  { jsonSha256 := "7d871c15c276c08f297b3f8705c4a948a6fee5fd020bfe1094994d86c568829a"
    yosysVersion := "0.33"
    yosysSha1 := "2584903a060"
    cells := 32
    dataWidth := 2
    mainValidCell := "$procdff$58"
    adffCells := ["$procdff$58", "$procdff$59", "$procdff$60", "$procdff$61"] }

/-- The shadow of the pinned image's register carriers, one `XState` per
`$adff` Q. -/
structure NetShadowState (W : Nat) where
  mainValid : XState
  mainData : Fin W → XState
  skidValid : XState
  skidData : Fin W → XState

/-- Shadow of the sampled netlist ports, one `XState` per input. -/
structure NetShadowInput (W : Nat) where
  inValid : XState
  inData : Fin W → XState
  outReady : XState

/-- Carrier of a named pinned cell inside a shadow state.  `$procdff$58` is
the 1-bit main-valid `$adff` in both pinned images (DW1 and W2), so it aliases
the `mainValid` register; every other register cell name aliases `skidValid`.
This is only a coarse main-valid-vs-rest predicate, not a faithful cell map:
the W = 2 data cells (`$procdff$60/$61`) are modeled separately by
`NetShadowState.mainData` / `skidData` and are not faithfully aliased here. -/
def netCellCarrier {W : Nat} (s : NetShadowState W) (c : NetCellId) : FourState :=
  if c = netlistPinDw1.mainValidCell ∨ c = netlistPinW2.mainValidCell then s.mainValid.reg
  else s.skidValid.reg

/-- Hypothesis that a named pinned cell's carrier is X. -/
def cellShadowedX {W : Nat} (s : NetShadowState W) (c : NetCellId) : Prop :=
  netCellCarrier s c = .x

/-- The control select of the pinned D-cones.  `ARST_POLARITY = 0`: the
deasserted reset port `rst_n = .one` passes the sampled `inValid` net; an
asserted reset masks it to `.zero`. -/
def netSelect {W : Nat} (rst_n : FourState) (i : NetShadowInput W) : FourState :=
  and4 rst_n (i.inValid).reg

/-- A representative data bit for the control D-cone; `W = 0` is not a pinned
image and supplies no bit, so it is refused with a `.zero` placeholder. -/
def netShadowLaneData {W : Nat} (i : NetShadowInput W) : FourState :=
  if h : W = 0 then .zero else (i.inData ⟨0, Nat.pos_of_ne_zero h⟩).reg

/-- Four-state shadow of the pinned image's D-cones, built only from the
frozen `and4` / `or4` / `not4` / `mux4` / `xStep`.  `.one` is the deasserted
asynchronous reset port.  The data lanes use the LRM merge rule `mux4`, so an
X select over differing branches yields `.x` in each lane — the control X
fans out to every lane. -/
def netShadowStep {W : Nat} (s : NetShadowState W) (rst_n : FourState)
    (i : NetShadowInput W) : NetShadowState W where
  mainValid := xStep s.mainValid
    { inValid := netSelect rst_n i
      inData := netShadowLaneData i
      outReady := (i.outReady).reg }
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

/-- The `W` shadow data lanes whose `xTaintCountW` is counted. -/
def netShadowOutData {W : Nat} (s : NetShadowState W) : Fin W → XState := s.mainData

/-! ## L2 — pin-named bridges (not bare re-statements of the frozen lemmas) -/

/-- Unfolding the DW1 pin turns the named-cell hypothesis into the concrete
carrier fact `s.mainValid.reg = .x`. -/
lemma cellShadowedX_dw1_mainValid (s : NetShadowState 1)
    (h : cellShadowedX s netlistPinDw1.mainValidCell) : s.mainValid.reg = .x := by
  simpa [cellShadowedX, netCellCarrier, netlistPinDw1] using h

/-- At the pinned `W = 2` image the deasserted-reset control select is exactly
the sampled `inValid` net.  This lemma names `netlistPinW2` (the W=2 JSON pin)
so the fan-out theorem is tied to the image, not to an abstract `Fin 2` model. -/
lemma netlistPinW2_control_select (i : NetShadowInput 2) :
    netSelect .one i = (i.inValid).reg := by
  cases h : (i.inValid).reg <;> simp [netSelect, and4, h]

/-- `Fin 2` has exactly two inhabitants (used to unfold the aggregate count). -/
lemma fin2_eq_zero_or_one (j : Fin 2) : j = 0 ∨ j = 1 := by
  have hle : j.val ≤ 1 := Nat.le_of_lt_succ j.2
  rcases Nat.eq_zero_or_pos j.val with hz | hp
  · left
    apply Fin.ext
    simp [hz]
  · right
    apply Fin.ext
    exact Nat.le_antisymm hle (Nat.succ_le_iff.mp hp)

/-- Evaluate `xTaintCountW` at W=2 when exactly lane 0 is `.top`. -/
lemma xTaintCountW_fin2_one (f : Fin 2 → XState)
    (h0 : xDet (f 0) = .top) (h1 : xDet (f 1) ≠ .top) : xTaintCountW f = 1 := by
  unfold xTaintCountW
  have hf : (Finset.univ.filter (fun j : Fin 2 => xDet (f j) = .top)) = {0} := by
    ext j
    rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp [h0, h1]
  rw [hf]
  simp

/-- Evaluate `xTaintCountW` at W=2 when both lanes are `.top`. -/
lemma xTaintCountW_fin2_two (f : Fin 2 → XState)
    (h0 : xDet (f 0) = .top) (h1 : xDet (f 1) = .top) : xTaintCountW f = 2 := by
  unfold xTaintCountW
  have hf : (Finset.univ.filter (fun j : Fin 2 => xDet (f j) = .top)) = {0, 1} := by
    ext j
    rcases fin2_eq_zero_or_one j with rfl | rfl <;> simp [h0, h1]
  rw [hf]
  simp

/-! ## L2/L3 — frozen target theorems -/

/-- **First lemma (C1, enabling bridge).**  An X held in the pinned DW1
main-valid `$adff` (`$procdff$58`, `ARST_POLARITY = 0`, `ARST_VALUE = 0`)
persists across one deasserted-reset shadow step, and the detector verdict is
the conservative upper bound `.top`. -/
theorem netlistXShadow_adff_hold (s : NetShadowState 1) (i : NetShadowInput 1)
    (hcell : cellShadowedX s netlistPinDw1.mainValidCell) :
    (netShadowStep s .one i).mainValid.reg = .x ∧
      xDet (netShadowStep s .one i).mainValid = .top := by
  have hreg : s.mainValid.reg = .x := cellShadowedX_dw1_mainValid s hcell
  constructor
  · simp [netShadowStep, xStep, hreg]
  · simp [netShadowStep, xStep, xDet, hreg]

/-- **First lemma (C2, novelty core).**  On the pinned `W = 2` image an X on
the control mux select, with differing data/register branches, taints **both**
data lanes: `xTaintCountW` of the shadow output data is 2.  The cell-level
content is the width-indexed fan-out of the pinned control net; it does not
reduce to `xMux_sound_width`. -/
theorem xControlFanoutW_w2 (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .x)
    (hbr : ∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) :
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 2 := by
  have hsel' : netSelect .one i = .x := by
    rw [netlistPinW2_control_select i]
    exact hsel
  unfold xTaintCountW
  simp [netShadowOutData, netShadowStep, hsel', xDet, mux4, hbr]

/-- **Companion.**  With a known control select (`inValid = .one`) an X on
data bit 0 taints only lane 0 (`xTaintCountW = 1`) and lane 1 stays
`.cst true`.  This kills the mutant that spreads a data X across all lanes. -/
theorem xControlFanoutW_w2_data_single (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .one) (hd0 : (i.inData 0).reg = .x)
    (hd1 : (i.inData 1).reg = .one) :
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 1 ∧
      xDet ((netShadowOutData (netShadowStep s .one i)) 1) = .cst true := by
  have hsel' : netSelect .one i = .one := by
    rw [netlistPinW2_control_select i]
    exact hsel
  constructor
  · apply xTaintCountW_fin2_one
    · simp [netShadowOutData, netShadowStep, hsel', xDet, mux4, hd0]
    · simp [netShadowOutData, netShadowStep, hsel', xDet, mux4, hd1]
  · simp [netShadowOutData, netShadowStep, hsel', xDet, mux4, hd1]

/-- **Conservative upper bound.**  At every W=2 data lane the detector
verdict concretises the shadow carrier (frozen `xDet_sound`), so `.top` is
never an optimistic known value. -/
theorem netlistXShadow_det_sound_w2 (s : NetShadowState 2) :
    ∀ j : Fin 2, Dom.gamma (xDet ((netShadowOutData s) j)) ((netShadowOutData s j).reg) := by
  intro j
  exact xDet_sound ((netShadowOutData s) j)

/-- **W=2 non-vacuity.**  An explicit shadow/input pair on the pinned image
with an X control select and differing branches really yields count 2, so the
two first lemmas instantiate non-trivially. -/
theorem netlistXShadow_w2_nonvacuous : ∃ (s : NetShadowState 2) (i : NetShadowInput 2),
    (i.inValid).reg = .x ∧ (∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) ∧
      xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 2 := by
  let s : NetShadowState 2 :=
    { mainValid := { reg := .zero, underRst := false, muxX := false }
      mainData := fun _ => { reg := .one, underRst := false, muxX := false }
      skidValid := { reg := .zero, underRst := false, muxX := false }
      skidData := fun _ => { reg := .zero, underRst := false, muxX := false } }
  let i : NetShadowInput 2 :=
    { inValid := { reg := .x, underRst := false, muxX := false }
      inData := fun _ => { reg := .zero, underRst := false, muxX := false }
      outReady := { reg := .one, underRst := false, muxX := false } }
  refine ⟨s, i, rfl, ?_, ?_⟩
  · intro j
    simp [s, i]
  · exact xControlFanoutW_w2 s i rfl (by
      intro j
      simp [s, i])

end SilicaMine.Spec
