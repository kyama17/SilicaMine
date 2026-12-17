import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.Gen.PrimFifoD2

/-!
# G2 skeleton for `prim-fifo-d2-xshadow` (issue #115)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.** The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies.  This file lives outside `SilicaMine/`
in `research/tasks/prim-fifo-d2-xshadow/sketches/` so an open proof never
pollutes the production build; the closed module will be
`SilicaMine.Spec.PrimFifoXShadow` (Stage 3).

Frozen imports reused verbatim (never edited or redefined):
`FourState`, `and4`, `or4`, `not4`, `mux4` from
`SilicaMine.Spec.XFreeRefinement`; `FifoInput` from
`SilicaMine.Protocol.SyncFifo` (via `Gen.PrimFifoD2`); and the pinned
OpenTitan `prim_fifo_sync` generated model `Gen.PrimFifoD2.GState` /
`Gen.PrimFifoD2.step` / `Gen.PrimFifoD2.out` / `Gen.PrimFifoD2.init` from
`SilicaMine/Spec/Gen/PrimFifoD2.lean` (Yosys 0.71 JSON
`research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`, SHA-256
`7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`,
49 cells).

The pinned register-carrier asymmetry is the content of this module: the
Yosys 0.71 JSON has three `$adff` cells with active-low `ARST_POLARITY = 0`
(`$procdff$160` = 2-bit `wptr_wrap_cnt_q` with `ARST_VALUE = 00`;
`$procdff$155` = 2-bit `rptr_wrap_cnt_q` with `ARST_VALUE = 00`;
`$procdff$150` = 1-bit `under_rst` with `ARST_VALUE = 1`) and one 16-bit
`$dff` storage cell `$procdff$143` with **no reset parameter**.  The shadow
state `PrimFifoXShadowState` lifts exactly these register carriers to
`FourState` and defines the full transition, not only the reset branch: the
asserted active-low reset (`.zero`) sets the `$adff` pointers/`underRst` to
their ARST values while holding the reset-less storage; the deasserted
branch (`.one`) computes the four-state push/pop control conditions with the
frozen `and4`/`or4`/`not4`/`mux4` algebra, increments pointers via `mux4`,
and updates the storage lane selected by the low pointer bit; the unknown
reset port values (`.x`/`.z`) are given an explicit conservative all-`.x`
branch (never silently treated as deasserted).

This is NOT a re-skin of #46's two-state `Gen.PrimFifoD2` link, NOT a #70
skid-buffer pin shadow, NOT a pointwise frozen `xHold_step`/`xStepW`
re-application, and NOT a bare abstract `Fin 2 → Fin 8 → FourState` array
hold: the headline theorem proves known-state abstraction compatibility with
`Gen.PrimFifoD2.step` over both reset branches, while leaf theorems prove
the pinned `$dff` storage X-preservation under reset, the full deasserted
four-state push/pop update, known→`.x` taint via an unknown `under_rst`
control, and the explicit unknown-reset branch.  Classification:
`REFORMALIZATION` / artifact-library extension of #46 (`opentitan-fifo`) and
#70 (`yosys-netlist-xshadow`); no mathematical novelty is claimed.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-! ## Pinned cell/image parameter record -/

/-- A Yosys netlist cell identifier, e.g. `$procdff$143`. -/
abbrev PrimCellId := String

/-- Frozen record naming the checked-in Yosys 0.71 `prim_fifo_sync`
(Depth = 2, Width = 8) image and its four register cells.  The strings are
the *measured* parameters from `contract.json`, not a claim about Yosys. -/
structure PrimFifoPin where
  jsonPath : String
  jsonSha256 : String
  yosysVersion : String
  yosysSha1 : String
  cells : Nat
  adffCells : List PrimCellId
  dffCells : List PrimCellId
  wptrCell : PrimCellId
  rptrCell : PrimCellId
  underRstCell : PrimCellId
  storageCell : PrimCellId
  wptrWidth : Nat
  rptrWidth : Nat
  underRstWidth : Nat
  storageWidth : Nat
  wptrArstValue : String
  rptrArstValue : String
  underRstArstValue : String
  wptrArstPolarity : Nat
  rptrArstPolarity : Nat
  underRstArstPolarity : Nat
  storageHasReset : Bool

/-- Pin of `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`:
Yosys 0.71+164 (git sha1 `9e75a4385`), 49 cells, three active-low `$adff`
cells (`ARST_VALUE` 00/00/1) and one 16-bit reset-less `$dff` storage cell. -/
def primFifoD2Pin : PrimFifoPin :=
  { jsonPath := "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
    jsonSha256 := "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
    yosysVersion := "0.71+164"
    yosysSha1 := "9e75a4385"
    cells := 49
    adffCells :=
      [ "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160"
      , "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155"
      , "$procdff$150" ]
    dffCells := ["$procdff$143"]
    wptrCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160"
    rptrCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155"
    underRstCell := "$procdff$150"
    storageCell := "$procdff$143"
    wptrWidth := 2
    rptrWidth := 2
    underRstWidth := 1
    storageWidth := 16
    wptrArstValue := "00"
    rptrArstValue := "00"
    underRstArstValue := "1"
    wptrArstPolarity := 0
    rptrArstPolarity := 0
    underRstArstPolarity := 0
    storageHasReset := false }

/-- Kernel-checked binding of the pinned JSON SHA, cell names and
`$adff`/`$dff` reset parameters used by the shadow. -/
theorem primFifoD2_pin_binding :
    primFifoD2Pin.jsonSha256 =
      "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6" ∧
    primFifoD2Pin.cells = 49 ∧
    primFifoD2Pin.adffCells =
      [ "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160"
      , "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155"
      , "$procdff$150" ] ∧
    primFifoD2Pin.dffCells = ["$procdff$143"] ∧
    primFifoD2Pin.wptrCell =
      "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160" ∧
    primFifoD2Pin.rptrCell =
      "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155" ∧
    primFifoD2Pin.underRstCell = "$procdff$150" ∧
    primFifoD2Pin.storageCell = "$procdff$143" ∧
    primFifoD2Pin.wptrWidth = 2 ∧ primFifoD2Pin.rptrWidth = 2 ∧
    primFifoD2Pin.underRstWidth = 1 ∧ primFifoD2Pin.storageWidth = 16 ∧
    primFifoD2Pin.wptrArstValue = "00" ∧ primFifoD2Pin.rptrArstValue = "00" ∧
    primFifoD2Pin.underRstArstValue = "1" ∧
    primFifoD2Pin.wptrArstPolarity = 0 ∧ primFifoD2Pin.rptrArstPolarity = 0 ∧
    primFifoD2Pin.underRstArstPolarity = 0 ∧
    primFifoD2Pin.storageHasReset = false := by
  sorry

/-! ## Four-state shadow layer (new module only) -/

/-- Four-state XOR built from frozen `and4` / `or4` / `not4`. -/
def primFifoXor4 (a b : FourState) : FourState :=
  or4 (and4 a (not4 b)) (and4 (not4 a) b)

/-- Four-state bit equality (XNOR), conservative `.x` on unknown bits. -/
def primFifoEq4 (a b : FourState) : FourState := not4 (primFifoXor4 a b)

/-- Embed a two-state control bit as a known four-state value. -/
def primFifoBool4 (b : Bool) : FourState := if b then .one else .zero

/-- Word/lane index bit `0 ↦ .zero`, `1 ↦ .one`. -/
def primFifoFin2Bit4 (k : Fin 2) : FourState :=
  if k.val = 0 then .zero else .one

/-- Four-state 2-bit wrap increment (`+1` modulo 4): bit 0 is negated, bit 1
is XORed with bit 0. -/
def primFifoInc2Vec (v : Fin 2 → FourState) : Fin 2 → FourState :=
  fun k =>
    if k.val = 0 then not4 (v 0)
    else primFifoXor4 (v 1) (v 0)

/-- Four-state `+2` modulo 4 on a 2-bit pointer: flip the MSB. -/
def primFifoPlusTwoVec (v : Fin 2 → FourState) : Fin 2 → FourState :=
  fun k => if k.val = 0 then v 0 else not4 (v 1)

/-- Four-state equality of two 2-bit vectors. -/
def primFifoEq2Vec (a b : Fin 2 → FourState) : FourState :=
  and4 (primFifoEq4 (a 0) (b 0)) (primFifoEq4 (a 1) (b 1))

/-- Pinned `$adff` ARST values encoded as known four-state vectors:
`$procdff$160` / `$procdff$155` have `ARST_VALUE = 00`; `$procdff$150`
has `ARST_VALUE = 1`. -/
def primFifoD2WptrArst : Fin 2 → FourState := fun _ => .zero
def primFifoD2RptrArst : Fin 2 → FourState := fun _ => .zero
def primFifoD2UnderRstArst : FourState := .one

/-- Four-state shadow state of the pinned 49-cell `prim_fifo_sync` image: the
two 2-bit wrap pointers (`$adff` ARST 00), the one-cycle `under_rst`
(`$adff` ARST 1), and the flat 16-bit `$dff` storage split into two 8-bit
words of four-state lanes (no reset parameter). -/
structure PrimFifoXShadowState where
  wptr : Fin 2 → FourState
  rptr : Fin 2 → FourState
  underRst : FourState
  mem : Fin 2 → Fin 8 → FourState

/-- Full clock-edge four-state shadow transition of the pinned image.

* `rst_n = .zero` (active-low asserted): the three `$adff` cells take their
  pinned ARST values (`wptr = 00`, `rptr = 00`, `underRst = 1`) and the
  reset-less `$dff` storage is held (`mem := s.mem`).
* `rst_n = .one` (deasserted): the full deasserted four-state transition —
  push/pop are computed with frozen `and4`/`or4`/`not4` from encoded known
  `FifoInput` controls and four-state pointer equality; pointers update by
  frozen `mux4` on the wrapped increment; `underRst := .zero`; storage lane
  `s.wptr 0` receives the encoded `inData` word through a lane-match `mux4`
  and the push `mux4`, otherwise the old storage is held.
* `rst_n = .x` or `.z`: an explicit conservative all-`.x` branch (`wptr`,
  `rptr`, `underRst`, and all `mem` lanes become `.x`), never silently
  treated as deasserted or asserted.  The compatibility and reset theorems
  restrict the reset port to the known `.zero`/`.one` cases. -/
def primFifoXShadowStep (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero then
    { wptr := primFifoD2WptrArst
      rptr := primFifoD2RptrArst
      underRst := primFifoD2UnderRstArst
      mem := s.mem }
  else if rst_n = .one then
    let push : FourState :=
      and4 (primFifoBool4 i.inValid)
        (and4 (not4 (primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)))
          (not4 s.underRst))
    let pop : FourState :=
      and4 (primFifoBool4 i.outReady)
        (and4 (not4 (primFifoEq2Vec s.wptr s.rptr))
          (not4 s.underRst))
    { wptr := fun k => mux4 push (primFifoInc2Vec s.wptr k) (s.wptr k)
      rptr := fun k => mux4 pop (primFifoInc2Vec s.rptr k) (s.rptr k)
      underRst := .zero
      mem := fun lane bit =>
        mux4 push
          (mux4 (primFifoEq4 (s.wptr 0) (primFifoFin2Bit4 lane))
            (primFifoBool4 (i.inData.getLsbD bit.val))
            (s.mem lane bit))
          (s.mem lane bit) }
  else
    { wptr := fun _ => .x
      rptr := fun _ => .x
      underRst := .x
      mem := fun _ _ => .x }

/-- Canonical embedding of a known two-state generated `GState` into the
four-state shadow (each pointer/under_rst/storage bit is encoded as known
`.zero`/`.one`; lane 0 is the LSB and `mem lane bit` is bit `bit` of the
8-bit word at the physical lane). -/
def primFifoXShadowOfGState (g : Gen.PrimFifoD2.GState) :
    PrimFifoXShadowState :=
  { wptr := fun k => primFifoBool4 (g.wptr.getLsbD k.val)
    rptr := fun k => primFifoBool4 (g.rptr.getLsbD k.val)
    underRst := primFifoBool4 g.underRst
    mem := fun lane bit => primFifoBool4 ((g.mem lane).getLsbD bit.val) }

/-- Known-bit predicate on shadow states: every pointer lane, `underRst`, and
storage bit is `.zero` or `.one` (no `.x`/`.z`). -/
def primFifoXShadowKnown (s : PrimFifoXShadowState) : Prop :=
  (∀ k : Fin 2, s.wptr k = .zero ∨ s.wptr k = .one) ∧
    (∀ k : Fin 2, s.rptr k = .zero ∨ s.rptr k = .one) ∧
    (s.underRst = .zero ∨ s.underRst = .one) ∧
    (∀ (lane : Fin 2) (bit : Fin 8),
      s.mem lane bit = .zero ∨ s.mem lane bit = .one)

/-- One-bit decode of a four-state value (only meaningful under
`primFifoXShadowKnown`; `.x`/`.z` map to `0` as a total default). -/
def primFifoXBitNat (v : FourState) : Nat := if v = .one then 1 else 0

/-- Total decode of a four-state 2-bit vector to `BitVec 2` (lane 0 = LSB). -/
def primFifoXVec2ToBitVec2 (v : Fin 2 → FourState) : BitVec 2 :=
  BitVec.ofNat 2 (primFifoXBitNat (v 0) + 2 * primFifoXBitNat (v 1))

/-- Total decode of an 8-lane four-state word to `BitVec 8` (bit 0 = LSB). -/
def primFifoXWordToBitVec8 (w : Fin 8 → FourState) : BitVec 8 :=
  BitVec.ofNat 8
    (primFifoXBitNat (w 0) + 2 * primFifoXBitNat (w 1) +
      4 * primFifoXBitNat (w 2) + 8 * primFifoXBitNat (w 3) +
      16 * primFifoXBitNat (w 4) + 32 * primFifoXBitNat (w 5) +
      64 * primFifoXBitNat (w 6) + 128 * primFifoXBitNat (w 7))

/-- Total decode of a four-state shadow state to the generated two-state
state.  On `primFifoXShadowKnown` states this is the exact abstraction
inverse of `primFifoXShadowOfGState`. -/
def primFifoXShadowToGState (s : PrimFifoXShadowState) :
    Gen.PrimFifoD2.GState :=
  { wptr := primFifoXVec2ToBitVec2 s.wptr
    rptr := primFifoXVec2ToBitVec2 s.rptr
    underRst := if s.underRst = .one then true else false
    mem := fun lane => primFifoXWordToBitVec8 (s.mem lane) }

/-! ## Frozen target signatures (G2 gate) -/

/-- **First lemma (leaf, reset branch).**  On the pinned `prim_fifo_sync`
image, an X in a storage `$dff` lane persists across an asserted reset step
(the `$dff` storage has no reset parameter), while the `$adff` pointers and
`under_rst` take their known ARST values. -/
theorem primFifoXShadow_reset_keeps_storage_x
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (lane : Fin 2) (bit : Fin 8) (hx : s.mem lane bit = .x) :
    (primFifoXShadowStep s .zero i).mem lane bit = .x ∧
      (primFifoXShadowStep s .zero i).wptr =
        (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStep s .zero i).rptr =
        (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStep s .zero i).underRst = FourState.one := by
  sorry

/-- **Unknown-reset semantics leaf.**  The reset port values `.x`/`.z` are
explicitly modelled by the conservative all-`.x` branch, never silently
treated as deasserted or asserted. -/
theorem primFifoXShadow_unknown_reset_all_x
    (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8))
    (hunk : ¬ (rst_n = .zero ∨ rst_n = .one)) :
    (primFifoXShadowStep s rst_n i).wptr =
        (fun _ : Fin 2 => FourState.x) ∧
      (primFifoXShadowStep s rst_n i).rptr =
        (fun _ : Fin 2 => FourState.x) ∧
      (primFifoXShadowStep s rst_n i).underRst = FourState.x ∧
      (primFifoXShadowStep s rst_n i).mem =
        (fun (_ : Fin 2) (_ : Fin 8) => FourState.x) := by
  sorry

/-- **Deasserted-branch taint leaf.**  With reset deasserted, an unknown
`under_rst` control makes the push condition `.x`; a known `.zero` pointer
bit merged via frozen `mux4` with its known `.one` increment becomes `.x`
(known → `.x` taint in the full deasserted transition, not sticky `xHold`). -/
theorem primFifoXShadow_deasserted_underRstX_taints_wptr
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .x) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) :
    (primFifoXShadowStep s .one i).wptr 0 = .x := by
  sorry

/-- **Deasserted-branch storage-hold leaf.**  With reset deasserted and
`inValid = false` the push condition is `.zero`, so every storage lane holds
its previous four-state value (including `.x`). -/
theorem primFifoXShadow_deasserted_no_push_holds_mem
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hin : i.inValid = false) (lane : Fin 2) (bit : Fin 8) :
    (primFifoXShadowStep s .one i).mem lane bit = s.mem lane bit := by
  sorry

/-- **Deasserted-branch storage-update leaf.**  With reset deasserted, a
non-full push (`underRst = .zero`, `inValid = true`, known not-full pointer
pair) and a known low pointer bit `.zero` overwrite storage lane 0 with the
known encoded input word bits, replacing any previous `.x` there. -/
theorem primFifoXShadow_deasserted_push_writes_lane0
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .zero) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) (bit : Fin 8) :
    (primFifoXShadowStep s .one i).mem 0 bit =
      primFifoBool4 (i.inData.getLsbD bit.val) := by
  sorry

/-- **Reset-branch compatibility leaf.**  On every embedded known generated
state, the shadow reset branch (`.zero`) agrees with the frozen generated
`Gen.PrimFifoD2.step` at `rst_n = false`. -/
theorem primFifoXShadow_reset_step_compatible
    (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep (primFifoXShadowOfGState g) .zero i =
      primFifoXShadowOfGState (Gen.PrimFifoD2.step g false i) := by
  sorry

/-- **Deasserted-branch compatibility leaf.**  On every embedded known
generated state, the full deasserted four-state shadow step (`.one`) agrees
with the frozen generated `Gen.PrimFifoD2.step` at `rst_n = true`. -/
theorem primFifoXShadow_deasserted_step_compatible
    (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep (primFifoXShadowOfGState g) .one i =
      primFifoXShadowOfGState (Gen.PrimFifoD2.step g true i) := by
  sorry

/-- **Headline (known-state abstraction compatibility).**  For every known
four-state shadow state (all pointer/under_rst/storage lanes `.zero`/`.one`)
and every known reset port value (`.zero` asserted or `.one` deasserted), the
full four-state shadow transition decodes exactly to the frozen generated
two-state step `Gen.PrimFifoD2.step` on the decoded state:
`toG (shadowStep s rst_n i) = Gen.PrimFifoD2.step (toG s) (rst_n = .one) i`. -/
theorem primFifoXShadow_known_step_compatible
    (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8))
    (hknown : primFifoXShadowKnown s)
    (hrst : rst_n = .zero ∨ rst_n = .one) :
    primFifoXShadowToGState (primFifoXShadowStep s rst_n i) =
      Gen.PrimFifoD2.step (primFifoXShadowToGState s) (rst_n = .one) i := by
  sorry

/-- **Non-vacuity / witness theorem.**  (a) There is a concrete shadow state
with `mem 0 0 = .x` and known pointer/under_rst whose reset step preserves the
storage lane `.x` while setting the `$adff` fields to known ARST values; and
(b) there is a concrete all-known shadow state whose reset step and
deasserted step both remain all-known (reset holds known storage and sets
`underRst = .zero` after the deasserted step). -/
theorem primFifoXShadow_nonvacuous :
    (∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
      s.mem 0 0 = .x ∧
        (primFifoXShadowStep s .zero i).mem 0 0 = .x ∧
        (primFifoXShadowStep s .zero i).wptr =
          (fun _ : Fin 2 => FourState.zero) ∧
        (primFifoXShadowStep s .zero i).rptr =
          (fun _ : Fin 2 => FourState.zero) ∧
        (primFifoXShadowStep s .zero i).underRst = FourState.one) ∧
    (∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
      primFifoXShadowKnown s ∧
        primFifoXShadowKnown (primFifoXShadowStep s .zero i) ∧
        primFifoXShadowKnown (primFifoXShadowStep s .one i) ∧
        (primFifoXShadowStep s .one i).underRst = FourState.zero) := by
  sorry

end SilicaMine.Spec.Skeleton
