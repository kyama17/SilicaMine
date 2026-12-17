import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.Gen.PrimArbiterPpcN4

/-!
# G2 skeleton for `prim-arbiter-ppc-xshadow` (issue #116)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.** The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies. This file lives outside `SilicaMine/`
in `research/tasks/prim-arbiter-ppc-xshadow/sketches/` so an open proof never
pollutes the production build; the closed module will be
`SilicaMine.Spec.PrimArbiterPpcXShadow` (Stage 3).

Frozen imports reused verbatim (never edited or redefined):
`FourState`, `and4`, `or4`, `not4`, `mux4` from
`SilicaMine.Spec.XFreeRefinement`; and the pinned OpenTitan
`prim_arbiter_ppc` generated model `Gen.PrimArbiterPpcN4.GState` /
`.PpcOut` / `.step` / `.maskNext` / `.out` / `.init` from
`SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean` (Yosys 0.71 JSON
`research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json`,
SHA-256 `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`,
18 cells).

The pinned register asymmetry is the content of this module: the Yosys 0.71
JSON has exactly one register, the 4-bit rotating mask `$procdff$71`
(`$adff`, WIDTH=4, active-low ARST_POLARITY=0, ARST_VALUE=`0000`, CLK_POLARITY=1,
ARST net 3 `rst_ni`, CLK net 2 `clk_i`). The shadow lifts this mask carrier to
`FourState` and defines a total transition: asserted reset (`.zero`) clears
every lane to the pinned known-zero ARST value; deasserted reset (`.one`) is
the full four-state mask update (zero-mask fallback `arbReq`, prefix OR,
shift/hold/backpressure branches built from frozen `and4`/`or4`/`not4`/`mux4`);
unknown reset port values (`.x`/`.z`) take an explicit conservative all-`.x`
branch (never silently treated as asserted or deasserted). A combinational
grant fan-out companion (`ppcOutX`/`ppcGntX`) is also additive and tied to the
frozen `Gen.PrimArbiterPpcN4.out` on known states.

This is NOT a re-skin of #50/#52/#66's two-state link, NOT a #70 skid-buffer
pin shadow, and NOT a #95 abstract generic-N bus-arbiter FSM: the headline
theorem proves full four-state step compatibility with the frozen generated
`Gen.PrimArbiterPpcN4.step`/`maskNext` on known states, while the binding
theorem freezes the measured 18-cell JSON parameters. Classification:
`REFORMALIZATION` / artifact-library extension of #50/#52/#66 and #70; no
mathematical novelty is claimed.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-! ## Pinned cell/image parameter record -/

/-- A Yosys netlist cell identifier, e.g. `$procdff$71`. -/
abbrev PpcCellId := String

/-- Frozen record naming the checked-in Yosys 0.71 `prim_arbiter_ppc`
image (N = 4, DW = 32, EnDataPort = 0) and its single `$adff` mask cell. -/
structure PpcN4Pin where
  jsonPath : String
  jsonSha256 : String
  yosysVersion : String
  yosysSha1 : String
  cells : Nat
  muxCells : Nat
  orCells : Nat
  reduceOrCells : Nat
  logicAndCells : Nat
  xorCells : Nat
  adffCells : Nat
  andCells : Nat
  logicNotCells : Nat
  adffCellNames : List PpcCellId
  maskCell : PpcCellId
  maskCellType : String
  maskWidth : Nat
  maskArstValue : String
  maskArstPolarity : Nat
  maskClkPolarity : Nat
  maskArstPort : String
  maskClkPort : String
  maskArstNet : Nat
  maskClkNet : Nat
  maskDNet : List Nat
  maskQNet : List Nat

/-- Pin of `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json`:
Yosys 0.71+164 (git sha1 `9e75a4385`), 18 cells, sole register `$procdff$71`
(`$adff`, WIDTH=4, active-low `ARST_VALUE = 0000`). -/
def ppcN4Pin : PpcN4Pin :=
  { jsonPath :=
      "research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json"
    jsonSha256 :=
      "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
    yosysVersion := "0.71+164"
    yosysSha1 := "9e75a4385"
    cells := 18
    muxCells := 7
    orCells := 3
    reduceOrCells := 2
    logicAndCells := 2
    xorCells := 1
    adffCells := 1
    andCells := 1
    logicNotCells := 1
    adffCellNames := ["$procdff$71"]
    maskCell := "$procdff$71"
    maskCellType := "$adff"
    maskWidth := 4
    maskArstValue := "0000"
    maskArstPolarity := 0
    maskClkPolarity := 1
    maskArstPort := "rst_ni"
    maskClkPort := "clk_i"
    maskArstNet := 3
    maskClkNet := 2
    maskDNet := [64, 65, 66, 67]
    maskQNet := [68, 69, 70, 71] }

/-- Kernel-checked binding of the pinned JSON SHA, 18-cell census, and sole
`$adff` mask cell parameters/connections used by the shadow. -/
theorem ppcN4_pin_binding :
    ppcN4Pin.jsonPath =
      "research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json" ∧
    ppcN4Pin.jsonSha256 =
      "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c" ∧
    ppcN4Pin.yosysVersion = "0.71+164" ∧
    ppcN4Pin.yosysSha1 = "9e75a4385" ∧
    ppcN4Pin.cells = 18 ∧
    ppcN4Pin.muxCells = 7 ∧ ppcN4Pin.orCells = 3 ∧
    ppcN4Pin.reduceOrCells = 2 ∧ ppcN4Pin.logicAndCells = 2 ∧
    ppcN4Pin.xorCells = 1 ∧ ppcN4Pin.adffCells = 1 ∧
    ppcN4Pin.andCells = 1 ∧ ppcN4Pin.logicNotCells = 1 ∧
    ppcN4Pin.adffCellNames = ["$procdff$71"] ∧
    ppcN4Pin.maskCell = "$procdff$71" ∧
    ppcN4Pin.maskCellType = "$adff" ∧
    ppcN4Pin.maskWidth = 4 ∧
    ppcN4Pin.maskArstValue = "0000" ∧
    ppcN4Pin.maskArstPolarity = 0 ∧
    ppcN4Pin.maskClkPolarity = 1 ∧
    ppcN4Pin.maskArstPort = "rst_ni" ∧
    ppcN4Pin.maskClkPort = "clk_i" ∧
    ppcN4Pin.maskArstNet = 3 ∧
    ppcN4Pin.maskClkNet = 2 ∧
    ppcN4Pin.maskDNet = [64, 65, 66, 67] ∧
    ppcN4Pin.maskQNet = [68, 69, 70, 71] := by
  sorry

/-! ## Four-state shadow layer (new module only) -/

/-- Four-state XOR built from frozen `and4`/`or4`/`not4`. -/
def ppcXor4 (a b : FourState) : FourState :=
  or4 (and4 a (not4 b)) (and4 (not4 a) b)

/-- Four-state OR of a 4-lane vector. -/
def ppcOrAll (f : Fin 4 → FourState) : FourState :=
  or4 (or4 (f 0) (f 1)) (or4 (f 2) (f 3))

/-- Prefix OR of a 4-lane vector: `p[i] = OR_{j <= i} f[j]`. -/
def ppcPrefixOr (f : Fin 4 → FourState) (i : Fin 4) : FourState :=
  if i.val = 0 then f 0
  else if i.val = 1 then or4 (f 0) (f 1)
  else if i.val = 2 then or4 (or4 (f 0) (f 1)) (f 2)
  else or4 (or4 (or4 (f 0) (f 1)) (f 2)) (f 3)

/-- Left shift by one with zero fill: `[0, p0, p1, p2]`. -/
def ppcShiftLeftX (p : Fin 4 → FourState) : Fin 4 → FourState :=
  fun i =>
    if i.val = 0 then .zero
    else if i.val = 1 then p 0
    else if i.val = 2 then p 1
    else p 2

/-- Embed a two-state control bit as a known four-state value. -/
def ppcBool4 (b : Bool) : FourState := if b then .one else .zero

/-- Pinned `$adff` ARST value encoded as known four-state lanes:
`$procdff$71` has `ARST_VALUE = 0000`. -/
def ppcN4MaskArst : Fin 4 → FourState := fun _ => .zero

/-- Four-state shadow state of the pinned 18-cell `prim_arbiter_ppc` image:
the sole register is the 4-bit rotating mask `$procdff$71` (`$adff`). -/
structure PpcXShadowState where
  mask : Fin 4 → FourState

/-- Four-state analogue of `arbReq`: masked request with zero-mask fallback,
using frozen `and4`/`not4`/`mux4`. -/
def ppcArbReqX (s : PpcXShadowState) (req : Fin 4 → FourState) :
    Fin 4 → FourState :=
  let masked : Fin 4 → FourState := fun i => and4 (s.mask i) (req i)
  let zeroCond : FourState := not4 (ppcOrAll masked)
  fun i => mux4 zeroCond (req i) (masked i)

/-- Four-state analogue of `maskNext` before the asynchronous reset: on
acceptance the prefix-OR word shifts left; under backpressure with a present
request the prefix-OR word is taken; with no request the mask is held. -/
def ppcMaskNextX (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  let p := ppcPrefixOr (ppcArbReqX s req)
  let v := ppcOrAll req
  let shift := ppcShiftLeftX p
  fun i =>
    mux4 (and4 v ready) (shift i)
      (mux4 (and4 v (not4 ready)) (p i) (s.mask i))

/-- Full clock-edge four-state shadow transition of the pinned image.

* `rst_n = .zero` (active-low asserted): every mask lane is set to the pinned
  `$adff` `ARST_VALUE = 0000` (known `.zero`).
* `rst_n = .one` (deasserted): the full deasserted four-state mask update
  `ppcMaskNextX` computed with frozen `and4`/`or4`/`not4`/`mux4`.
* `rst_n = .x` or `.z`: an explicit conservative all-`.x` branch, never
  silently treated as asserted or deasserted. -/
def ppcXStep (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState) : PpcXShadowState :=
  if rst_n = .zero then
    { mask := ppcN4MaskArst }
  else if rst_n = .one then
    { mask := ppcMaskNextX s req ready }
  else
    { mask := fun _ => .x }

/-- Four-state leading-one `winner` word: `p XOR (p << 1)` with zero-fill. -/
def ppcWinnerX (s : PpcXShadowState) (req : Fin 4 → FourState) :
    Fin 4 → FourState :=
  let p := ppcPrefixOr (ppcArbReqX s req)
  fun i =>
    if i.val = 0 then p 0
    else if i.val = 1 then ppcXor4 (p 1) (p 0)
    else if i.val = 2 then ppcXor4 (p 2) (p 1)
    else ppcXor4 (p 3) (p 2)

/-- Four-state 2-bit leading-one index (bit 0 = LSB), priority 3 > 2 > 1 > 0. -/
def ppcIndexX (s : PpcXShadowState) (req : Fin 4 → FourState) :
    Fin 2 → FourState :=
  let w := ppcWinnerX s req
  fun k =>
    if k.val = 0 then or4 (w 3) (and4 (not4 (w 2)) (w 1))
    else or4 (w 3) (w 2)

/-- Four-state grant fan-out: ready-gated `winner`. -/
def ppcGntX (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  fun i => mux4 ready (ppcWinnerX s req i) .zero

/-- Four-state combinational observable record of the pinned image. -/
structure PpcOutX where
  gnt : Fin 4 → FourState
  idx : Fin 2 → FourState
  valid : FourState
  data : Fin 32 → FourState

/-- Full four-state combinational output of the pinned image. -/
def ppcOutX (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : PpcOutX :=
  { gnt := ppcGntX s req ready
    idx := ppcIndexX s req
    valid := ppcOrAll req
    data := fun _ => .one }

/-- Canonical known embedding of a generated two-state `GState` into the
four-state shadow. -/
def ppcXShadowOfGState (g : Gen.PrimArbiterPpcN4.GState) :
    PpcXShadowState :=
  { mask := fun i => ppcBool4 (g.mask.getLsbD i.val) }

/-- Known-bit predicate on shadow states: every mask lane is `.zero` or
`.one`. -/
def ppcXShadowKnown (s : PpcXShadowState) : Prop :=
  ∀ i : Fin 4, s.mask i = .zero ∨ s.mask i = .one

/-- Known-bit predicate on four-state request vectors. -/
def ppcReqKnown (req : Fin 4 → FourState) : Prop :=
  ∀ i : Fin 4, req i = .zero ∨ req i = .one

/-- Known-bit predicate on the four-state ready port. -/
def ppcReadyKnown (ready : FourState) : Prop :=
  ready = .zero ∨ ready = .one

/-- One-bit decode of a four-state value (only meaningful under the Known
predicates; `.x`/`.z` map to `0` as a total default). -/
def ppcXBitNat (v : FourState) : Nat := if v = .one then 1 else 0

/-- Total decode of a four-lane four-state vector to `BitVec 4` (lane 0 = LSB). -/
def ppcXVec4ToBitVec4 (v : Fin 4 → FourState) : BitVec 4 :=
  BitVec.ofNat 4
    (ppcXBitNat (v 0) + 2 * ppcXBitNat (v 1) +
      4 * ppcXBitNat (v 2) + 8 * ppcXBitNat (v 3))

/-- Total decode of a two-lane four-state vector to `BitVec 2` (lane 0 = LSB). -/
def ppcXVec2ToBitVec2 (v : Fin 2 → FourState) : BitVec 2 :=
  BitVec.ofNat 2 (ppcXBitNat (v 0) + 2 * ppcXBitNat (v 1))

/-- Total decode of a 32-lane four-state word to `BitVec 32` (lane 0 = LSB). -/
def ppcXVec32ToBitVec32 (v : Fin 32 → FourState) : BitVec 32 :=
  BitVec.ofNat 32
    ((Finset.univ : Finset (Fin 32)).sum
      (fun i => ppcXBitNat (v i) * 2 ^ i.val))

/-- Total decode of a four-state request vector to `BitVec 4`. -/
def ppcXReqToBitVec4 (req : Fin 4 → FourState) : BitVec 4 :=
  ppcXVec4ToBitVec4 req

/-- Total decode of a four-state shadow state to the generated two-state
state. -/
def ppcXShadowToGState (s : PpcXShadowState) :
    Gen.PrimArbiterPpcN4.GState :=
  { mask := ppcXVec4ToBitVec4 s.mask }

/-- Total decode of a four-state output record to the generated `PpcOut`. -/
def ppcOutXToGOut (o : PpcOutX) : Gen.PrimArbiterPpcN4.PpcOut :=
  { gnt := ppcXVec4ToBitVec4 o.gnt
    idx := ppcXVec2ToBitVec2 o.idx
    valid := o.valid = .one
    data := ppcXVec32ToBitVec32 o.data }

/-! ## Frozen target signatures (G2 gate) -/

/-- **Reset-branch leaf (Stage 0 probe first lemma, NOT headline).** Asserted
active-low reset clears every mask lane to the pinned known-zero `ARST_VALUE`,
while deasserted reset yields `ppcMaskNextX`. -/
theorem primArbPpcXShadow_reset_clears_mask_x
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState) :
    (∀ i, (ppcXStep s .zero req ready).mask i = .zero) ∧
      (∀ i, (ppcXStep s .one req ready).mask i =
        ppcMaskNextX s req ready i) := by
  sorry

/-- **Unknown-reset semantics leaf.** The reset port values `.x`/`.z` are
explicitly modelled by the conservative all-`.x` branch, never silently
treated as asserted or deasserted. -/
theorem primArbPpcXShadow_unknown_reset_all_x
    (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState)
    (hunk : ¬ (rst_n = .zero ∨ rst_n = .one)) :
    (ppcXStep s rst_n req ready).mask =
      (fun _ : Fin 4 => .x) := by
  sorry

/-- **Exact backpressure branch.** With a present request (`ppcOrAll req =
.one`) and `ready = .zero`, `ppcMaskNextX` returns the prefix-OR word `p`
(not the old mask in general). -/
theorem primArbPpcXShadow_maskNext_backpressure_branch
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hv : ppcOrAll req = .one) (hready : ready = .zero) :
    ∀ i : Fin 4, ppcMaskNextX s req ready i =
      ppcPrefixOr (ppcArbReqX s req) i := by
  sorry

/-- **Exact acceptance branch.** With a present request and `ready = .one`,
`ppcMaskNextX` returns the left-shifted prefix-OR word with zero fill. -/
theorem primArbPpcXShadow_maskNext_accept_branch
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hv : ppcOrAll req = .one) (hready : ready = .one) :
    ∀ i : Fin 4, ppcMaskNextX s req ready i =
      ppcShiftLeftX (ppcPrefixOr (ppcArbReqX s req)) i := by
  sorry

/-- **Exact idle branch.** With no request (`ppcOrAll req = .zero`),
`ppcMaskNextX` holds the previous mask regardless of ready. -/
theorem primArbPpcXShadow_maskNext_idle_branch
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hv : ppcOrAll req = .zero) :
    ∀ i : Fin 4, ppcMaskNextX s req ready i = s.mask i := by
  sorry

/-- **Stage 0 probe vacuity witness.** An all-X mask with an all-one request
clears to known zero under asserted reset, and under deasserted reset with
backpressure (`ready = .zero`) lane 0 keeps `.x`. -/
theorem primArbPpcXShadow_reset_witness :
    let s : PpcXShadowState := { mask := fun _ => .x }
    let req : Fin 4 → FourState := fun _ => .one
    (∀ i, (ppcXStep s .zero req .one).mask i = .zero) ∧
      (ppcXStep s .one req .zero).mask 0 = .x := by
  sorry

/-- **Backpressure non-preservation witness.** Arbitrary backpressure does
NOT preserve mask X lanes: with `mask = [0, X, 0, 0]`, `req = [1, 0, 0, 0]`,
`ready = .zero`, the next mask is all `.one`. This is a frozen counterexample
to any blanket backpressure-preserves-X claim. -/
theorem primArbPpcXShadow_backpressure_counterexample :
    let s : PpcXShadowState :=
      { mask := fun i => if i.val = 1 then .x else .zero }
    let req : Fin 4 → FourState :=
      fun i => if i.val = 0 then .one else .zero
    s.mask 1 = .x ∧
      (∀ i : Fin 4, ppcMaskNextX s req .zero i = .one) := by
  sorry

/-- **Known-state `maskNext` compatibility leaf.** On known mask/req/ready
inputs, the four-state `ppcMaskNextX` decodes exactly to the frozen generated
two-state `Gen.PrimArbiterPpcN4.maskNext`. -/
theorem primArbPpcXShadow_known_maskNext_compatible
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hknown : ppcXShadowKnown s) (hreq : ppcReqKnown req)
    (hready : ppcReadyKnown ready) :
    ppcXVec4ToBitVec4 (ppcMaskNextX s req ready) =
      Gen.PrimArbiterPpcN4.maskNext (ppcXShadowToGState s)
        (ppcXReqToBitVec4 req) (ready = .one) := by
  sorry

/-- **Known-state combinational output compatibility leaf.** On known
mask/req/ready inputs, the four-state grant/index/valid/data output decodes
exactly to the frozen generated `Gen.PrimArbiterPpcN4.out`. -/
theorem primArbPpcXShadow_known_out_compatible
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hknown : ppcXShadowKnown s) (hreq : ppcReqKnown req)
    (hready : ppcReadyKnown ready) :
    ppcOutXToGOut (ppcOutX s req ready) =
      Gen.PrimArbiterPpcN4.out (ppcXShadowToGState s)
        (ppcXReqToBitVec4 req) (ready = .one) := by
  sorry

/-- **Backpressure grant-zero leaf.** With `ready = .zero`, every grant lane
is `.zero` regardless of mask/request X values. -/
theorem primArbPpcXShadow_backpressure_gnt_zero
    (s : PpcXShadowState) (req : Fin 4 → FourState) (i : Fin 4) :
    ppcGntX s req .zero i = .zero := by
  sorry

/-- **Grant X fan-out witness.** With an all-X mask, all-one request and
`ready = .one`, every grant lane is `.x`. -/
theorem primArbPpcXShadow_fanout_x_witness :
    let s : PpcXShadowState := { mask := fun _ => .x }
    let req : Fin 4 → FourState := fun _ => .one
    ∀ i : Fin 4, ppcGntX s req .one i = .x := by
  sorry

/-- **Headline (known-state abstraction compatibility).** For every known
four-state shadow state, known four-state request/ready ports, and known reset
port value (`.zero` asserted or `.one` deasserted), the full four-state shadow
step decodes exactly to the frozen generated two-state step
`Gen.PrimArbiterPpcN4.step` on the decoded state:
`toG (ppcXStep s rst_n req ready) = step (toG s) (rst_n = .one) (reqG) (ready = .one)`. -/
theorem primArbPpcXShadow_known_step_compatible
    (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState)
    (hknown : ppcXShadowKnown s) (hreq : ppcReqKnown req)
    (hready : ppcReadyKnown ready)
    (hrst : rst_n = .zero ∨ rst_n = .one) :
    ppcXShadowToGState (ppcXStep s rst_n req ready) =
      Gen.PrimArbiterPpcN4.step (ppcXShadowToGState s) (rst_n = .one)
        (ppcXReqToBitVec4 req) (ready = .one) := by
  sorry

/-- **Non-vacuity / witness theorem.** (a) There is a concrete all-X mask
state whose asserted reset clears all lanes to `.zero` and whose deasserted
backpressure step preserves `.x` at lane 0; (b) there is a concrete all-known
shadow state, request and ready whose reset and deasserted steps stay
all-known and whose backpressure grant is all `.zero`. -/
theorem primArbPpcXShadow_nonvacuous :
    (∃ (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState),
      (∀ i : Fin 4, s.mask i = .x) ∧
      (∀ i : Fin 4, (ppcXStep s .zero req ready).mask i = .zero) ∧
      (ppcXStep s .one req ready).mask 0 = .x) ∧
    (∃ (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState),
      ppcXShadowKnown s ∧ ppcReqKnown req ∧ ppcReadyKnown ready ∧
      ppcXShadowKnown (ppcXStep s .zero req ready) ∧
      ppcXShadowKnown (ppcXStep s .one req ready) ∧
      ∀ i : Fin 4, ppcGntX s req .zero i = .zero) := by
  sorry

end SilicaMine.Spec.Skeleton
