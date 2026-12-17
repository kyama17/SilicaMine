# Blueprint — `prim-arbiter-ppc-xshadow` (issue #116, pinned Yosys `prim_arbiter_ppc` × four-state X: mask `$adff` reset clear / backpressure boundary)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #50/#52/#66 + #70; no
mathematical novelty claimed. The frozen signatures in
`research/tasks/prim-arbiter-ppc-xshadow/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 (`sorry` warnings only; no proof term is frozen at
Stage 2). New additive module (Stage 3):
`SilicaMine/Spec/PrimArbiterPpcXShadow.lean`.

## Public claim

On the **already-checked-in** Yosys 0.71 adapted OpenTitan
`prim_arbiter_ppc` image at `N = 4`, `DW = 32`, `EnDataPort = 0` (18 cells;
JSON `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json`,
SHA-256 `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`),
define in a new module only a four-state shadow of the **sole mask `$adff`
carrier** `$procdff$71` and prove:

1. its pinned parameters and 18-cell census are kernel-bound (`WIDTH = 4`,
   `ARST_VALUE = 0000`, active-low `ARST_POLARITY = 0`, `CLK_POLARITY = 1`,
   ARST net 3 `rst_ni`, CLK net 2 `clk_i`, D `[64,65,66,67]`, Q `[68,69,70,71]`);
2. asserted active-low reset (`.zero`) clears every mask lane to the pinned
   known-zero ARST value;
3. the **full deasserted four-state mask update** (zero-mask fallback `arbReq`
   with frozen `and4`/`not4`/`mux4`, prefix OR, shift/hold nested `mux4`) is
   defined, with exact accept/backpressure/idle branch formulas, the Stage 0
   all-X/backpressure witness, and an explicit counterexample to any blanket
   backpressure-preserves-X claim;
4. unknown reset-port values `.x`/`.z` take an explicit conservative all-`.x`
   branch and are never silently treated as asserted or deasserted;
5. on every **known** shadow state/request/ready and known reset port
   (`.zero`/`.one`), decoding after the four-state shadow step equals the frozen
   generated two-state step `Gen.PrimArbiterPpcN4.step` (and `maskNext`);
6. the additive combinational grant fan-out shadow (`PpcOutX`/`ppcGntX`)
   decodes exactly to `Gen.PrimArbiterPpcN4.out` on known states, has
   `ready = .zero` ⇒ all grant lanes `.zero`, and has the all-X fan-out witness.

The headline theorem is the known-state abstraction compatibility
`primArbPpcXShadow_known_step_compatible`; the reset one-step lemma
`primArbPpcXShadow_reset_clears_mask_x` from the Stage 0 probe is retained as a
leaf, not the headline. There is no full Verilog X/Z semantics and no new
mathematical theorem.

## Frozen substrate and pin binding

New module `SilicaMine/Spec/PrimArbiterPpcXShadow.lean` imports
`SilicaMine.Spec.XFreeRefinement` (frozen `FourState`, `and4`, `or4`, `not4`,
`mux4`) and `SilicaMine.Spec.Gen.PrimArbiterPpcN4` (frozen generated `GState` /
`PpcOut` / `arbReq` / `ppcOut` / `winner` / `index` / `maskNext` / `step` / `out`
/ `init`). It never edits any existing file. All frozen-file SHA-256 values
(measured 2026-12-18) are in `contract.json` `definitions_frozen`.

| Pin | Value |
| --- | --- |
| JSON | `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json` |
| JSON SHA-256 | `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c` |
| Yosys | `0.71+164`, git sha1 `9e75a4385` |
| Cells | 18 (`$mux 7`, `$or 3`, `$reduce_or 2`, `$logic_and 2`, `$xor 1`, `$adff 1`, `$and 1`, `$logic_not 1`) |
| Sole register | `$procdff$71`, `$adff`, WIDTH=4, ARST_VALUE=`0000`, ARST_POLARITY=0, CLK_POLARITY=1 |
| Connections | ARST=[3] `rst_ni`, CLK=[2] `clk_i`, D=[64,65,66,67], Q=[68,69,70,71] |
| `Gen.PrimArbiterPpcN4` reset branch | `{ mask := 0 }` (ARST_VALUE = 0000) |

## Reusable API inputs (L0, frozen — nothing here is re-proved)

- Value layer: `FourState = {zero, one, x, z}`, `alpha`, `isTrue`, `and4`,
  `or4`, `not4`, `mux4` — `XFreeRefinement.lean`.
- Generated two-state model: `GState = {mask : BitVec 4}`,
  `PpcOut = {gnt : BitVec 4, idx : BitVec 2, valid : Bool, data : BitVec 32}`,
  `arbReq`, `ppcOut`, `winner`, `index`, `maskNext`, `step`, `out`, `init` —
  `Gen/PrimArbiterPpcN4.lean`. Its `maskNext` is
  `if v && ready then [false,p0,p1,p2] else if v && !ready then p else s.mask`
  where `p = ppcOut s req`, `v = req != 0`; its `step` is
  `if rst_n then maskNext s req ready else 0`; its `out` gates `gnt` by `ready`.
- Link half (#50/#52/#66): `SilicaMine/Spec/YosysPrimArbiterPpc.lean`
  (`primArbiterPpc_first`, `primArbiterPpc_reset`,
  `primArbiterPpc_backpressure_lock` etc. stay untouched).
- Distinct frozen targets: `YosysNetlistXShadow.lean` (#70 Yosys 0.33
  `skid_buffer` only) and `XBusArbiter.lean` (#95 abstract generic-N bus
  arbiter FSM) stay untouched.

## New definitions (L1, new module only, frozen at G1)

```lean
abbrev PpcCellId := String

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

def ppcN4Pin : PpcN4Pin
-- exact measured values from the table above

def ppcXor4 (a b : FourState) : FourState :=
  or4 (and4 a (not4 b)) (and4 (not4 a) b)
def ppcOrAll (f : Fin 4 → FourState) : FourState :=
  or4 (or4 (f 0) (f 1)) (or4 (f 2) (f 3))
def ppcPrefixOr (f : Fin 4 → FourState) (i : Fin 4) : FourState := ...
def ppcShiftLeftX (p : Fin 4 → FourState) : Fin 4 → FourState := ... -- [0,p0,p1,p2]
def ppcBool4 (b : Bool) : FourState := if b then .one else .zero
def ppcN4MaskArst : Fin 4 → FourState := fun _ => .zero

structure PpcXShadowState where
  mask : Fin 4 → FourState

def ppcArbReqX (s : PpcXShadowState) (req : Fin 4 → FourState) :
    Fin 4 → FourState :=
  let masked := fun i => and4 (s.mask i) (req i)
  let zeroCond := not4 (ppcOrAll masked)
  fun i => mux4 zeroCond (req i) (masked i)

def ppcMaskNextX (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  let p := ppcPrefixOr (ppcArbReqX s req)
  let v := ppcOrAll req
  let shift := ppcShiftLeftX p
  fun i =>
    mux4 (and4 v ready) (shift i)
      (mux4 (and4 v (not4 ready)) (p i) (s.mask i))

def ppcXStep (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState) : PpcXShadowState :=
-- if rst_n = .zero:  mask := ppcN4MaskArst (pinned ARST 0000)
-- else if rst_n = .one: mask := ppcMaskNextX s req ready
-- else (.x or .z): mask := fun _ => .x  (explicit conservative branch)

def ppcWinnerX / ppcIndexX / ppcGntX / structure PpcOutX / ppcOutX
-- additive combinational output shadow; gnt = mux4 ready winner .zero,
-- valid = ppcOrAll req, data = all .one, idx = four-state leading-one index

def ppcXShadowOfGState (g : Gen.PrimArbiterPpcN4.GState) : PpcXShadowState
def ppcXShadowKnown (s : PpcXShadowState) : Prop
def ppcReqKnown (req : Fin 4 → FourState) : Prop
def ppcReadyKnown (ready : FourState) : Prop
def ppcXBitNat / ppcXVec4ToBitVec4 / ppcXVec2ToBitVec2 / ppcXVec32ToBitVec32
def ppcXReqToBitVec4 / ppcXShadowToGState / ppcOutXToGOut
-- lane 0 = LSB; total decode with .x/.z mapped to 0 by default
```

### Reset-port `.x`/`.z` semantics (explicit, not silently weakened)

The reset port is four-state. `.zero` is asserted active-low reset and sets
all mask lanes to pinned `ARST_VALUE = 0000` (known `.zero`). `.one` is
deasserted and uses the full four-state mask update. Any other value (`.x` or
`.z`) enters the explicit conservative all-`.x` branch
(`primArbPpcXShadow_unknown_reset_all_x`). The Stage 0 `mux4 rst_n next .zero`
merge is explicitly abandoned because it is non-conservative (549 all-zero /
219 all-`.x` over 768 known cases); the compatibility theorem restricts the
port to `rst_n = .zero ∨ rst_n = .one`; no theorem identifies `.x`/`.z` with
`.one` or `.zero`.

### Backpressure boundary (exact branches, no blanket X preservation)

`ppcMaskNextX` is frozen as the exact nested `mux4` formula, and three exact
branch lemmas are frozen:

- `ppcOrAll req = .one`, `ready = .zero` ⇒ `ppcPrefixOr (ppcArbReqX s req)`
  (prefix-OR word p, **not** old mask in general);
- `ppcOrAll req = .one`, `ready = .one` ⇒ shifted prefix-OR word
  `[.zero, p0, p1, p2]`;
- `ppcOrAll req = .zero` ⇒ old mask `s.mask` regardless of ready.

The Stage 0 special witness (all-X mask, all-one req, `ready = .zero` keeps
lane 0 `.x`) is retained. The false general claim is refuted by a frozen
counterexample: `mask = [0, X, 0, 0]`, `req = [1, 0, 0, 0]`, `ready = .zero`
yields next mask all `.one`.

### Why this is not a bare abstract `mux4` reset re-application

1. The reset branch is tied to the pinned sole 4-bit `$adff` `$procdff$71`
   (`WIDTH=4`, `ARST_VALUE=0000`, `ARST_POLARITY=0`, `CLK_POLARITY=1`) and the
   measured 18-cell census (`ppcN4Pin`, `ppcN4_pin_binding`).
2. The deasserted branch is a full four-state transition over the pinned
   image's combinational mask cone (zero-mask fallback arbReq, prefix OR,
   shift/backpressure/idle branches, grant fan-out), built from frozen
   `and4`/`or4`/`not4`/`mux4`, with exact branch formulas and a counterexample.
3. The headline proves abstraction compatibility with the existing generated
   model `Gen.PrimArbiterPpcN4.step`/`maskNext` over both known reset branches
   on all known states, not an isolated shadow relation; a second compatibility
   leaf covers `Gen.PrimArbiterPpcN4.out`.
4. The unknown reset branch is explicit and conservative; the contract carries
   real vacuity witnesses and mutants targeting distinct branches/fan-out.

## Lemma DAG (leaf first)

```
  L0  FourState / and4 / or4 / not4 / mux4 /
      Gen.PrimArbiterPpcN4.GState / PpcOut / arbReq / ppcOut / winner /
      index / maskNext / step / out / init                  (FROZEN, untouched)
       |
  L1  PpcN4Pin / ppcN4Pin / PpcXShadowState / ppcN4MaskArst /
      ppcArbReqX / ppcPrefixOr / ppcMaskNextX / ppcXStep /
      ppcWinnerX / ppcIndexX / ppcGntX / PpcOutX / ppcOutX /
      ppcXShadowOfGState / ppcXShadowKnown / ppcReqKnown /
      ppcReadyKnown / ppcXShadowToGState / ppcOutXToGOut   (new module only)
       |
  +----+----------------+----------------+----------------+----------------+
  |                     |                |                |                |
  L2 ppcN4_pin_binding  L2' reset leaf   L2'' unknown     L2''' exact      L2'''' Stage 0
      (pinned SHA/18    reset_clears_    reset_all_x      branch +         reset_witness
      cells/$adff       mask_x           (all .x)         counterexample   (clear +
      ARST/polarity)    (first lemma,                     (backpressure /  bp lane0 .x)
                         leaf)                            accept / idle)   counterexample
       |                     |                |                |                |
       +---------------------+----------------+----------------+----------------+
                                      |
  +-----------------------------------+----------------------------------------+
  |                                   |                                        |
  L3 known maskNext compatibility     L3' known out compatibility              L3'' gnt zero & X fan-out
     primArbPpcXShadow_known_            primArbPpcXShadow_known_out_             primArbPpcXShadow_
     maskNext_compatible                 compatible                               backpressure_gnt_zero
                                                                                 primArbPpcXShadow_
                                                                                 fanout_x_witness
  |                                   |                                        |
  +-----------------------------------+----------------------------------------+
                                      |
  L4 embedding/decode round-trip helpers (Stage 3 helper)       L4' non-vacuity witness
     toG(ofG g)=g, ofG(toG s)=s on Known s,                       primArbPpcXShadow_nonvacuous
     known mux4/and4/or4/not4/ppcXor4/ppcPrefixOr reduction
       |
  L5  HEADLINE: primArbPpcXShadow_known_step_compatible
      (known shadow + known req/ready + known rst_n => decode(ppcXStep) =
       Gen.PrimArbiterPpcN4.step)
       |
       +-----------------------------+----------------------------------+
                                     |
                F  (falsifier decision node)
                                     |
         L6  audit: vacuity / mutants (>=3 + independent) /
             stdlib crosscheck / exhaustive cone / axioms
                                     |
         L7  G5 integration + registry/index/claims/paper if any
```

### L2 — pinned binding and reset/witness leaves

```lean
theorem ppcN4_pin_binding :
    ppcN4Pin.jsonPath = "research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json" ∧
    ppcN4Pin.jsonSha256 = "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c" ∧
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
    ppcN4Pin.maskQNet = [68, 69, 70, 71]

theorem primArbPpcXShadow_reset_clears_mask_x
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState) :
    (∀ i, (ppcXStep s .zero req ready).mask i = .zero) ∧
      (∀ i, (ppcXStep s .one req ready).mask i =
        ppcMaskNextX s req ready i)

theorem primArbPpcXShadow_unknown_reset_all_x
    (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState)
    (hunk : ¬ (rst_n = .zero ∨ rst_n = .one)) :
    (ppcXStep s rst_n req ready).mask =
      (fun _ : Fin 4 => .x)

theorem primArbPpcXShadow_maskNext_backpressure_branch
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hv : ppcOrAll req = .one) (hready : ready = .zero) :
    ∀ i : Fin 4, ppcMaskNextX s req ready i =
      ppcPrefixOr (ppcArbReqX s req) i

theorem primArbPpcXShadow_maskNext_accept_branch
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hv : ppcOrAll req = .one) (hready : ready = .one) :
    ∀ i : Fin 4, ppcMaskNextX s req ready i =
      ppcShiftLeftX (ppcPrefixOr (ppcArbReqX s req)) i

theorem primArbPpcXShadow_maskNext_idle_branch
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hv : ppcOrAll req = .zero) :
    ∀ i : Fin 4, ppcMaskNextX s req ready i = s.mask i

theorem primArbPpcXShadow_reset_witness :
    let s : PpcXShadowState := { mask := fun _ => .x }
    let req : Fin 4 → FourState := fun _ => .one
    (∀ i, (ppcXStep s .zero req .one).mask i = .zero) ∧
      (ppcXStep s .one req .zero).mask 0 = .x

theorem primArbPpcXShadow_backpressure_counterexample :
    let s : PpcXShadowState :=
      { mask := fun i => if i.val = 1 then .x else .zero }
    let req : Fin 4 → FourState :=
      fun i => if i.val = 0 then .one else .zero
    s.mask 1 = .x ∧
      (∀ i : Fin 4, ppcMaskNextX s req .zero i = .one)
```

The first lemma is the Stage 0 probe statement and stays a leaf; its proof is
a reset-branch unfold, so it cannot carry the task alone. The binding theorem
freezes the measured JSON parameters in kernel form. The branch lemmas and
counterexample freeze the exact backpressure behavior without over-claiming.

### L3 — known-state compatibility and grant fan-out leaves

```lean
theorem primArbPpcXShadow_known_maskNext_compatible
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hknown : ppcXShadowKnown s) (hreq : ppcReqKnown req)
    (hready : ppcReadyKnown ready) :
    ppcXVec4ToBitVec4 (ppcMaskNextX s req ready) =
      Gen.PrimArbiterPpcN4.maskNext (ppcXShadowToGState s)
        (ppcXReqToBitVec4 req) (ready = .one)

theorem primArbPpcXShadow_known_out_compatible
    (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState)
    (hknown : ppcXShadowKnown s) (hreq : ppcReqKnown req)
    (hready : ppcReadyKnown ready) :
    ppcOutXToGOut (ppcOutX s req ready) =
      Gen.PrimArbiterPpcN4.out (ppcXShadowToGState s)
        (ppcXReqToBitVec4 req) (ready = .one)

theorem primArbPpcXShadow_backpressure_gnt_zero
    (s : PpcXShadowState) (req : Fin 4 → FourState) (i : Fin 4) :
    ppcGntX s req .zero i = .zero

theorem primArbPpcXShadow_fanout_x_witness :
    let s : PpcXShadowState := { mask := fun _ => .x }
    let req : Fin 4 → FourState := fun _ => .one
    ∀ i : Fin 4, ppcGntX s req .one i = .x
```

These leaves exercise genuinely different behaviors: known-state `maskNext`
decode, grant/index/valid/data output compatibility with `Gen.out`, ready-zero
grant gating independent of mask/req X, and X fan-out from an all-X mask.

### L4 — known-state decode/round-trip helpers and non-vacuity

Stage 3 helper lemmas (not part of the frozen theorem list, needed for the
headline proof): `toG (ofG g) = g` (bit-decode round-trip for mask),
`ofG (toG s) = s` under `ppcXShadowKnown s`, and known-state
`mux4`/`and4`/`or4`/`not4`/`ppcXor4`/`ppcPrefixOr` reductions to two-state
`Gen.PrimArbiterPpcN4` operations. On known `req`/`ready`, `ppcOrAll` matches
`req != 0`, `ppcArbReqX` matches `arbReq`, `ppcPrefixOr` matches `ppcOut`,
`ppcMaskNextX` matches `maskNext`, `ppcWinnerX` matches `winner`,
`ppcIndexX` matches `index`, and `ppcGntX`/`ppcOutX` match `out`.

```lean
theorem primArbPpcXShadow_nonvacuous :
    (∃ (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState),
      (∀ i : Fin 4, s.mask i = .x) ∧
      (∀ i : Fin 4, (ppcXStep s .zero req ready).mask i = .zero) ∧
      (ppcXStep s .one req ready).mask 0 = .x) ∧
    (∃ (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState),
      ppcXShadowKnown s ∧ ppcReqKnown req ∧ ppcReadyKnown ready ∧
      ppcXShadowKnown (ppcXStep s .zero req ready) ∧
      ppcXShadowKnown (ppcXStep s .one req ready) ∧
      ∀ i : Fin 4, ppcGntX s req .zero i = .zero)
```

### L5 — headline known-state abstraction compatibility

```lean
theorem primArbPpcXShadow_known_step_compatible
    (s : PpcXShadowState) (rst_n : FourState)
    (req : Fin 4 → FourState) (ready : FourState)
    (hknown : ppcXShadowKnown s) (hreq : ppcReqKnown req)
    (hready : ppcReadyKnown ready)
    (hrst : rst_n = .zero ∨ rst_n = .one) :
    ppcXShadowToGState (ppcXStep s rst_n req ready) =
      Gen.PrimArbiterPpcN4.step (ppcXShadowToGState s) (rst_n = .one)
        (ppcXReqToBitVec4 req) (ready = .one)
```

This is the abstraction-compatibility theorem: on every known four-state
shadow state, known request/ready and known reset port, the four-state shadow
step decodes to the already-frozen generated two-state
`Gen.PrimArbiterPpcN4.step`. The reset-only first lemma cannot replace it.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/prim-arbiter-ppc-xshadow/sketches/Skeleton.lean`
  exit 0 under `set_option autoImplicit false` with only expected `sorry`
  warnings; contract lint clean; no production file edited at Stage 2.
- **G3**: `lake build SilicaMine.Spec.PrimArbiterPpcXShadow` exit 0; zero
  `sorry`/`admit`/custom axioms; only additive new module plus fixed anchors
  (`SilicaMine.lean` import line, `scripts/check_axioms.lean` `#print axioms`
  block at G5).
- **G4**: `audit/vacuity.lean` compiles with concrete reset/backpressure/
  counterexample/known/unknown-reset/grant witnesses; ≥3 implementer mutants
  killed plus ≥1 Stage 4 reviewer-authored `indep_*.lean`;
  `scripts/crosscheck/prim-arbiter-ppc-xshadow.py` (Python stdlib only)
  verifies the JSON SHA-256, 18-cell census, sole `$adff` cell parameters and
  connections, re-implements the four-state tables/shadow, checks reset clear,
  unknown reset all-X, exact branches/counterexample, grant zero/fan-out,
  exhaustive 4^9 cone matching and known-state `step`/`maskNext`/`out`
  compatibility, and sabotage runs; `Checker.finish()` emits
  `{"task_id": "prim-arbiter-ppc-xshadow", "pass": true}`; axioms within
  `[propext, Classical.choice, Quot.sound]`.
- **Faithfulness**: independent reverse translation must confirm the theorem
  statements mention the pinned image / `Gen.PrimArbiterPpcN4.step`/`maskNext`/
  `out` and are not arbitrary mask `xHold` re-applications (kills F1/F4).
- **G5**: `bash scripts/verify.sh` exit 0; ledger/index/claims/paper updates
  as appropriate without touching artifact-v1.6/Zenodo/alphaXiv metadata.

## Falsifier decision node (between L4/L5 and audit)

| Trigger | Decision |
| --- | --- |
| **F1** — reduces to arbitrary `Fin 4 → FourState` mask `xHold`; pinned cell/JSON content and compatibility disappear | **Kill** / demote to engineering note. |
| **F2** — known-state compatibility with `Gen.PrimArbiterPpcN4.step`/`maskNext` does not close | **Stop and report**; never freeze an isolated model. |
| **F3** — needs frozen-file edit, new pin/Yosys re-run, or full Verilog X/Z/multiple-driver/delay/scheduling semantics | **Stop and escalate** to Foreman/Geologist. |
| **F4** — reset clear trivial without pinned `$adff` ARST parameter content | **Kill**. |
| **F5** — `.x`/`.z` reset port silently weakened to known or deasserted semantics (or non-conservative `mux4`) | **Rework/kill**. |
| **F6** — arbitrary backpressure X preservation claimed, missing concrete vacuity witnesses, mutant kill failure, or crosscheck cannot verify pinned SHA/census/parameters/shadow/exhaustive cone | **Kill/fix**. |
| **F7** — live re-check finds a mechanized duplicate pinned-netlist four-state shadow | **Abort as DUPLICATE** and retract novelty claim. |
| None fires | Proceed L6 → L7. |

## Honest scope

One pinned 18-cell adapted OpenTitan `prim_arbiter_ppc` JSON image (`N = 4`,
`DW = 32`, `EnDataPort = 0`), a four-state shadow of its sole 4-bit mask
`$adff`, an additive combinational grant fan-out companion, and known-state
abstraction links to the already-frozen generated two-state model. No full
Verilog X semantics, no new pin/parser/emitter/Yosys run, no symbolic
parameters, no synthesis/timing/liveness claim, no arbitrary backpressure
X-preservation claim, no mathematical novelty (REFORMALIZATION /
artifact-library extension). No new arXiv/Zenodo version or external
publication without explicit user approval.
