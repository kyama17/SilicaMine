# Blueprint — `prim-fifo-d2-xshadow` (issue #115, pinned Yosys `prim_fifo_sync` × four-state X: storage `$dff` reset-preservation boundary)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #46 + #70; no
mathematical novelty claimed. The frozen signatures in
`research/tasks/prim-fifo-d2-xshadow/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 (`sorry` warnings only; no proof term is frozen at
Stage 2). New additive module (Stage 3):
`SilicaMine/Spec/PrimFifoXShadow.lean`.

## Public claim

On the **already-checked-in** Yosys 0.71 adapted OpenTitan
`prim_fifo_sync` image at `Depth = 2`, `Width = 8`, `Pass = 0`,
`Secure = 0`, `NeverClears = 0` (49 cells; JSON
`research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`, SHA-256
`7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`),
define in a new module only a four-state shadow of the **register carriers**
and prove:

1. the three pinned `$adff` cells (`$procdff$160` 2-bit wptr, ARST `00`,
   polarity `0`; `$procdff$155` 2-bit rptr, ARST `00`, polarity `0`;
   `$procdff$150` 1-bit `underRst`, ARST `1`, polarity `0`) take their ARST
   values on asserted active-low reset while an X in the reset-less 16-bit
   `$dff` storage cell `$procdff$143` is preserved;
2. the **full deasserted four-state transition** (not just the reset
   branch) computes four-state push/pop/pointer/storage updates with the
   frozen `and4`/`or4`/`not4`/`mux4` algebra, including known→`.x` taint
   from an unknown `underRst` control, storage hold when `inValid = false`,
   and storage-word overwrite on a non-full push;
3. on every **known** shadow state (all pointer/`underRst`/storage lanes
   `.zero` or `.one`) and every known reset port value (`.zero` asserted or
   `.one` deasserted), decoding after the four-state shadow step equals the
   frozen generated two-state step
   `Gen.PrimFifoD2.step (primFifoXShadowToGState s) (rst_n = .one) i`;
4. unknown reset-port values `.x`/`.z` take an explicit conservative all-`.x`
   branch and are never silently treated as asserted or deasserted.

The headline theorem is the known-state abstraction compatibility
`primFifoXShadow_known_step_compatible`; the reset one-step lemma
`primFifoXShadow_reset_keeps_storage_x` from the Stage 0 probe is retained
as a leaf, not the headline. There is no full Verilog X/Z semantics and no
new mathematical theorem.

## Frozen substrate and pin binding

New module `SilicaMine/Spec/PrimFifoXShadow.lean` imports
`SilicaMine.Spec.XFreeRefinement` (frozen `FourState`, `and4`, `or4`,
`not4`, `mux4`) and `SilicaMine.Spec.Gen.PrimFifoD2` (frozen generated
`GState` / `step` / `out` / `init`; transitively `FifoInput` from
`Protocol.SyncFifo`). It never edits any existing file. All frozen-file
SHA-256 values (measured 2026-12-18) are in `contract.json`
`definitions_frozen`.

| Pin | Value |
| --- | --- |
| JSON | `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` |
| JSON SHA-256 | `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6` |
| Yosys | `0.71+164`, git sha1 `9e75a4385`, oss-cad-suite 2026-12-01 |
| Cells | 49 (`$adff 3`, `$dff 1`, `$mux 11`, `$not 9`, `$and 7`, `$add 5`, `$eq 3`, `$sub 2`, `$mul 2`, `$neg 2`, `$shift 2`, `$shiftx 1`, `$or 1`) |
| wptr `$adff` | `"$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160"`, WIDTH=2, ARST_VALUE=`00`, ARST_POLARITY=0 |
| rptr `$adff` | `"$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155"`, WIDTH=2, ARST_VALUE=`00`, ARST_POLARITY=0 |
| `underRst` `$adff` | `"$procdff$150"`, WIDTH=1, ARST_VALUE=`1`, ARST_POLARITY=0 |
| storage `$dff` | `"$procdff$143"`, WIDTH=16, no ARST/reset parameter |
| `Gen.PrimFifoD2` reset branch | `{ wptr := 0, rptr := 0, underRst := true, mem := s.mem }` |

## Reusable API inputs (L0, frozen — nothing here is re-proved)

- Value layer: `FourState = {zero, one, x, z}`, `alpha`, `isTrue`, `and4`,
  `or4`, `not4`, `mux4` — `XFreeRefinement.lean`.
- Generated two-state model: `GState = {wptr : BitVec 2, rptr : BitVec 2,
  underRst : Bool, mem : Fin 2 → BitVec 8}`, `Gen.PrimFifoD2.step`, `.out`,
  `.init` — `Gen/PrimFifoD2.lean`. Its reset branch holds `mem`; its
  deasserted branch computes `push`/`pop` from pointer comparisons and
  `!underRst`, wraps pointers by `+1` mod 4, and updates
  `Function.update s.mem ⟨s.wptr.toNat % 2, _⟩ i.inData` when `push`.
- Link half (#46): `SilicaMine/Spec/YosysPrimFifo.lean` (reset branch
  `primFifo_reset` and `primFifo_one_step` stay untouched).
- Input ports: `FifoInput (BitVec 8)` from `Protocol.SyncFifo` with known
  `inValid : Bool`, `inData : BitVec 8`, `outReady : Bool` (the two-state
  sampled ports of the generated model; input-port four-state injection is a
  non-claim).

## New definitions (L1, new module only, frozen at G1)

```lean
abbrev PrimCellId := String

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

def primFifoD2Pin : PrimFifoPin
-- exact measured values from the table above

def primFifoXor4 (a b : FourState) : FourState :=
  or4 (and4 a (not4 b)) (and4 (not4 a) b)
def primFifoEq4 (a b : FourState) : FourState := not4 (primFifoXor4 a b)
def primFifoBool4 (b : Bool) : FourState := if b then .one else .zero
def primFifoFin2Bit4 (k : Fin 2) : FourState :=
  if k.val = 0 then .zero else .one
def primFifoInc2Vec (v : Fin 2 → FourState) : Fin 2 → FourState :=
  fun k => if k.val = 0 then not4 (v 0) else primFifoXor4 (v 1) (v 0)
def primFifoPlusTwoVec (v : Fin 2 → FourState) : Fin 2 → FourState :=
  fun k => if k.val = 0 then v 0 else not4 (v 1)
def primFifoEq2Vec (a b : Fin 2 → FourState) : FourState :=
  and4 (primFifoEq4 (a 0) (b 0)) (primFifoEq4 (a 1) (b 1))

def primFifoD2WptrArst : Fin 2 → FourState := fun _ => .zero
def primFifoD2RptrArst : Fin 2 → FourState := fun _ => .zero
def primFifoD2UnderRstArst : FourState := .one

structure PrimFifoXShadowState where
  wptr : Fin 2 → FourState
  rptr : Fin 2 → FourState
  underRst : FourState
  mem : Fin 2 → Fin 8 → FourState

def primFifoXShadowStep (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState
-- if rst_n = .zero:
--   wptr := primFifoD2WptrArst, rptr := primFifoD2RptrArst,
--   underRst := primFifoD2UnderRstArst, mem := s.mem
-- else if rst_n = .one:
--   let push := and4 (bool4 i.inValid)
--     (and4 (not4 (eq2Vec s.wptr (plusTwoVec s.rptr))) (not4 s.underRst))
--   let pop  := and4 (bool4 i.outReady)
--     (and4 (not4 (eq2Vec s.wptr s.rptr)) (not4 s.underRst))
--   wptr := fun k => mux4 push (inc2Vec s.wptr k) (s.wptr k)
--   rptr := fun k => mux4 pop  (inc2Vec s.rptr k) (s.rptr k)
--   underRst := .zero
--   mem := fun lane bit =>
--     mux4 push
--       (mux4 (eq4 (s.wptr 0) (fin2Bit4 lane))
--         (bool4 (i.inData.getLsbD bit.val))
--         (s.mem lane bit))
--       (s.mem lane bit)
-- else (rst_n = .x or .z):
--   wptr, rptr, underRst, mem all map to .x  (explicit conservative branch)

def primFifoXShadowOfGState (g : Gen.PrimFifoD2.GState) :
    PrimFifoXShadowState
-- encode each pointer/underRst/storage bit as primFifoBool4 (g....getLsbD ...)

def primFifoXShadowKnown (s : PrimFifoXShadowState) : Prop
-- every wptr/rptr lane, underRst, and mem lane bit is .zero or .one

def primFifoXBitNat (v : FourState) : Nat := if v = .one then 1 else 0
def primFifoXVec2ToBitVec2 (v : Fin 2 → FourState) : BitVec 2
def primFifoXWordToBitVec8 (w : Fin 8 → FourState) : BitVec 8
def primFifoXShadowToGState (s : PrimFifoXShadowState) :
    Gen.PrimFifoD2.GState
-- lane 0 = LSB; underRst = (s.underRst = .one)
```

### Reset-port `.x`/`.z` semantics (explicit, not silently weakened)

The reset port is four-state. `.zero` is asserted active-low reset and uses
the pinned `$adff` ARST values while holding reset-less `$dff` storage;
`.one` is deasserted and uses the full deasserted transition. Any other
value (`.x` or `.z`) enters the explicit conservative all-`.x` branch
(`primFifoXShadow_unknown_reset_all_x`). The compatibility theorem restricts
the port to `rst_n = .zero ∨ rst_n = .one`; no theorem identifies `.x`/`.z`
with `.one` or `.zero`.

### Why this is not a bare abstract `xHold` re-application

1. The reset branch is tied to the pinned 3-`$adff` + 1-`$dff` asymmetry
   (`primFifoD2Pin`, `primFifoD2_pin_binding`): `$adff` pointer/`underRst`
   cells take ARST 00/00/1, while the reset-less 16-bit `$dff` storage holds;
   these are not arbitrary array update conventions.
2. The deasserted branch is a full four-state transition over the pinned
   image's push/pop/pointer/storage cones, built from frozen
   `and4`/`or4`/`not4`/`mux4`, with genuine known→`.x` control taint and
   storage overwrite/hold cases.
3. The headline proves abstraction compatibility with the existing generated
   model `Gen.PrimFifoD2.step` over both reset branches on all known states,
   not an isolated shadow relation.
4. The unknown reset branch is explicit and conservative; the contract
   carries real vacuity witnesses and mutants targeting distinct branches.

## Lemma DAG (leaf first)

```
  L0  FourState / and4 / or4 / not4 / mux4 / FifoInput /
      Gen.PrimFifoD2.GState / Gen.PrimFifoD2.step      (FROZEN, untouched)
       |
  L1  PrimFifoPin / primFifoD2Pin / PrimFifoXShadowState /
      primFifoXShadowStep (full asserted/deasserted/unknown) /
      primFifoXShadowOfGState / primFifoXShadowKnown /
      primFifoXShadowToGState / four-state pointer helpers   (new module only)
       |
  +----+---------------------------+---------------------------+
  |                                |                           |
  L2  primFifoD2_pin_binding      L2' reset leaves            L2'' unknown-reset leaf
      (pinned SHA/cells/ARST)        primFifoXShadow_reset_       primFifoXShadow_unknown_
                                     keeps_storage_x              reset_all_x
                                     (first lemma, leaf)
                                     primFifoXShadow_reset_
                                     step_compatible
  |                                |                           |
  L3  deasserted leaves:
      primFifoXShadow_deasserted_underRstX_taints_wptr
      primFifoXShadow_deasserted_no_push_holds_mem
      primFifoXShadow_deasserted_push_writes_lane0
      primFifoXShadow_deasserted_step_compatible
       |
  +----+-----------------------------------------------------------+
  |                                                                |
  L4  embedding/decode round-trip lemmas (Stage 3 helper)      L4' non-vacuity witness
      toG(ofG g) = g, ofG(toG s) = s on Known s                 primFifoXShadow_nonvacuous
       |                                                                |
  L5  HEADLINE: primFifoXShadow_known_step_compatible                   |
      (known shadow + known rst_n => decode(step s) = Gen.step)        |
       |                                                                |
       +-----------------------------+----------------------------------+
                                     |
                F  (falsifier decision node)
                                     |
         L6  audit: vacuity / mutants (>=3 + independent) /
             stdlib crosscheck / axioms
                                     |
         L7  G5 integration + registry/index/claims/paper if any
```

### L2 — pinned binding and reset leaves

```lean
theorem primFifoD2_pin_binding :
    primFifoD2Pin.jsonSha256 =
      "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6" ∧
    primFifoD2Pin.cells = 49 ∧
    primFifoD2Pin.adffCells = [...] ∧ primFifoD2Pin.dffCells = ["$procdff$143"] ∧
    primFifoD2Pin.wptrCell = "..." ∧ primFifoD2Pin.rptrCell = "..." ∧
    primFifoD2Pin.underRstCell = "$procdff$150" ∧
    primFifoD2Pin.storageCell = "$procdff$143" ∧
    primFifoD2Pin.wptrWidth = 2 ∧ primFifoD2Pin.rptrWidth = 2 ∧
    primFifoD2Pin.underRstWidth = 1 ∧ primFifoD2Pin.storageWidth = 16 ∧
    primFifoD2Pin.wptrArstValue = "00" ∧ primFifoD2Pin.rptrArstValue = "00" ∧
    primFifoD2Pin.underRstArstValue = "1" ∧
    primFifoD2Pin.wptrArstPolarity = 0 ∧ primFifoD2Pin.rptrArstPolarity = 0 ∧
    primFifoD2Pin.underRstArstPolarity = 0 ∧
    primFifoD2Pin.storageHasReset = false

theorem primFifoXShadow_reset_keeps_storage_x
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (lane : Fin 2) (bit : Fin 8) (hx : s.mem lane bit = .x) :
    (primFifoXShadowStep s .zero i).mem lane bit = .x ∧
      (primFifoXShadowStep s .zero i).wptr = (fun _ : Fin 2 => .zero) ∧
      (primFifoXShadowStep s .zero i).rptr = (fun _ : Fin 2 => .zero) ∧
      (primFifoXShadowStep s .zero i).underRst = .one

theorem primFifoXShadow_reset_step_compatible
    (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep (primFifoXShadowOfGState g) .zero i =
      primFifoXShadowOfGState (Gen.PrimFifoD2.step g false i)

theorem primFifoXShadow_unknown_reset_all_x
    (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8))
    (hunk : ¬ (rst_n = .zero ∨ rst_n = .one)) :
    (primFifoXShadowStep s rst_n i).wptr = (fun _ : Fin 2 => .x) ∧
      (primFifoXShadowStep s rst_n i).rptr = (fun _ : Fin 2 => .x) ∧
      (primFifoXShadowStep s rst_n i).underRst = .x ∧
      (primFifoXShadowStep s rst_n i).mem =
        (fun (_ : Fin 2) (_ : Fin 8) => .x)
```

The first lemma is the Stage 0 probe statement and stays a leaf; its proof
is a reset-branch `simp`/unfold, so it cannot carry the task alone. The
binding theorem freezes the measured JSON parameters in kernel form. The
reset compatibility leaf matches `Gen.PrimFifoD2.step` at `rst_n = false`.

### L3 — full deasserted four-state leaves

```lean
theorem primFifoXShadow_deasserted_underRstX_taints_wptr
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .x) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) :
    (primFifoXShadowStep s .one i).wptr 0 = .x

theorem primFifoXShadow_deasserted_no_push_holds_mem
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hin : i.inValid = false) (lane : Fin 2) (bit : Fin 8) :
    (primFifoXShadowStep s .one i).mem lane bit = s.mem lane bit

theorem primFifoXShadow_deasserted_push_writes_lane0
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hunder : s.underRst = .zero) (hin : i.inValid = true)
    (hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero)
    (hw0 : s.wptr 0 = .zero) (bit : Fin 8) :
    (primFifoXShadowStep s .one i).mem 0 bit =
      primFifoBool4 (i.inData.getLsbD bit.val)

theorem primFifoXShadow_deasserted_step_compatible
    (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep (primFifoXShadowOfGState g) .one i =
      primFifoXShadowOfGState (Gen.PrimFifoD2.step g true i)
```

These leaves exercise genuinely different deasserted behaviors:
known→`.x` control taint via frozen `mux4` when `underRst = .x`, storage hold
on `inValid = false`, storage overwrite on a non-full push targeting lane 0,
and exact agreement with the generated deasserted step on embedded known
states.

### L4 — known-state decode/round-trip helpers and non-vacuity

Stage 3 helper lemmas (not part of the frozen theorem list, needed for the
headline proof): `toG (ofG g) = g` (bit-decode round-trip for pointer/word),
`ofG (toG s) = s` under `primFifoXShadowKnown s`, and the pointer-bit
compatibility identities `embed (v + 1) = inc2Vec (embed v)`,
`embed (v + 2) = plusTwoVec (embed v)`,
`eq2Vec (embed a) (embed b) = bool4 (a == b)` for `v : BitVec 2`. On known
states, `mux4` reduces to its selected branch, `and4`/`not4`/supported
`xor4` reduce to Bool logic, and `mem` lane update matches
`Function.update` on the low pointer-bit index with the same
`i.inData.getLsbD` word bits.

```lean
theorem primFifoXShadow_nonvacuous :
    (∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
      s.mem 0 0 = .x ∧
        (primFifoXShadowStep s .zero i).mem 0 0 = .x ∧
        (primFifoXShadowStep s .zero i).wptr = (fun _ : Fin 2 => .zero) ∧
        (primFifoXShadowStep s .zero i).rptr = (fun _ : Fin 2 => .zero) ∧
        (primFifoXShadowStep s .zero i).underRst = .one) ∧
    (∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
      primFifoXShadowKnown s ∧
        primFifoXShadowKnown (primFifoXShadowStep s .zero i) ∧
        primFifoXShadowKnown (primFifoXShadowStep s .one i) ∧
        (primFifoXShadowStep s .one i).underRst = .zero)
```

### L5 — headline known-state abstraction compatibility

```lean
theorem primFifoXShadow_known_step_compatible
    (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8))
    (hknown : primFifoXShadowKnown s)
    (hrst : rst_n = .zero ∨ rst_n = .one) :
    primFifoXShadowToGState (primFifoXShadowStep s rst_n i) =
      Gen.PrimFifoD2.step (primFifoXShadowToGState s) (rst_n = .one) i
```

This is the abstraction-compatibility theorem: on every known four-state
shadow state and known reset port, the four-state shadow step decodes to the
already-frozen generated two-state `Gen.PrimFifoD2.step`. The reset-only
first lemma cannot replace it.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/prim-fifo-d2-xshadow/sketches/Skeleton.lean`
  exit 0 under `set_option autoImplicit false` with only expected `sorry`
  warnings; contract lint clean; no production file edited at Stage 2.
- **G3**: `lake build SilicaMine.Spec.PrimFifoXShadow` exit 0; zero
  `sorry`/`admit`/custom axioms; only additive new module plus fixed anchors
  (`SilicaMine.lean` import line, `scripts/check_axioms.lean` `#print axioms`
  block at G5).
- **G4**: `audit/vacuity.lean` compiles with the `.x`-storage reset witness
  and all-known reset/deasserted witness; ≥3 mutants killed plus ≥1 Stage 4
  reviewer-authored `indep_*.lean`; `scripts/crosscheck/prim-fifo-d2-xshadow.py`
  (Python stdlib only) verifies the JSON SHA-256, 49-cell census, 3 `$adff` +
  1 `$dff` cell names/parameters/ARST values, re-implements `and4`/`or4`/
  `not4`/`mux4` and the shadow step, checks reset X preservation, unknown
  reset all-X, deasserted taint/hold/push, known-state compatibility, and
  sabotage runs; `Checker.finish()` emits
  `{"task_id": "prim-fifo-d2-xshadow", "pass": true}`; axioms within
  `[propext, Classical.choice, Quot.sound]`.
- **Faithfulness**: independent reverse translation must confirm the theorem
  statements mention the pinned image / `Gen.PrimFifoD2.step` and are not
  arbitrary array `xHold` re-applications (kills F1/F4).
- **G5**: `bash scripts/verify.sh` exit 0; ledger/index/claims/paper updates
  as appropriate without touching artifact-v1.6/Zenodo/alphaXiv metadata.

## Falsifier decision node (between L4/L5 and audit)

| Trigger | Decision |
| --- | --- |
| **F1** — reduces to arbitrary `Fin 2 → Fin 8 → FourState` array `xHold`; pinned cell/JSON content and resets disappear | **Kill** / demote to engineering note. |
| **F2** — known-state compatibility with `Gen.PrimFifoD2.step` does not close | **Stop and report**; never freeze an isolated model. |
| **F3** — needs frozen-file edit, new pin/Yosys re-run, or full Verilog X/Z/multiple-driver/delay/scheduling semantics | **Stop and escalate** to Foreman/Geologist. |
| **F4** — reset preservation trivial without pinned `$adff`/`$dff` parameter content | **Kill**. |
| **F5** — `.x`/`.z` reset port silently weakened to known or deasserted semantics | **Rework/kill**. |
| **F6** — missing concrete vacuity witnesses, mutant kill failure, or crosscheck cannot verify pinned SHA/census/parameters/shadow | **Kill/fix**. |
| **F7** — live re-check finds a mechanized duplicate pinned-netlist four-state shadow | **Abort as DUPLICATE** and retract novelty claim. |
| None fires | Proceed L6 → L7. |

## Honest scope

One pinned 49-cell adapted OpenTitan `prim_fifo_sync` JSON image
(`Depth = 2`, `Width = 8`), a four-state shadow of its register carriers,
and a known-state abstraction link to the already-frozen generated
two-state model. No full Verilog X semantics, no new pin/parser/emitter/Yosys
run, no symbolic parameters, no synthesis/timing claim, no mathematical
novelty (REFORMALIZATION / artifact-library extension). No new arXiv/Zenodo
version or external publication without explicit user approval.
