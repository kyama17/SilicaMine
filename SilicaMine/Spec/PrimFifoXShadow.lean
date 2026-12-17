import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.Gen.PrimFifoD2

/-!
# Four-state X-shadow of the pinned `prim_fifo_sync` image (issue #115)

An **additive** library artifact: a four-state shadow of the register carriers
of the already checked-in Yosys 0.71 adapted OpenTitan `prim_fifo_sync` image
(`Depth = 2`, `Width = 8`, `Pass = 0`, `Secure = 0`, `NeverClears = 0`; 49 cells;
`research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`, SHA-256
`7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`).  The pinned
image has three active-low `$adff` cells (`$procdff$160` 2-bit write pointer
ARST `00`, `$procdff$155` 2-bit read pointer ARST `00`, `$procdff$150` 1-bit
`under_rst` ARST `1`) and one reset-less 16-bit `$dff` storage cell
(`$procdff$143`, no ARST parameter).

The module defines the full four-state transition over a four-state reset port:
asserted active-low reset (`.zero`) sets the three `$adff` fields to their ARST
values while holding the reset-less `$dff` storage; deasserted reset (`.one`)
performs the four-state push/pop/pointer/storage update built from the frozen
`and4`/`or4`/`not4`/`mux4` algebra; unknown reset values (`.x`/`.z`) take an
explicit conservative all-`.x` branch.  The headline theorem
`primFifoXShadow_known_step_compatible` proves that on every known shadow state
and every known reset port value, decoding after the four-state shadow step
equals the frozen generated two-state step `Gen.PrimFifoD2.step`.

No existing definition, theorem statement or proof is edited or weakened.
There is no full Verilog X semantics (no Z strength, tri-state resolution,
multiple drivers, gate/transport delay, event scheduling or IEEE-1800
conformance), no new pin/parser/emitter or Yosys re-run, no input-port
four-state injection claim (`FifoInput` remains the known two-state port of the
generated model), no symbolic `Depth`/`Width` claim, no synthesis/timing claim,
no external tool (`bv_decide`/`native_decide`) and no mathematical novelty:
this is a `REFORMALIZATION` / artifact-library extension of #46 and #70.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Pinned cell/image parameter record -/

/-- A Yosys netlist cell identifier, e.g. `$procdff$143`. -/
abbrev PrimCellId := String

/-- Frozen record naming the checked-in Yosys 0.71 `prim_fifo_sync`
(Depth = 2, Width = 8) image and its four register cells.  The strings are
the measured parameters from `contract.json`, not a claim about Yosys. -/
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

/-! ## Helper lemmas (Stage 3, new module only) -/

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  have h : k.val = 0 ∨ k.val = 1 := by omega
  rcases h with h | h
  · left; exact Fin.ext (by simpa using h)
  · right; exact Fin.ext (by simpa using h)

private lemma fin8_cases (k : Fin 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
  have hk := k.isLt
  have h : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨
      k.val = 4 ∨ k.val = 5 ∨ k.val = 6 ∨ k.val = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl (Fin.ext (by rw [h]; decide))
  · exact Or.inr (Or.inl (Fin.ext (by rw [h]; decide)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]; decide))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]; decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]; decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]; decide)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by rw [h]; decide))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by rw [h]; decide))))))))

private lemma bitvec2_cases (v : BitVec 2) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  have h := BitVec.isLt v
  have h' : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h' with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h])))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simp [h]))))

private lemma shadowState_eq {a b : PrimFifoXShadowState}
    (hw : a.wptr = b.wptr) (hr : a.rptr = b.rptr)
    (hu : a.underRst = b.underRst) (hm : a.mem = b.mem) : a = b := by
  rcases a with ⟨aw, ar, au, am⟩
  rcases b with ⟨bw, br, bu, bm⟩
  dsimp only at hw hr hu hm
  simp only [PrimFifoXShadowState.mk.injEq]
  exact ⟨hw, hr, hu, hm⟩

private lemma not4_bool4 (b : Bool) :
    not4 (primFifoBool4 b) = primFifoBool4 (!b) := by
  cases b <;> rfl

private lemma and4_bool4 (a b : Bool) :
    and4 (primFifoBool4 a) (primFifoBool4 b) = primFifoBool4 (a && b) := by
  cases a <;> cases b <;> rfl

private lemma or4_bool4 (a b : Bool) :
    or4 (primFifoBool4 a) (primFifoBool4 b) = primFifoBool4 (a || b) := by
  cases a <;> cases b <;> rfl

private lemma xor4_bool4 (a b : Bool) :
    primFifoXor4 (primFifoBool4 a) (primFifoBool4 b) =
      primFifoBool4 (xor a b) := by
  cases a <;> cases b <;> rfl

private lemma eq4_bool4 (a b : Bool) :
    primFifoEq4 (primFifoBool4 a) (primFifoBool4 b) =
      primFifoBool4 (decide (a = b)) := by
  cases a <;> cases b <;> rfl

private lemma mux4_bool4 (c t f : Bool) :
    mux4 (primFifoBool4 c) (primFifoBool4 t) (primFifoBool4 f) =
      primFifoBool4 (if c then t else f) := by
  cases c <;> cases t <;> cases f <;> rfl

private lemma mux4_zero_left (t f : FourState) : mux4 .zero t f = f := rfl
private lemma mux4_one_left (t f : FourState) : mux4 .one t f = t := rfl
private lemma mux4_eq_self_left (a t : FourState) : mux4 a t t = t := by
  cases a <;> simp [mux4]

private lemma and4_zero_left (b : FourState) : and4 .zero b = .zero := rfl
private lemma not4_zero : not4 .zero = .one := rfl

private def emb2 (v : BitVec 2) : Fin 2 → FourState :=
  fun k => primFifoBool4 (v.getLsbD k.val)

private lemma eq2Vec_emb2 (a b : BitVec 2) :
    primFifoEq2Vec (emb2 a) (emb2 b) =
      primFifoBool4 (decide (a = b)) := by
  unfold primFifoEq2Vec emb2
  rw [eq4_bool4, eq4_bool4, and4_bool4]
  rcases bitvec2_cases a with rfl | rfl | rfl | rfl <;>
    rcases bitvec2_cases b with rfl | rfl | rfl | rfl <;>
    decide

private lemma inc2Vec_emb2 (v : BitVec 2) :
    primFifoInc2Vec (emb2 v) = emb2 (v + 1) := by
  funext k
  unfold primFifoInc2Vec emb2
  rcases fin2_cases k with rfl | rfl
  · simp [not4_bool4]
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide
  · simp [xor4_bool4]
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide

private lemma plusTwoVec_emb2 (v : BitVec 2) :
    primFifoPlusTwoVec (emb2 v) = emb2 (v + 2) := by
  funext k
  unfold primFifoPlusTwoVec emb2
  rcases fin2_cases k with rfl | rfl
  · simp
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide
  · simp [not4_bool4]
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide

private lemma ofG_wptr_eq (g : Gen.PrimFifoD2.GState) :
    (primFifoXShadowOfGState g).wptr = emb2 g.wptr := rfl

private lemma ofG_rptr_eq (g : Gen.PrimFifoD2.GState) :
    (primFifoXShadowOfGState g).rptr = emb2 g.rptr := rfl

private lemma ofG_underRst_eq (g : Gen.PrimFifoD2.GState) :
    (primFifoXShadowOfGState g).underRst = primFifoBool4 g.underRst := rfl

private lemma ofG_mem (g : Gen.PrimFifoD2.GState) :
    (primFifoXShadowOfGState g).mem =
      fun lane bit => primFifoBool4 ((g.mem lane).getLsbD bit.val) := rfl

private lemma eq4_wptr0_lane (w : BitVec 2) (lane : Fin 2) :
    primFifoEq4 (primFifoBool4 (w.getLsbD (0 : Fin 2).val)) (primFifoFin2Bit4 lane) =
      primFifoBool4
        (decide (lane = (⟨w.toNat % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))) := by
  rcases fin2_cases lane with rfl | rfl <;>
    rcases bitvec2_cases w with rfl | rfl | rfl | rfl <;> decide

private lemma push_ofG (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    and4 (primFifoBool4 i.inValid)
      (and4
        (not4 (primFifoEq2Vec (primFifoXShadowOfGState g).wptr
          (primFifoPlusTwoVec (primFifoXShadowOfGState g).rptr)))
        (not4 (primFifoXShadowOfGState g).underRst))
    = primFifoBool4
        (i.inValid && (!(g.wptr == g.rptr + 2)) && (!g.underRst)) := by
  rw [ofG_wptr_eq, ofG_rptr_eq, ofG_underRst_eq, plusTwoVec_emb2, eq2Vec_emb2]
  rw [not4_bool4, not4_bool4, and4_bool4, and4_bool4]
  apply congrArg primFifoBool4
  rw [Bool.and_assoc]
  rfl

private lemma pop_ofG (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    and4 (primFifoBool4 i.outReady)
      (and4
        (not4 (primFifoEq2Vec (primFifoXShadowOfGState g).wptr
          (primFifoXShadowOfGState g).rptr))
        (not4 (primFifoXShadowOfGState g).underRst))
    = primFifoBool4
        (i.outReady && (!(g.wptr == g.rptr)) && (!g.underRst)) := by
  rw [ofG_wptr_eq, ofG_rptr_eq, ofG_underRst_eq, eq2Vec_emb2]
  rw [not4_bool4, not4_bool4, and4_bool4, and4_bool4]
  apply congrArg primFifoBool4
  rw [Bool.and_assoc]
  rfl

private lemma getLsbD_ite {w : Nat} (p : Prop) [Decidable p]
    (x y : BitVec w) (i : Nat) :
    (if p then x else y).getLsbD i =
      if p then x.getLsbD i else y.getLsbD i := by
  by_cases hp : p <;> simp [hp]



private lemma bitNat_le_one (v : FourState) : primFifoXBitNat v ≤ 1 := by
  unfold primFifoXBitNat
  split_ifs <;> omega

private lemma bitNat_bool4 (b : Bool) :
    primFifoXBitNat (primFifoBool4 b) = b.toNat := by
  cases b <;> rfl

private lemma bool_toNat_decide_mod_two (n : Nat) :
    (decide (n % 2 = 1)).toNat = n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma bool4_bitNat_eq {v : FourState}
    (hv : v = .zero ∨ v = .one) :
    primFifoBool4 (decide (primFifoXBitNat v = 1)) = v := by
  rcases hv with rfl | rfl <;> rfl

private lemma bool4_underRst_decode {v : FourState}
    (hv : v = .zero ∨ v = .one) :
    primFifoBool4 (if v = .one then true else false) = v := by
  rcases hv with rfl | rfl <;> rfl

private lemma vec2ToBitVec2_emb2 (v : BitVec 2) :
    primFifoXVec2ToBitVec2 (emb2 v) = v := by
  rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide

private lemma bool_toNat_getLsbD (w : BitVec 8) (i : Nat) :
    (w.getLsbD i).toNat = w.toNat / 2 ^ i % 2 := by
  have hbit : w.getLsbD i = decide (w.toNat / 2 ^ i % 2 = 1) := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_eq_decide_div_mod_eq
  rw [hbit]
  exact bool_toNat_decide_mod_two (w.toNat / 2 ^ i)

private lemma wordToBitVec8_embWord (w : BitVec 8) :
    primFifoXWordToBitVec8
      (fun bit : Fin 8 => primFifoBool4 (w.getLsbD bit.val)) = w := by
  apply BitVec.eq_of_toNat_eq
  unfold primFifoXWordToBitVec8
  rw [BitVec.toNat_ofNat]
  simp only [bitNat_bool4]
  have h0 : (w.getLsbD (0 : Fin 8).val).toNat = w.toNat % 2 := by
    simpa using bool_toNat_getLsbD w 0
  have h1 : (w.getLsbD (1 : Fin 8).val).toNat = w.toNat / 2 % 2 := by
    simpa using bool_toNat_getLsbD w 1
  have h2 : (w.getLsbD (2 : Fin 8).val).toNat = w.toNat / 4 % 2 := by
    simpa using bool_toNat_getLsbD w 2
  have h3 : (w.getLsbD (3 : Fin 8).val).toNat = w.toNat / 8 % 2 := by
    rw [show (3 : Fin 8).val = 3 from by decide]
    simpa using bool_toNat_getLsbD w 3
  have h4 : (w.getLsbD (4 : Fin 8).val).toNat = w.toNat / 16 % 2 := by
    rw [show (4 : Fin 8).val = 4 from by decide]
    simpa using bool_toNat_getLsbD w 4
  have h5 : (w.getLsbD (5 : Fin 8).val).toNat = w.toNat / 32 % 2 := by
    rw [show (5 : Fin 8).val = 5 from by decide]
    simpa using bool_toNat_getLsbD w 5
  have h6 : (w.getLsbD (6 : Fin 8).val).toNat = w.toNat / 64 % 2 := by
    rw [show (6 : Fin 8).val = 6 from by decide]
    simpa using bool_toNat_getLsbD w 6
  have h7 : (w.getLsbD (7 : Fin 8).val).toNat = w.toNat / 128 % 2 := by
    rw [show (7 : Fin 8).val = 7 from by decide]
    simpa using bool_toNat_getLsbD w 7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hsum :
      w.toNat % 2 + 2 * (w.toNat / 2 % 2) +
        4 * (w.toNat / 4 % 2) + 8 * (w.toNat / 8 % 2) +
        16 * (w.toNat / 16 % 2) + 32 * (w.toNat / 32 % 2) +
        64 * (w.toNat / 64 % 2) + 128 * (w.toNat / 128 % 2) =
      w.toNat := by omega
  rw [hsum]
  exact Nat.mod_eq_of_lt w.isLt

private lemma ofG_dec_wptr_known (v : Fin 2 → FourState)
    (hv : ∀ k : Fin 2, v k = .zero ∨ v k = .one) (k : Fin 2) :
    primFifoBool4 ((primFifoXVec2ToBitVec2 v).getLsbD k.val) = v k := by
  rcases fin2_cases k with rfl | rfl <;>
    rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;>
    simp only [primFifoXVec2ToBitVec2, primFifoXBitNat, primFifoBool4, h0, h1] <;>
    decide

private lemma ofG_dec_word_known (w : Fin 8 → FourState)
    (hw : ∀ bit : Fin 8, w bit = .zero ∨ w bit = .one) (bit : Fin 8) :
    primFifoBool4 ((primFifoXWordToBitVec8 w).getLsbD bit.val) = w bit := by
  let S : Nat :=
    primFifoXBitNat (w 0) + 2 * primFifoXBitNat (w 1) +
      4 * primFifoXBitNat (w 2) + 8 * primFifoXBitNat (w 3) +
      16 * primFifoXBitNat (w 4) + 32 * primFifoXBitNat (w 5) +
      64 * primFifoXBitNat (w 6) + 128 * primFifoXBitNat (w 7)
  have hW : primFifoXWordToBitVec8 w = BitVec.ofNat 8 S := rfl
  rw [hW, BitVec.getLsbD_ofNat, decide_eq_true bit.isLt, Bool.true_and,
    Nat.testBit_eq_decide_div_mod_eq]
  suffices hmod : S / 2 ^ bit.val % 2 = primFifoXBitNat (w bit) by
    rw [hmod]
    exact bool4_bitNat_eq (hw bit)
  have b0 : primFifoXBitNat (w 0) ≤ 1 := bitNat_le_one _
  have b1 : primFifoXBitNat (w 1) ≤ 1 := bitNat_le_one _
  have b2 : primFifoXBitNat (w 2) ≤ 1 := bitNat_le_one _
  have b3 : primFifoXBitNat (w 3) ≤ 1 := bitNat_le_one _
  have b4 : primFifoXBitNat (w 4) ≤ 1 := bitNat_le_one _
  have b5 : primFifoXBitNat (w 5) ≤ 1 := bitNat_le_one _
  have b6 : primFifoXBitNat (w 6) ≤ 1 := bitNat_le_one _
  have b7 : primFifoXBitNat (w 7) ≤ 1 := bitNat_le_one _
  rcases fin8_cases bit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change S / 2 ^ 0 % 2 = primFifoXBitNat (w 0)
    dsimp only [S]; omega
  · change S / 2 ^ 1 % 2 = primFifoXBitNat (w 1)
    dsimp only [S]; omega
  · change S / 2 ^ 2 % 2 = primFifoXBitNat (w 2)
    dsimp only [S]; omega
  · change S / 2 ^ 3 % 2 = primFifoXBitNat (w 3)
    dsimp only [S]; omega
  · change S / 2 ^ 4 % 2 = primFifoXBitNat (w 4)
    dsimp only [S]; omega
  · change S / 2 ^ 5 % 2 = primFifoXBitNat (w 5)
    dsimp only [S]; omega
  · change S / 2 ^ 6 % 2 = primFifoXBitNat (w 6)
    dsimp only [S]; omega
  · change S / 2 ^ 7 % 2 = primFifoXBitNat (w 7)
    dsimp only [S]; omega

private lemma toG_ofG (g : Gen.PrimFifoD2.GState) :
    primFifoXShadowToGState (primFifoXShadowOfGState g) = g := by
  rcases g with ⟨gw, gr, gu, gm⟩
  simp only [primFifoXShadowToGState, primFifoXShadowOfGState,
    Gen.PrimFifoD2.GState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact vec2ToBitVec2_emb2 gw
  · exact vec2ToBitVec2_emb2 gr
  · cases gu <;> rfl
  · funext lane
    exact wordToBitVec8_embWord (gm lane)

private lemma ofG_toG_known (s : PrimFifoXShadowState)
    (hknown : primFifoXShadowKnown s) :
    primFifoXShadowOfGState (primFifoXShadowToGState s) = s := by
  rcases hknown with ⟨hwp, hrp, hu, hm⟩
  apply shadowState_eq
  · funext k
    exact ofG_dec_wptr_known s.wptr hwp k
  · funext k
    exact ofG_dec_wptr_known s.rptr hrp k
  · exact bool4_underRst_decode hu
  · funext lane bit
    exact ofG_dec_word_known (s.mem lane) (fun bit => hm lane bit) bit

/-! ## Frozen support theorems -/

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
  simp [primFifoD2Pin]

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
  change (s.mem lane bit = .x) ∧
    primFifoD2WptrArst = (fun _ : Fin 2 => FourState.zero) ∧
    primFifoD2RptrArst = (fun _ : Fin 2 => FourState.zero) ∧
    primFifoD2UnderRstArst = FourState.one
  exact ⟨hx, rfl, rfl, rfl⟩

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
  have h0 : rst_n ≠ .zero := by intro h; exact hunk (Or.inl h)
  have h1 : rst_n ≠ .one := by intro h; exact hunk (Or.inr h)
  simp [primFifoXShadowStep, h0, h1]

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
  simp [primFifoXShadowStep, primFifoInc2Vec, primFifoBool4, hunder, hin,
    hnotfull, hw0, and4, not4, mux4]

/-- **Deasserted-branch storage-hold leaf.**  With reset deasserted and
`inValid = false` the push condition is `.zero`, so every storage lane holds
its previous four-state value (including `.x`). -/
theorem primFifoXShadow_deasserted_no_push_holds_mem
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
    (hin : i.inValid = false) (lane : Fin 2) (bit : Fin 8) :
    (primFifoXShadowStep s .one i).mem lane bit = s.mem lane bit := by
  simp [primFifoXShadowStep, primFifoBool4, hin, and4, mux4]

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
  simp [primFifoXShadowStep, primFifoBool4, primFifoFin2Bit4, primFifoEq4,
    primFifoXor4, hunder, hin, hnotfull, hw0, and4, or4, not4, mux4]

/-! ## Remaining frozen support theorems (to be closed) -/

/-- **Reset-branch compatibility leaf.**  On every embedded known generated
state, the shadow reset branch (`.zero`) agrees with the frozen generated
`Gen.PrimFifoD2.step` at `rst_n = false`. -/
theorem primFifoXShadow_reset_step_compatible
    (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep (primFifoXShadowOfGState g) .zero i =
      primFifoXShadowOfGState (Gen.PrimFifoD2.step g false i) := by
  apply shadowState_eq
  · funext k
    simp [primFifoXShadowStep, primFifoXShadowOfGState, Gen.PrimFifoD2.step,
      primFifoBool4]
    exact rfl
  · funext k
    simp [primFifoXShadowStep, primFifoXShadowOfGState, Gen.PrimFifoD2.step,
      primFifoBool4]
    exact rfl
  · simp [primFifoXShadowStep, primFifoXShadowOfGState, Gen.PrimFifoD2.step,
      primFifoBool4, primFifoD2UnderRstArst]
  · funext lane bit
    simp [primFifoXShadowStep, primFifoXShadowOfGState, Gen.PrimFifoD2.step]

/-- **Deasserted-branch compatibility leaf.**  On every embedded known
generated state, the full deasserted four-state shadow step (`.one`) agrees
with the frozen generated `Gen.PrimFifoD2.step` at `rst_n = true`. -/
theorem primFifoXShadow_deasserted_step_compatible
    (g : Gen.PrimFifoD2.GState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep (primFifoXShadowOfGState g) .one i =
      primFifoXShadowOfGState (Gen.PrimFifoD2.step g true i) := by
  apply shadowState_eq
  · funext k
    unfold primFifoXShadowStep
    rw [ite_eq_right (by decide : ¬ (FourState.one = FourState.zero))]
    simp only [ite_true]
    rw [push_ofG g i, ofG_wptr_eq, inc2Vec_emb2]
    simp only [emb2, mux4_bool4]
    simp [primFifoXShadowOfGState, Gen.PrimFifoD2.step]
    split_ifs <;> simp_all
  · funext k
    unfold primFifoXShadowStep
    rw [ite_eq_right (by decide : ¬ (FourState.one = FourState.zero))]
    simp only [ite_true]
    rw [pop_ofG g i, ofG_rptr_eq, inc2Vec_emb2]
    simp only [emb2, mux4_bool4]
    simp [primFifoXShadowOfGState, Gen.PrimFifoD2.step]
    split_ifs <;> simp_all
  · simp [primFifoXShadowStep, primFifoXShadowOfGState, Gen.PrimFifoD2.step,
      primFifoBool4]
  · funext lane bit
    unfold primFifoXShadowStep
    rw [ite_eq_right (by decide : ¬ (FourState.one = FourState.zero))]
    simp only [ite_true]
    rw [push_ofG g i, ofG_wptr_eq, ofG_mem]
    simp only [emb2, eq4_wptr0_lane, mux4_bool4]
    simp [primFifoXShadowOfGState, Gen.PrimFifoD2.step]
    split_ifs <;> simp_all [Function.update]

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
  have hof := ofG_toG_known s hknown
  rw [← hof]
  rcases hrst with h | h
  · subst h
    rw [primFifoXShadow_reset_step_compatible]
    simp [toG_ofG]
  · subst h
    rw [primFifoXShadow_deasserted_step_compatible]
    simp [toG_ofG]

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
  constructor
  · let s : PrimFifoXShadowState :=
      { wptr := fun _ => .zero
        rptr := fun _ => .zero
        underRst := .zero
        mem := fun lane bit => if lane = 0 ∧ bit = 0 then .x else .one }
    let i : FifoInput (BitVec 8) :=
      { inValid := false, inData := 0, outReady := false }
    have hx : s.mem 0 0 = .x := by simp [s]
    have h := primFifoXShadow_reset_keeps_storage_x s i 0 0 hx
    exact ⟨s, i, hx, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · let s : PrimFifoXShadowState :=
      { wptr := fun _ => .zero
        rptr := fun _ => .zero
        underRst := .zero
        mem := fun _ _ => .zero }
    let i : FifoInput (BitVec 8) :=
      { inValid := false, inData := 0, outReady := false }
    refine ⟨s, i, ?_, ?_, ?_, ?_⟩
    · simp [primFifoXShadowKnown, s]
    · simp [primFifoXShadowKnown, primFifoXShadowStep,
        primFifoD2WptrArst, primFifoD2RptrArst, primFifoD2UnderRstArst, s]
    · simp [primFifoXShadowKnown, primFifoXShadowStep, s, i,
        primFifoBool4, primFifoInc2Vec, primFifoPlusTwoVec, primFifoEq2Vec,
        primFifoEq4, primFifoXor4, primFifoFin2Bit4, and4, or4, not4, mux4]
    · simp [primFifoXShadowStep, s, i]

end SilicaMine.Spec
