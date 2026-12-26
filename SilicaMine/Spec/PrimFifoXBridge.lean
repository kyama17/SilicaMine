import SilicaMine.Spec.PrimFifoXShadow
import SilicaMine.Protocol.SyncFifo
import SilicaMine.Core.LatencyRefinement

/-!
# Pinned `prim_fifo_sync` X-shadow write-before-read scoped recovery and X-aware bridge (issue #146)

Additive artifact-library extension of the frozen 49-cell OpenTitan
`prim_fifo_sync` four-state shadow (`SilicaMine/Spec/PrimFifoXShadow.lean`, #115)
and the frozen generated two-state model (`SilicaMine/Spec/Gen/PrimFifoD2.lean`,
#46).  No frozen definition, theorem, generated file or JSON is edited.

State starts at an **arbitrary** shadow state `s0` (all storage lanes may be
`.x`).  The clean protocol asserts reset at cycle 0 and keeps every reset port
known (`.zero`/`.one`).  After that, the write-before-read invariant
`PrimFifoXBridgeCleanInv` separates occupied lanes (known storage bits) from
unoccupied initially-`.x` lanes, and the headline theorem recovers known output
data and exact compatibility with `Gen.PrimFifoD2.out`.

Scope: adapted 49-cell image only (`Depth=2, Width=8, Secure=0`), projection
restricted to the reset-deasserted trajectory after cycle-0 reset (mid-stream
reset with an active write is the explicit #46 caveat, outside scope),
`clr_i = 0` fixed, no full Verilog X/Z semantics, no physical fault model, no
synthesis/timing claim, no mathematical novelty, no publication.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Input record for the pinned FIFO X-shadow bridge: a four-state reset port
plus the generated model's known two-state FIFO input. -/
structure PrimFifoXBridgeInput where
  rst_n : FourState
  inp : FifoInput (BitVec 8)

/-- Four-state output record of the pinned FIFO shadow. -/
structure PrimFifoXBridgeOut where
  outValid : FourState
  outData : Fin 8 → FourState
  inReady : FourState

def primFifoXBridgeFourKnown (v : FourState) : Prop :=
  v = .zero ∨ v = .one

def primFifoXBridgeRun (s0 : PrimFifoXShadowState)
    (inp : Nat → PrimFifoXBridgeInput) : Nat → PrimFifoXShadowState
  | 0 => s0
  | t + 1 => primFifoXShadowStep (primFifoXBridgeRun s0 inp t)
      (inp t).rst_n (inp t).inp

/-- Read-data lane mux using frozen `mux4`/`primFifoEq4`; conservative on
unknown pointer bits. -/
def primFifoXBridgeReadBit (s : PrimFifoXShadowState) (bit : Fin 8) : FourState :=
  mux4 (primFifoEq4 (s.rptr 0) (primFifoFin2Bit4 0)) (s.mem 0 bit)
    (mux4 (primFifoEq4 (s.rptr 0) (primFifoFin2Bit4 1)) (s.mem 1 bit) .x)

/-- Four-state output derived from the pinned shadow state. -/
def primFifoXBridgeOutput (s : PrimFifoXShadowState) : PrimFifoXBridgeOut :=
  let empty := primFifoEq2Vec s.wptr s.rptr
  let full := primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)
  let outValid := and4 (not4 empty) (not4 s.underRst)
  let inReady := and4 (not4 full) (not4 s.underRst)
  { outValid := outValid
    outData := fun bit => mux4 outValid (primFifoXBridgeReadBit s bit) .zero
    inReady := inReady }

def primFifoXBridgeOutKnown (o : PrimFifoXBridgeOut) : Prop :=
  primFifoXBridgeFourKnown o.outValid ∧
    (∀ bit : Fin 8, primFifoXBridgeFourKnown (o.outData bit)) ∧
    primFifoXBridgeFourKnown o.inReady

noncomputable def primFifoXBridgeObs (o : PrimFifoXBridgeOut) : ℝ := by
  classical
  exact if primFifoXBridgeOutKnown o then (0 : ℝ) else 1

def PrimFifoXBridgeCleanProtocol (inp : Nat → PrimFifoXBridgeInput) : Prop :=
  (inp 0).rst_n = .zero ∧
    ∀ t, (inp t).rst_n = .zero ∨ (inp t).rst_n = .one

def primFifoXBridgePointersKnown (s : PrimFifoXShadowState) : Prop :=
  (∀ k : Fin 2, primFifoXBridgeFourKnown (s.wptr k)) ∧
    (∀ k : Fin 2, primFifoXBridgeFourKnown (s.rptr k)) ∧
    primFifoXBridgeFourKnown s.underRst

/-- Occupied lane predicate for the 2-entry FIFO decoded from the shadow
pointer pair.  Empty (`wptr = rptr`): no occupied lane; one entry
(`wptr = rptr + 1`): the `rptr % 2` lane; full (`wptr = rptr + 2`): both lanes.
Other pointer deltas are unreachable under the invariant. -/
def primFifoXBridgeOccupied (g : Gen.PrimFifoD2.GState) (lane : Fin 2) : Prop :=
  if g.wptr = g.rptr then False
  else if g.wptr = g.rptr + 1 then lane.val = g.rptr.toNat % 2
  else if g.wptr = g.rptr + 2 then True
  else False

def primFifoXBridgeValidPtrs (g : Gen.PrimFifoD2.GState) : Prop :=
  g.wptr = g.rptr ∨ g.wptr = g.rptr + 1 ∨ g.wptr = g.rptr + 2

/-- Write-before-read invariant: control fields are known, pointer deltas are
valid, and every lane currently occupied in the FIFO has known storage bits.
Unoccupied (initially `.x`) lanes are allowed. -/
def PrimFifoXBridgeCleanInv (s : PrimFifoXShadowState) : Prop :=
  primFifoXBridgePointersKnown s ∧
    primFifoXBridgeValidPtrs (primFifoXShadowToGState s) ∧
    ∀ (lane : Fin 2) (bit : Fin 8),
      primFifoXBridgeOccupied (primFifoXShadowToGState s) lane →
        primFifoXBridgeFourKnown (s.mem lane bit)

def primFifoXBridgeBitBool (v : FourState) : Bool :=
  v = .one

def primFifoXBridgeOutToFifo (o : PrimFifoXBridgeOut) : FifoOutput (BitVec 8) :=
  { outValid := primFifoXBridgeBitBool o.outValid
    outData := if primFifoXBridgeBitBool o.outValid then
        some (primFifoXWordToBitVec8 o.outData)
      else none
    inReady := primFifoXBridgeBitBool o.inReady }

/-! ## Internal helper lemmas -/

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  have h : k.val = 0 ∨ k.val = 1 := by omega
  rcases h with h | h
  · left; exact Fin.ext (by simpa using h)
  · right; exact Fin.ext (by simpa using h)

private lemma bitvec2_cases (v : BitVec 2) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  have h := BitVec.isLt v
  have h' : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h' with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h])))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simp [h]))))

private lemma not4_known {v : FourState}
    (hv : primFifoXBridgeFourKnown v) :
    primFifoXBridgeFourKnown (not4 v) := by
  rcases hv with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma and4_known {a b : FourState}
    (ha : primFifoXBridgeFourKnown a) (hb : primFifoXBridgeFourKnown b) :
    primFifoXBridgeFourKnown (and4 a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [primFifoXBridgeFourKnown, and4]

private lemma or4_known {a b : FourState}
    (ha : primFifoXBridgeFourKnown a) (hb : primFifoXBridgeFourKnown b) :
    primFifoXBridgeFourKnown (or4 a b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [primFifoXBridgeFourKnown, or4]

private lemma xor4_known {a b : FourState}
    (ha : primFifoXBridgeFourKnown a) (hb : primFifoXBridgeFourKnown b) :
    primFifoXBridgeFourKnown (primFifoXor4 a b) := by
  unfold primFifoXor4
  exact or4_known (and4_known ha (not4_known hb))
    (and4_known (not4_known ha) hb)

private lemma eq4_known {a b : FourState}
    (ha : primFifoXBridgeFourKnown a) (hb : primFifoXBridgeFourKnown b) :
    primFifoXBridgeFourKnown (primFifoEq4 a b) := by
  unfold primFifoEq4
  exact not4_known (xor4_known ha hb)

private lemma bool4_known (b : Bool) :
    primFifoXBridgeFourKnown (primFifoBool4 b) := by
  cases b <;> simp [primFifoBool4, primFifoXBridgeFourKnown]

private lemma fin2Bit4_known (k : Fin 2) :
    primFifoXBridgeFourKnown (primFifoFin2Bit4 k) := by
  rcases fin2_cases k with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma inc2Vec_known {v : Fin 2 → FourState}
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) :
    ∀ k : Fin 2, primFifoXBridgeFourKnown (primFifoInc2Vec v k) := by
  intro k
  unfold primFifoInc2Vec
  split_ifs
  · exact not4_known (hv 0)
  · exact xor4_known (hv 1) (hv 0)

private lemma plusTwoVec_known {v : Fin 2 → FourState}
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) :
    ∀ k : Fin 2, primFifoXBridgeFourKnown (primFifoPlusTwoVec v k) := by
  intro k
  unfold primFifoPlusTwoVec
  split_ifs
  · exact hv 0
  · exact not4_known (hv 1)

private lemma mux4_known_cond {c t f : FourState}
    (hc : primFifoXBridgeFourKnown c)
    (ht : primFifoXBridgeFourKnown t)
    (hf : primFifoXBridgeFourKnown f) :
    primFifoXBridgeFourKnown (mux4 c t f) := by
  rcases hc with rfl | rfl
  · exact hf
  · exact ht

private def emb2 (v : BitVec 2) : Fin 2 → FourState :=
  fun k => primFifoBool4 (v.getLsbD k.val)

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

private lemma vec2_decode_known (v : Fin 2 → FourState)
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) (k : Fin 2) :
    primFifoBool4 ((primFifoXVec2ToBitVec2 v).getLsbD k.val) = v k := by
  rcases fin2_cases k with rfl | rfl <;>
    rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;>
    simp only [primFifoXVec2ToBitVec2, primFifoXBitNat, primFifoBool4,
      h0, h1] <;> decide

private lemma vec2_eq_emb (v : Fin 2 → FourState)
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) :
    v = emb2 (primFifoXVec2ToBitVec2 v) := by
  funext k
  exact (vec2_decode_known v hv k).symm

private lemma vec2ToBitVec2_emb2 (v : BitVec 2) :
    primFifoXVec2ToBitVec2 (emb2 v) = v := by
  rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide

private lemma eq2Vec_emb2 (a b : BitVec 2) :
    primFifoEq2Vec (emb2 a) (emb2 b) =
      primFifoBool4 (decide (a = b)) := by
  unfold primFifoEq2Vec emb2
  rw [eq4_bool4, eq4_bool4, and4_bool4]
  rcases bitvec2_cases a with rfl | rfl | rfl | rfl <;>
    rcases bitvec2_cases b with rfl | rfl | rfl | rfl <;>
    decide

private lemma plusTwoVec_emb2 (v : BitVec 2) :
    primFifoPlusTwoVec (emb2 v) = emb2 (v + 2) := by
  funext k
  unfold primFifoPlusTwoVec emb2
  rcases fin2_cases k with rfl | rfl
  · simp
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide
  · simp [not4_bool4]
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide

private lemma inc2Vec_emb2 (v : BitVec 2) :
    primFifoInc2Vec (emb2 v) = emb2 (v + 1) := by
  funext k
  unfold primFifoInc2Vec emb2
  rcases fin2_cases k with rfl | rfl
  · simp [not4_bool4]
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide
  · simp [xor4_bool4]
    rcases bitvec2_cases v with rfl | rfl | rfl | rfl <;> decide

private lemma toBitVec2_plusTwoVec_known (v : Fin 2 → FourState)
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) :
    primFifoXVec2ToBitVec2 (primFifoPlusTwoVec v) =
      primFifoXVec2ToBitVec2 v + 2 := by
  conv_lhs => rw [vec2_eq_emb v hv]
  rw [plusTwoVec_emb2, vec2ToBitVec2_emb2]

private lemma toBitVec2_inc2Vec_known (v : Fin 2 → FourState)
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) :
    primFifoXVec2ToBitVec2 (primFifoInc2Vec v) =
      primFifoXVec2ToBitVec2 v + 1 := by
  conv_lhs => rw [vec2_eq_emb v hv]
  rw [inc2Vec_emb2, vec2ToBitVec2_emb2]

private lemma eq2Vec_known_eq {v w : Fin 2 → FourState}
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k))
    (hw : ∀ k : Fin 2, primFifoXBridgeFourKnown (w k)) :
    primFifoEq2Vec v w =
      primFifoBool4 (decide
        (primFifoXVec2ToBitVec2 v = primFifoXVec2ToBitVec2 w)) := by
  conv_lhs => rw [vec2_eq_emb v hv, vec2_eq_emb w hw]
  rw [eq2Vec_emb2]

private lemma eq2Vec_known {v w : Fin 2 → FourState}
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k))
    (hw : ∀ k : Fin 2, primFifoXBridgeFourKnown (w k)) :
    primFifoXBridgeFourKnown (primFifoEq2Vec v w) := by
  rw [eq2Vec_known_eq hv hw]
  exact bool4_known _

private lemma underRst_decode {s : PrimFifoXShadowState}
    (hu : primFifoXBridgeFourKnown s.underRst) :
    (primFifoXShadowToGState s).underRst = (s.underRst = .one) := by
  rcases hu with h | h <;> simp [primFifoXShadowToGState, h]

private lemma bitBool_bool4 (b : Bool) :
    primFifoXBridgeBitBool (primFifoBool4 b) = b := by
  cases b <;> rfl

private lemma underRst_bool4 (s : PrimFifoXShadowState)
    (hu : primFifoXBridgeFourKnown s.underRst) :
    s.underRst = primFifoBool4 (primFifoXShadowToGState s).underRst := by
  rcases hu with h | h <;> simp [h, primFifoXShadowToGState, primFifoBool4]

private lemma push_decode (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8))
    (hptr : primFifoXBridgePointersKnown s) :
    and4 (primFifoBool4 i.inValid)
        (and4 (not4 (primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)))
          (not4 s.underRst)) =
      primFifoBool4
        (i.inValid &&
          (!((primFifoXShadowToGState s).wptr ==
            (primFifoXShadowToGState s).rptr + 2)) &&
          (!(primFifoXShadowToGState s).underRst)) := by
  rw [eq2Vec_known_eq hptr.1 (plusTwoVec_known hptr.2.1),
    toBitVec2_plusTwoVec_known s.rptr hptr.2.1]
  rw [underRst_bool4 s hptr.2.2]
  rw [not4_bool4, not4_bool4, and4_bool4, and4_bool4]
  apply congrArg primFifoBool4
  rw [Bool.and_assoc]
  rfl

private lemma pop_decode (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8))
    (hptr : primFifoXBridgePointersKnown s) :
    and4 (primFifoBool4 i.outReady)
        (and4 (not4 (primFifoEq2Vec s.wptr s.rptr))
          (not4 s.underRst)) =
      primFifoBool4
        (i.outReady &&
          (!((primFifoXShadowToGState s).wptr ==
            (primFifoXShadowToGState s).rptr)) &&
          (!(primFifoXShadowToGState s).underRst)) := by
  rw [eq2Vec_known_eq hptr.1 hptr.2.1]
  rw [underRst_bool4 s hptr.2.2]
  rw [not4_bool4, not4_bool4, and4_bool4, and4_bool4]
  apply congrArg primFifoBool4
  rw [Bool.and_assoc]
  rfl

private lemma vec2_mux4_bool (b : Bool) (v w : Fin 2 → FourState) :
    primFifoXVec2ToBitVec2 (fun k => mux4 (primFifoBool4 b) (v k) (w k)) =
      if b then primFifoXVec2ToBitVec2 v else primFifoXVec2ToBitVec2 w := by
  have hfun : (fun k => mux4 (primFifoBool4 b) (v k) (w k)) =
      if b then v else w := by
    cases b <;> funext k <;> simp [primFifoBool4, mux4]
  rw [hfun]
  cases b <;> simp

private lemma step_pointers_eq (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8))
    (hptr : primFifoXBridgePointersKnown s) :
    (primFifoXShadowToGState (primFifoXShadowStep s .one i)).wptr =
        (Gen.PrimFifoD2.step (primFifoXShadowToGState s) true i).wptr ∧
      (primFifoXShadowToGState (primFifoXShadowStep s .one i)).rptr =
        (Gen.PrimFifoD2.step (primFifoXShadowToGState s) true i).rptr ∧
      (primFifoXShadowToGState (primFifoXShadowStep s .one i)).underRst =
        (Gen.PrimFifoD2.step (primFifoXShadowToGState s) true i).underRst := by
  have hstep : primFifoXShadowStep s .one i =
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
            (s.mem lane bit) } := by
    unfold primFifoXShadowStep
    simp
  have hpush4 := push_decode s i hptr
  have hpop4 := pop_decode s i hptr
  have hwptr :
      (primFifoXShadowToGState (primFifoXShadowStep s .one i)).wptr =
        if (i.inValid &&
            (!((primFifoXShadowToGState s).wptr ==
              (primFifoXShadowToGState s).rptr + 2)) &&
            (!(primFifoXShadowToGState s).underRst)) then
          (primFifoXShadowToGState s).wptr + 1
        else (primFifoXShadowToGState s).wptr := by
    change primFifoXVec2ToBitVec2 (primFifoXShadowStep s .one i).wptr = _
    rw [hstep]
    change primFifoXVec2ToBitVec2
        (fun k => mux4 (and4 (primFifoBool4 i.inValid)
          (and4 (not4 (primFifoEq2Vec s.wptr
            (primFifoPlusTwoVec s.rptr))) (not4 s.underRst)))
          (primFifoInc2Vec s.wptr k) (s.wptr k)) = _
    rw [hpush4]
    rw [vec2_mux4_bool _ _ _]
    split_ifs with hp
    · rw [toBitVec2_inc2Vec_known s.wptr hptr.1]
      rfl
    · rfl
  have hrptr :
      (primFifoXShadowToGState (primFifoXShadowStep s .one i)).rptr =
        if (i.outReady &&
            (!((primFifoXShadowToGState s).wptr ==
              (primFifoXShadowToGState s).rptr)) &&
            (!(primFifoXShadowToGState s).underRst)) then
          (primFifoXShadowToGState s).rptr + 1
        else (primFifoXShadowToGState s).rptr := by
    change primFifoXVec2ToBitVec2 (primFifoXShadowStep s .one i).rptr = _
    rw [hstep]
    change primFifoXVec2ToBitVec2
        (fun k => mux4 (and4 (primFifoBool4 i.outReady)
          (and4 (not4 (primFifoEq2Vec s.wptr s.rptr))
            (not4 s.underRst)))
          (primFifoInc2Vec s.rptr k) (s.rptr k)) = _
    rw [hpop4]
    rw [vec2_mux4_bool _ _ _]
    split_ifs with hp
    · rw [toBitVec2_inc2Vec_known s.rptr hptr.2.1]
      rfl
    · rfl
  have hunder :
      (primFifoXShadowToGState (primFifoXShadowStep s .one i)).underRst = false := by
    change (if (primFifoXShadowStep s .one i).underRst = FourState.one then
      true else false) = false
    rw [hstep]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hwptr]
    simp only [Gen.PrimFifoD2.step]
    simp
  · rw [hrptr]
    simp only [Gen.PrimFifoD2.step]
    simp
  · rw [hunder]
    simp only [Gen.PrimFifoD2.step]
    simp

private lemma eq4_wptr0_lane (w : BitVec 2) (lane : Fin 2) :
    primFifoEq4 (primFifoBool4 (w.getLsbD (0 : Fin 2).val))
        (primFifoFin2Bit4 lane) =
      primFifoBool4 (decide (lane.val = w.toNat % 2)) := by
  rcases fin2_cases lane with rfl | rfl <;>
    rcases bitvec2_cases w with rfl | rfl | rfl | rfl <;> decide

private lemma eq4_wptr0_lane_known (v : Fin 2 → FourState)
    (hv : ∀ k : Fin 2, primFifoXBridgeFourKnown (v k)) (lane : Fin 2) :
    primFifoEq4 (v 0) (primFifoFin2Bit4 lane) =
      primFifoBool4
        (decide (lane.val = (primFifoXVec2ToBitVec2 v).toNat % 2)) := by
  conv_lhs => rw [vec2_eq_emb v hv]
  exact eq4_wptr0_lane (primFifoXVec2ToBitVec2 v) lane

private lemma readBit_eq_mem_lane (s : PrimFifoXShadowState) (bit : Fin 8)
    (hr : ∀ k : Fin 2, primFifoXBridgeFourKnown (s.rptr k)) :
    primFifoXBridgeReadBit s bit =
      s.mem ⟨(primFifoXVec2ToBitVec2 s.rptr).toNat % 2,
        Nat.mod_lt _ (by decide)⟩ bit := by
  rcases hr 0 with h0 | h0 <;> rcases hr 1 with h1 | h1 <;>
    simp [primFifoXBridgeReadBit, primFifoEq4, primFifoXor4,
      primFifoFin2Bit4, and4, or4, not4, mux4,
      primFifoXVec2ToBitVec2, primFifoXBitNat, h0, h1]

private lemma occupied_rptr_lane (s : PrimFifoXShadowState)
    (hvalid : primFifoXBridgeValidPtrs (primFifoXShadowToGState s))
    (hne : (primFifoXShadowToGState s).wptr ≠
      (primFifoXShadowToGState s).rptr) :
    primFifoXBridgeOccupied (primFifoXShadowToGState s)
      ⟨(primFifoXShadowToGState s).rptr.toNat % 2,
        Nat.mod_lt _ (by decide)⟩ := by
  unfold primFifoXBridgeOccupied
  rcases hvalid with h | h | h
  · exact False.elim (hne h)
  · simp [h]
  · simp [h]

private lemma outValid_decode (s : PrimFifoXShadowState)
    (hptr : primFifoXBridgePointersKnown s) :
    (primFifoXBridgeOutput s).outValid =
      primFifoBool4
        (!((primFifoXShadowToGState s).wptr ==
            (primFifoXShadowToGState s).rptr) &&
          !(primFifoXShadowToGState s).underRst) := by
  unfold primFifoXBridgeOutput
  dsimp only
  rw [eq2Vec_known_eq hptr.1 hptr.2.1, underRst_bool4 s hptr.2.2]
  rw [not4_bool4, not4_bool4, and4_bool4]
  rfl

private lemma inReady_decode (s : PrimFifoXShadowState)
    (hptr : primFifoXBridgePointersKnown s) :
    (primFifoXBridgeOutput s).inReady =
      primFifoBool4
        (!((primFifoXShadowToGState s).wptr ==
            (primFifoXShadowToGState s).rptr + 2) &&
          !(primFifoXShadowToGState s).underRst) := by
  unfold primFifoXBridgeOutput
  dsimp only
  rw [eq2Vec_known_eq hptr.1 (plusTwoVec_known hptr.2.1),
    toBitVec2_plusTwoVec_known s.rptr hptr.2.1,
    underRst_bool4 s hptr.2.2]
  rw [not4_bool4, not4_bool4, and4_bool4]
  rfl

private lemma output_known_of_clean_inv (s : PrimFifoXShadowState)
    (hs : PrimFifoXBridgeCleanInv s) :
    primFifoXBridgeOutKnown (primFifoXBridgeOutput s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [outValid_decode s hs.1]
    exact bool4_known _
  · intro bit
    change primFifoXBridgeFourKnown
      (mux4 (primFifoXBridgeOutput s).outValid
        (primFifoXBridgeReadBit s bit) .zero)
    rw [outValid_decode s hs.1]
    cases hb : (!((primFifoXShadowToGState s).wptr ==
          (primFifoXShadowToGState s).rptr) &&
        !(primFifoXShadowToGState s).underRst)
    · simp [primFifoBool4, mux4, primFifoXBridgeFourKnown]
    · simp only [primFifoBool4, ↓reduceIte]
      have hne : (primFifoXShadowToGState s).wptr ≠
          (primFifoXShadowToGState s).rptr := by
        intro h
        rw [h] at hb
        simp at hb
      rw [readBit_eq_mem_lane s bit hs.1.2.1]
      exact hs.2.2 _ bit (occupied_rptr_lane s hs.2.1 hne)
  · rw [inReady_decode s hs.1]
    exact bool4_known _

private lemma output_compatible_of_clean_inv (s : PrimFifoXShadowState)
    (hs : PrimFifoXBridgeCleanInv s) :
    primFifoXBridgeOutToFifo (primFifoXBridgeOutput s) =
      Gen.PrimFifoD2.out (primFifoXShadowToGState s) := by
  let g := primFifoXShadowToGState s
  let b := !((primFifoXShadowToGState s).wptr ==
      (primFifoXShadowToGState s).rptr) &&
    !(primFifoXShadowToGState s).underRst
  let lane : Fin 2 :=
    ⟨g.rptr.toNat % 2, Nat.mod_lt _ (by decide)⟩
  have hbvalid : primFifoXBridgeBitBool (primFifoXBridgeOutput s).outValid = b := by
    rw [outValid_decode s hs.1]
    exact bitBool_bool4 b
  have hready : primFifoXBridgeBitBool (primFifoXBridgeOutput s).inReady =
      (!((primFifoXShadowToGState s).wptr ==
          (primFifoXShadowToGState s).rptr + 2) &&
        !(primFifoXShadowToGState s).underRst) := by
    rw [inReady_decode s hs.1]
    exact bitBool_bool4 _
  have hdata :
      (if primFifoXBridgeBitBool (primFifoXBridgeOutput s).outValid then
          some (primFifoXWordToBitVec8 (primFifoXBridgeOutput s).outData)
        else none) =
      (if b then some (g.mem lane) else none) := by
    rw [hbvalid]
    cases hb : b
    · simp
    · simp only [↓reduceIte, Option.some.injEq]
      have hvalidOne : (primFifoXBridgeOutput s).outValid = .one := by
        rw [outValid_decode s hs.1]
        change primFifoBool4 b = .one
        rw [hb]
        rfl
      have hfun : (primFifoXBridgeOutput s).outData = s.mem lane := by
        funext bit
        change mux4 (primFifoXBridgeOutput s).outValid
          (primFifoXBridgeReadBit s bit) .zero = s.mem lane bit
        rw [hvalidOne]
        rw [readBit_eq_mem_lane s bit hs.1.2.1]
        rfl
      rw [hfun]
      rfl
  unfold primFifoXBridgeOutToFifo Gen.PrimFifoD2.out
  simp only [FifoOutput.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · exact hbvalid
  · exact hdata
  · exact hready

private lemma validPtrs_step_true (g : Gen.PrimFifoD2.GState)
    (i : FifoInput (BitVec 8))
    (hv : primFifoXBridgeValidPtrs g) :
    primFifoXBridgeValidPtrs (Gen.PrimFifoD2.step g true i) := by
  unfold primFifoXBridgeValidPtrs at hv ⊢
  unfold Gen.PrimFifoD2.step
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases hv with h | h | h
  · rw [h]
    rcases bitvec2_cases g.rptr with hw | hw | hw | hw <;>
      rw [hw] <;> (simp; split_ifs <;> simp_all)
  · rw [h]
    rcases bitvec2_cases g.rptr with hw | hw | hw | hw <;>
      rw [hw] <;> (simp; split_ifs <;> simp_all)
  · rw [h]
    rcases bitvec2_cases g.rptr with hw | hw | hw | hw <;>
      rw [hw] <;> (simp; split_ifs <;> simp_all)

private lemma occ_step_subset (g : Gen.PrimFifoD2.GState)
    (i : FifoInput (BitVec 8))
    (hv : primFifoXBridgeValidPtrs g) (lane : Fin 2)
    (h : primFifoXBridgeOccupied (Gen.PrimFifoD2.step g true i) lane) :
    primFifoXBridgeOccupied g lane ∨
      (((i.inValid && (!(g.wptr == g.rptr + 2)) && (!g.underRst)) = true) ∧
        lane.val = g.wptr.toNat % 2) := by
  rcases g with ⟨gw, gr, gu, gm⟩
  rcases i with ⟨iv, idata, ordy⟩
  simp only [primFifoXBridgeValidPtrs] at hv
  simp only [primFifoXBridgeOccupied, Gen.PrimFifoD2.step,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
  rcases hv with hv | hv | hv
  · rw [hv] at h ⊢
    rcases bitvec2_cases gr with hw | hw | hw | hw <;>
      rw [hw] <;>
      rcases fin2_cases lane with hl | hl <;>
      rw [hl] <;>
      cases iv <;> cases ordy <;> cases gu <;>
      simp_all
  · rw [hv] at h ⊢
    rcases bitvec2_cases gr with hw | hw | hw | hw <;>
      rw [hw] <;>
      rcases fin2_cases lane with hl | hl <;>
      rw [hl] <;>
      cases iv <;> cases ordy <;> cases gu <;>
      simp_all
  · rw [hv] at h ⊢
    rcases bitvec2_cases gr with hw | hw | hw | hw <;>
      rw [hw] <;>
      rcases fin2_cases lane with hl | hl <;>
      rw [hl] <;>
      cases iv <;> cases ordy <;> cases gu <;>
      simp_all

private lemma shadow_step_one_eq (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8)) :
    primFifoXShadowStep s .one i =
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
            (s.mem lane bit) } := by
  unfold primFifoXShadowStep
  simp

private lemma step_mem_decode (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8))
    (hptr : primFifoXBridgePointersKnown s) (lane : Fin 2) (bit : Fin 8) :
    (primFifoXShadowStep s .one i).mem lane bit =
      mux4 (primFifoBool4
          (i.inValid &&
            (!((primFifoXShadowToGState s).wptr ==
              (primFifoXShadowToGState s).rptr + 2)) &&
            (!(primFifoXShadowToGState s).underRst)))
        (mux4 (primFifoEq4 (s.wptr 0) (primFifoFin2Bit4 lane))
          (primFifoBool4 (i.inData.getLsbD bit.val))
          (s.mem lane bit))
        (s.mem lane bit) := by
  rw [shadow_step_one_eq]
  dsimp only
  rw [push_decode s i hptr]

private lemma step_mem_written (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8))
    (hptr : primFifoXBridgePointersKnown s) (lane : Fin 2) (bit : Fin 8)
    (hpush :
      (i.inValid &&
        (!((primFifoXShadowToGState s).wptr ==
          (primFifoXShadowToGState s).rptr + 2)) &&
        (!(primFifoXShadowToGState s).underRst)) = true)
    (hlane : lane.val = (primFifoXShadowToGState s).wptr.toNat % 2) :
    (primFifoXShadowStep s .one i).mem lane bit =
      primFifoBool4 (i.inData.getLsbD bit.val) := by
  rw [step_mem_decode s i hptr]
  rw [hpush]
  rw [eq4_wptr0_lane_known s.wptr hptr.1 lane]
  have hl : decide (lane.val =
      (primFifoXVec2ToBitVec2 s.wptr).toNat % 2) = true := by
    rw [decide_eq_true_eq]
    exact hlane
  rw [hl]
  rfl

private lemma step_mem_unchanged (s : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8))
    (hptr : primFifoXBridgePointersKnown s) (lane : Fin 2) (bit : Fin 8)
    (hnot : ¬ ((i.inValid &&
        (!((primFifoXShadowToGState s).wptr ==
          (primFifoXShadowToGState s).rptr + 2)) &&
        (!(primFifoXShadowToGState s).underRst)) = true ∧
      lane.val = (primFifoXShadowToGState s).wptr.toNat % 2)) :
    (primFifoXShadowStep s .one i).mem lane bit = s.mem lane bit := by
  rw [step_mem_decode s i hptr]
  set b := (i.inValid &&
    (!((primFifoXShadowToGState s).wptr ==
      (primFifoXShadowToGState s).rptr + 2)) &&
    (!(primFifoXShadowToGState s).underRst))
  cases hb : b
  · simp [primFifoBool4, mux4]
  · simp only [primFifoBool4, ↓reduceIte]
    rw [eq4_wptr0_lane_known s.wptr hptr.1 lane]
    have hfalse : decide (lane.val =
        (primFifoXVec2ToBitVec2 s.wptr).toNat % 2) = false := by
      rw [decide_eq_false_iff_not]
      intro heq
      exact hnot ⟨by simpa [b] using hb, heq⟩
    rw [hfalse]
    rfl

private lemma reset_step_clean_inv (s0 : PrimFifoXShadowState)
    (i : FifoInput (BitVec 8)) :
    PrimFifoXBridgeCleanInv (primFifoXShadowStep s0 .zero i) := by
  have hstep : primFifoXShadowStep s0 .zero i =
      { wptr := primFifoD2WptrArst
        rptr := primFifoD2RptrArst
        underRst := primFifoD2UnderRstArst
        mem := s0.mem } := by
    unfold primFifoXShadowStep
    rfl
  rw [hstep]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k; exact Or.inl rfl
    · intro k; exact Or.inl rfl
    · exact Or.inr rfl
  · unfold primFifoXBridgeValidPtrs
    left
    simp [primFifoXShadowToGState, primFifoXVec2ToBitVec2, primFifoXBitNat,
      primFifoD2WptrArst, primFifoD2RptrArst]
  · intro lane bit hocc
    simp [primFifoXBridgeOccupied, primFifoXShadowToGState,
      primFifoXVec2ToBitVec2, primFifoXBitNat,
      primFifoD2WptrArst, primFifoD2RptrArst] at hocc

theorem primFifoXBridge_clean_inv_after_reset
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (h0 : (inp 0).rst_n = .zero) :
    PrimFifoXBridgeCleanInv (primFifoXBridgeRun s0 inp 1) := by
  change PrimFifoXBridgeCleanInv
    (primFifoXShadowStep s0 (inp 0).rst_n (inp 0).inp)
  rw [h0]
  exact reset_step_clean_inv s0 (inp 0).inp

theorem primFifoXBridge_clean_inv_step
    (s : PrimFifoXShadowState) (i : PrimFifoXBridgeInput)
    (hs : PrimFifoXBridgeCleanInv s)
    (hreset : i.rst_n = .zero ∨ i.rst_n = .one) :
    PrimFifoXBridgeCleanInv (primFifoXShadowStep s i.rst_n i.inp) := by
  rcases hreset with hz | ho
  · rw [hz]
    exact reset_step_clean_inv s i.inp
  · rw [ho]
    have hpk : primFifoXBridgePointersKnown s := hs.1
    have hpush4 := push_decode s i.inp hpk
    have hpop4 := pop_decode s i.inp hpk
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro k
        rw [shadow_step_one_eq]
        dsimp only
        rw [hpush4]
        exact mux4_known_cond (bool4_known _) (inc2Vec_known hpk.1 k) (hpk.1 k)
      · intro k
        rw [shadow_step_one_eq]
        dsimp only
        rw [hpop4]
        exact mux4_known_cond (bool4_known _) (inc2Vec_known hpk.2.1 k) (hpk.2.1 k)
      · rw [shadow_step_one_eq]
        dsimp only
        exact Or.inl rfl
    · have hsp := step_pointers_eq s i.inp hpk
      unfold primFifoXBridgeValidPtrs
      rw [hsp.1, hsp.2.1]
      exact validPtrs_step_true (primFifoXShadowToGState s) i.inp hs.2.1
    · intro lane bit hocc
      have hsp := step_pointers_eq s i.inp hpk
      have hoccStep :
          primFifoXBridgeOccupied
            (Gen.PrimFifoD2.step (primFifoXShadowToGState s) true i.inp)
            lane := by
        unfold primFifoXBridgeOccupied at hocc ⊢
        rw [hsp.1, hsp.2.1] at hocc
        exact hocc
      have hsubset := occ_step_subset (primFifoXShadowToGState s)
        i.inp hs.2.1 lane hoccStep
      by_cases hwr :
          ((i.inp.inValid &&
            (!((primFifoXShadowToGState s).wptr ==
              (primFifoXShadowToGState s).rptr + 2)) &&
            (!(primFifoXShadowToGState s).underRst)) = true ∧
            lane.val = (primFifoXShadowToGState s).wptr.toNat % 2)
      · rw [step_mem_written s i.inp hpk lane bit hwr.1 hwr.2]
        exact bool4_known _
      · rw [step_mem_unchanged s i.inp hpk lane bit hwr]
        rcases hsubset with hOld | hNew
        · exact hs.2.2 lane bit hOld
        · exact False.elim (hwr hNew)

private lemma clean_inv_run (s0 : PrimFifoXShadowState)
    (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    ∀ t, 1 ≤ t → PrimFifoXBridgeCleanInv (primFifoXBridgeRun s0 inp t) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ n ih =>
      intro ht
      cases n with
      | zero =>
          change PrimFifoXBridgeCleanInv
            (primFifoXShadowStep s0 (inp 0).rst_n (inp 0).inp)
          rw [hclean.1]
          exact reset_step_clean_inv s0 (inp 0).inp
      | succ m =>
          have hprev : PrimFifoXBridgeCleanInv
              (primFifoXBridgeRun s0 inp (m + 1)) := by
            have h := ih (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
          have hres := hclean.2 (m + 1)
          change PrimFifoXBridgeCleanInv
            (primFifoXShadowStep (primFifoXBridgeRun s0 inp (m + 1))
              (inp (m + 1)).rst_n (inp (m + 1)).inp)
          exact primFifoXBridge_clean_inv_step
            (primFifoXBridgeRun s0 inp (m + 1)) (inp (m + 1)) hprev hres

theorem primFifoXBridge_clean_reset_output_known
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    ∀ t, 1 ≤ t →
      primFifoXBridgeOutKnown
        (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t)) := by
  intro t ht
  exact output_known_of_clean_inv _ (clean_inv_run s0 inp hclean t ht)

theorem primFifoXBridge_clean_out_compatible
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    ∀ t, 1 ≤ t →
      primFifoXBridgeOutToFifo
          (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t)) =
        Gen.PrimFifoD2.out
          (primFifoXShadowToGState (primFifoXBridgeRun s0 inp t)) := by
  intro t ht
  exact output_compatible_of_clean_inv _ (clean_inv_run s0 inp hclean t ht)

theorem primFifoXBridge_clean_recovery
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    (∀ t, 1 ≤ t →
      primFifoXBridgeOutKnown
        (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t))) ∧
    (∀ t, 1 ≤ t →
      primFifoXBridgeOutToFifo
          (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t)) =
        Gen.PrimFifoD2.out
          (primFifoXShadowToGState (primFifoXBridgeRun s0 inp t))) := by
  exact ⟨primFifoXBridge_clean_reset_output_known s0 inp hclean,
    primFifoXBridge_clean_out_compatible s0 inp hclean⟩

theorem primFifoXBridge_unknown_reset_obs_failure
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hbad : (inp 0).rst_n = .x) :
    primFifoXBridgeObs
      (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp 1)) = 1 := by
  have hrun : primFifoXBridgeRun s0 inp 1 =
      primFifoXShadowStep s0 .x (inp 0).inp := by
    change primFifoXShadowStep s0 (inp 0).rst_n (inp 0).inp = _
    rw [hbad]
  rw [hrun]
  have houtValid :
      (primFifoXBridgeOutput
        (primFifoXShadowStep s0 .x (inp 0).inp)).outValid = .x := by
    simp [primFifoXBridgeOutput, primFifoXShadowStep, primFifoEq2Vec,
      primFifoEq4, primFifoXor4, and4, or4, not4, mux4, primFifoPlusTwoVec]
  have hnot : ¬ primFifoXBridgeOutKnown
      (primFifoXBridgeOutput (primFifoXShadowStep s0 .x (inp 0).inp)) := by
    intro ho
    have hval := ho.1
    rw [houtValid] at hval
    rcases hval with h | h <;> simp at h
  unfold primFifoXBridgeObs
  simp [hnot]

end SilicaMine.Spec
