/-
Generic `∀ N` kernel library for the documented-shim, commit-pinned OpenTitan
`prim_arbiter_ppc` (source pin lowRISC/opentitan d1ab82dc, no new pin here).

This module is authored at Stage 3 for issue #66 / `prim-arbiter-ppc-generic-n`.
It deliberately contains NO import of, and NO reference to, the per-N
generated-model links (`primArbiterPpc_mask_top_step` for N=4,
`primArbiterPpcN8MaskTopStep` for N=8): the first lemma below is proved by a
generic prefix-OR argument over `Fin N`, so it cannot collapse into a
re-instantiation of those frozen finite-state theorems.

Scope: closed-form algorithm model over `Fin N` only.  The per-N netlist
bridges, the disjunctive rank step, bounded response and the abstract liveness
transfer belong to later layers of the blueprint.  No `native_decide`, no
proof holes or placeholders, no custom axiom; all kernel proofs use plain
computation.
-/

import Mathlib
import SilicaMine.Protocol.RoundRobinArbiter
import SilicaMine.Spec.Gen.PrimArbiterPpcN4
import SilicaMine.Spec.YosysPrimArbiterPpc
import SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0
import SilicaMine.Spec.YosysPrimArbiterPpcN8Base
import SilicaMine.Spec.YosysPrimArbiterPpcN8MaskLink

set_option autoImplicit false

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace SilicaMine.Spec.PpcArbiterGeneric

/-- The sole rotating-mask register plus the held winner index. -/
structure PpcState (N : Nat) [NeZero N] where
  /-- Top-closed priority mask. -/
  mask : BitVec N
  /-- Held leading-one index (needed by the later backpressure bridge). -/
  idx : Fin N

/-- Combinational observables of the generic block. -/
structure PpcOut (N : Nat) [NeZero N] where
  /-- `gnt.getLsbD i` grants requester `i`; one-hot-or-zero. -/
  gnt : BitVec N
  /-- Leading-one index of the winner. -/
  idx : Fin N

/-- Top-closed mask: an asserted bit is followed by an asserted bit.
For `N <= 1` the quantifier over `Fin (N - 1)` is empty, hence trivial. -/
def ppcMaskTop (N : Nat) (m : BitVec N) : Prop :=
  ∀ i : Fin (N - 1), m.getLsbD i.val = true → m.getLsbD (i.val + 1) = true

/-- Masked request; a zero mask lets the raw request through. -/
def arbReq (N : Nat) [NeZero N] (mask : BitVec N) (req : BitVec N) : BitVec N :=
  let masked := mask &&& req
  if masked = 0 then req else masked

/-- Prefix OR of `a`: `ppc[i] = OR_{j <= i} a[j]`, little endian.
The existential is over the finite type `Fin N`, so `decide` is kernel
computation, not a solver or `native_decide`. -/
def ppcPrefix (N : Nat) [NeZero N] (a : BitVec N) : BitVec N :=
  BitVec.ofFnLE (fun i : Fin N =>
    decide (∃ j : Fin N, j.val ≤ i.val ∧ a.getLsbD j.val = true))

/-- `winner = ppc ^^^ (ppc <<< 1)`, one-hot-or-zero. -/
def ppcWinner (N : Nat) [NeZero N] (a : BitVec N) : BitVec N :=
  let p := ppcPrefix N a
  p ^^^ (p <<< 1)

/-- On acceptance the prefix-OR word shifts left; under backpressure it is
held whole; with no request the mask is held. -/
def maskNext (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N)
    (ready : Bool) : BitVec N :=
  let p := ppcPrefix N (arbReq N s.mask req)
  if req != 0 && ready then p <<< 1
  else if req != 0 && !ready then p
  else s.mask

/-- Active-low asynchronous reset, then one closed-form clock edge. -/
def ppcStep (N : Nat) [NeZero N] (s : PpcState N) (rst_n : Bool) (req : BitVec N)
    (ready : Bool) : PpcState N :=
  { mask := if rst_n then maskNext N s req ready else 0
    idx := s.idx }

/-- Combinational decode at the current state. -/
def ppcOut (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) : PpcOut N :=
  { gnt := ppcWinner N (arbReq N s.mask req)
    idx := s.idx }

/-- Explanatory rank certificate (not a kernel termination measure). -/
def ppcRank (N : Nat) [NeZero N] (m : BitVec N) (i : Fin N) : Nat :=
  (i.val + (BitVec.cpop m).toNat) % N

/-- Constant-input run used by the later bounded-response theorem. -/
def ppcRun (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) : Nat → PpcState N
  | 0 => s
  | k + 1 => ppcStep N (ppcRun N s req k) true req true

/-! ## Leaf lemmas: prefix OR is top-closed, and so is its left shift. -/

/-- Bit access of the generic prefix OR (leaf of the Fin N argument). -/
lemma ppcPrefix_getLsbD (N : Nat) [NeZero N] (a : BitVec N) (i : Fin N) :
    (ppcPrefix N a).getLsbD i.val =
      decide (∃ j : Fin N, j.val ≤ i.val ∧ a.getLsbD j.val = true) := by
  simp [ppcPrefix, i.isLt]

/-- A prefix OR has no holes: `ppc[i]` implies `ppc[i+1]` for all `i : Fin (N-1)`.
The proof transports the witnessing index `j <= i` to `j <= i+1`; this is the
Fin N prefix-OR induction required by the blueprint (F1). -/
lemma ppcPrefix_top (N : Nat) [NeZero N] (a : BitVec N) :
    ppcMaskTop N (ppcPrefix N a) := by
  intro i hi
  have hlt : i.val + 1 < N := by omega
  rw [ppcPrefix_getLsbD N a ⟨i.val, by omega⟩] at hi
  rw [ppcPrefix_getLsbD N a ⟨i.val + 1, hlt⟩]
  simp only [decide_eq_true_eq] at hi ⊢
  rcases hi with ⟨j, hjle, hj⟩
  exact ⟨j, by omega, hj⟩

/-- `(ppc <<< 1)[0] = false` and `(ppc <<< 1)[i+1] = ppc[i]`; top-closedness
of `ppc` therefore transfers to the rotated word. -/
lemma ppcPrefix_shift_top (N : Nat) [NeZero N] (a : BitVec N) :
    ppcMaskTop N (ppcPrefix N a <<< 1) := by
  intro i hi
  rw [BitVec.getLsbD_shiftLeft] at hi ⊢
  by_cases h0 : i.val = 0
  · simp [h0] at hi
  · have hi' : (ppcPrefix N a).getLsbD (i.val - 1) = true := by
      simpa [h0, show i.val < N by omega, show ¬ i.val < 1 by omega,
        show i.val + 1 < N by omega] using hi
    have hstep := ppcPrefix_top N a ⟨i.val - 1, by omega⟩ hi'
    have hs : i.val - 1 + 1 = i.val := Nat.sub_add_cancel (by omega)
    simpa [hs, show i.val + 1 < N by omega, show ¬ i.val + 1 < 1 by omega] using hstep

/-- **Frozen first lemma (issue #66).**  One `ppcStep` preserves the top-closed
mask invariant, for every `N` with `[NeZero N]` and any `ready` value.  The
three control-flow cases are: accept (`ppc <<< 1`, handled by
`ppcPrefix_shift_top`), backpressure (`ppc`, handled by `ppcPrefix_top`), and
no request (`s.mask`, handled by the hypothesis).  No per-N generated theorem
is used in this proof. -/
theorem ppcMaskTop_step (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) (ready : Bool)
    (hM : ppcMaskTop N s.mask) :
    ppcMaskTop N (ppcStep N s true req ready).mask := by
  simp only [ppcStep, maskNext, ↓reduceIte]
  split_ifs
  · exact ppcPrefix_shift_top N (arbReq N s.mask req)
  · exact ppcPrefix_top N (arbReq N s.mask req)
  · exact hM


/-! ## Generic top-closed mask / prefix-OR arithmetic over `Fin N` -/

def onesFrom (N t : Nat) : BitVec N :=
  BitVec.ofFnLE (fun j : Fin N => decide (t ≤ j.val))

lemma onesFrom_get (N t : Nat) (j : Fin N) :
    (onesFrom N t).getLsbD j.val = decide (t ≤ j.val) := by
  simp [onesFrom, j.isLt]

lemma onesFrom_cons (n t : Nat) :
    onesFrom (n + 1) t = BitVec.cons (decide (t ≤ n)) (onesFrom n t) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [onesFrom, BitVec.getLsbD_ofFnLE, BitVec.getLsbD_cons]
  by_cases h : j = n
  · subst j
    simp
  · have hlt : j < n := by omega
    have hnlt : j < n + 1 := by omega
    simp [h, hlt, hnlt]

lemma onesFrom_concat_false (n t : Nat) (ht : t ≤ n) :
    (onesFrom n t).concat false = onesFrom (n + 1) (t + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h0 : j = 0
  · subst j
    rw [BitVec.getLsbD_concat]
    simp
    rw [← BitVec.getLsbD_eq_getElem (by omega : 0 < n + 1)]
    rw [onesFrom_get (n + 1) (t + 1) ⟨0, by omega⟩]
    simp
  · rw [BitVec.getLsbD_concat]
    simp [h0]
    have hjpos : 0 < j := Nat.pos_of_ne_zero h0
    rw [onesFrom_get n t ⟨j - 1, by omega⟩]
    rw [onesFrom_get (n + 1) (t + 1) ⟨j, hj⟩]
    simp [show t + 1 ≤ j ↔ t ≤ j - 1 by omega]

lemma onesFrom_allOnes_zero (n : Nat) : onesFrom n 0 = BitVec.allOnes n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [onesFrom_get n 0 ⟨j, hj⟩]
  simp [BitVec.getLsbD_allOnes, hj]

lemma cpopNatRec_of_all_false {w : Nat} {x : BitVec w} {n acc : Nat}
    (h : ∀ j : Nat, j < n → x.getLsbD j = false) :
    x.cpopNatRec n acc = acc := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
      rw [BitVec.cpopNatRec_succ]
      have hn : x.getLsbD n = false := h n (by omega)
      rw [hn]
      simp
      exact ih (acc := acc) (by intro j hj; exact h j (by omega))

lemma cpopNatRec_onesFrom (n t acc : Nat) (ht : t ≤ n) :
    (onesFrom n t).cpopNatRec n acc = acc + (n - t) := by
  induction n generalizing t acc with
  | zero => simp
  | succ n ih =>
      by_cases htn : t ≤ n
      · rw [onesFrom_cons]
        rw [BitVec.cpopNatRec_cons_of_lt (by omega)]
        have htrue : decide (t ≤ n) = true := by simp [htn]
        rw [htrue]
        simp
        rw [ih t acc htn]
        omega
      · have ht_eq : t = n + 1 := by omega
        subst t
        have hzero : onesFrom (n + 1) (n + 1) = 0 := by
          apply BitVec.eq_of_getLsbD_eq
          intro j hj
          rw [onesFrom_get (n + 1) (n + 1) ⟨j, hj⟩]
          simp [show ¬ n + 1 ≤ j by omega]
        rw [hzero]
        simp

lemma cpop_onesFrom (n t : Nat) (ht : t ≤ n) :
    (onesFrom n t).cpop.toNat = n - t := by
  rw [BitVec.toNat_cpop]
  simpa using cpopNatRec_onesFrom n t 0 ht

lemma toNat_cpop_concat (n : Nat) (x : BitVec n) (b : Bool) :
    (x.concat b).cpop.toNat = b.toNat + x.cpop.toNat := by
  rw [BitVec.toNat_cpop, BitVec.toNat_cpop]
  rw [BitVec.cpopNatRec_concat_of_lt (by omega)]
  simp

lemma topClosed_zero_true_allOnes (n : Nat) [NeZero n] (x : BitVec n)
    (hx : ppcMaskTop n x) (hx0 : x.getLsbD 0 = true) :
    x = BitVec.allOnes n := by
  have hall : ∀ k : Nat, k < n → x.getLsbD k = true := by
    intro k hk
    induction k with
    | zero => exact hx0
    | succ k ih =>
        have hklt : k < n - 1 := by omega
        exact hx ⟨k, hklt⟩ (ih (by omega))
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hall j hj]
  simp [BitVec.getLsbD_allOnes, hj]

lemma decomp_concat (n : Nat) (m : BitVec (n + 2)) :
    m = (BitVec.extractLsb (n + 1) 1 m).concat (m.getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_concat]
  by_cases h0 : j = 0
  · subst j
    simp
  · have hjpos : 0 < j := Nat.pos_of_ne_zero h0
    simp [h0]
    simp [BitVec.getLsbD_extractLsb, show j - 1 < (n + 1) - 1 + 1 by omega,
      show 1 + (j - 1) = j by omega, show j ≤ n + 1 by omega]

lemma topClosed_eq_onesFrom (N : Nat) [NeZero N] (m : BitVec N) (hM : ppcMaskTop N m) :
    m = onesFrom N (N - m.cpop.toNat) := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      cases n with
      | zero =>
          rcases m with ⟨v⟩
          fin_cases v <;> decide +revert
      | succ n' =>
          let x : BitVec (n' + 1) := BitVec.extractLsb (n' + 1) 1 m
          let b : Bool := m.getLsbD 0
          have hm : m = x.concat b := decomp_concat n' m
          have hxTop : ppcMaskTop (n' + 1) x := by
            intro i hi
            have hi' : m.getLsbD (i.val + 1) = true := by
              simpa [x, BitVec.getLsbD_extractLsb, show i.val < (n' + 1) - 1 + 1 by omega, show 1 + i.val = i.val + 1 by omega] using hi
            have hout := hM ⟨i.val + 1, by omega⟩ hi'
            simpa [x, BitVec.getLsbD_extractLsb, show i.val + 1 < (n' + 1) - 1 + 1 by omega,
              show 1 + (i.val + 1) = i.val + 2 by omega] using hout
          have hb0 : b = true → x.getLsbD 0 = true := by
            intro hb
            have hout := hM ⟨0, by omega⟩ hb
            simpa [x, b, BitVec.getLsbD_extractLsb, show 0 < (n' + 1) - 1 + 1 by omega] using hout
          haveI : NeZero (n' + 1) := ⟨by omega⟩
          have hxIH := topClosed_eq_onesFrom (n' + 1) x hxTop
          have hcxle : x.cpop.toNat ≤ n' + 1 := BitVec.toNat_cpop_le x
          by_cases hb : b = true
          · have hxones : x = BitVec.allOnes (n' + 1) := topClosed_zero_true_allOnes (n' + 1) x hxTop (hb0 hb)
            have hcx : x.cpop.toNat = n' + 1 := by
              rw [hxones, BitVec.cpop_allOnes]
              simp
            rw [hm, hb, hxones]
            rw [toNat_cpop_concat]
            simp [BitVec.cpop_allOnes]
            rw [onesFrom_allOnes_zero]
            apply BitVec.eq_of_getLsbD_eq
            intro j hj
            rw [BitVec.getLsbD_concat]
            by_cases h0 : j = 0
            · subst j
              simp
            · have hjle : j ≤ n' + 1 := by omega
              simp only [h0, ↓reduceIte, BitVec.getLsbD_allOnes]
              simp [hjle]
          · have hbf : b = false := by
              cases hb' : b
              · rfl
              · exact False.elim (hb hb')
            rw [hm, hbf, hxIH]
            have hc : ((onesFrom (n' + 1) (n' + 1 - x.cpop.toNat)).concat false).cpop.toNat =
                x.cpop.toNat := by
              rw [toNat_cpop_concat]
              rw [cpop_onesFrom (n' + 1) (n' + 1 - x.cpop.toNat) (by omega)]
              simp
              omega
            rw [hc]
            rw [onesFrom_concat_false (n' + 1) (n' + 1 - x.cpop.toNat) (by omega)]
            congr 1
            omega


lemma exists_getLsbD_of_ne_zero (N : Nat) (x : BitVec N) (hx : x ≠ 0) :
    ∃ n : Nat, n < N ∧ x.getLsbD n = true := by
  by_contra h
  apply hx
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases ht : x.getLsbD j = true
  · exact False.elim (h ⟨j, hj, ht⟩)
  · simpa using ht

lemma decide_eq_decide_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · have hq : q := h.mp hp
    simp [hp, hq]
  · have hq : ¬ q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

lemma ppcPrefix_eq_onesFrom_of_min (N : Nat) [NeZero N] (a : BitVec N) (w : Fin N)
    (hw : a.getLsbD w.val = true)
    (hmin : ∀ j : Fin N, a.getLsbD j.val = true → w.val ≤ j.val) :
    ppcPrefix N a = onesFrom N w.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [ppcPrefix_getLsbD N a ⟨j, hj⟩, onesFrom_get N w.val ⟨j, hj⟩]
  apply decide_eq_decide_of_iff
  constructor
  · intro h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨k, hk, hka⟩
    exact le_trans (hmin ⟨k, by omega⟩ hka) hk
  · intro h
    simp only [decide_eq_true_eq] at h ⊢
    exact ⟨w, h, hw⟩

lemma onesFrom_shiftLeft_one (N t : Nat) (ht : t < N) :
    onesFrom N t <<< 1 = onesFrom N (t + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_shiftLeft, onesFrom_get N (t + 1) ⟨j, hj⟩]
  have hltN : j < N := hj
  by_cases h0 : j = 0
  · subst j
    simp [onesFrom_get N t ⟨0, by omega⟩]
  · have hiff : (t ≤ j - 1) ↔ t + 1 ≤ j := by omega
    have hdec : decide (t ≤ j - 1) = decide (t + 1 ≤ j) :=
      decide_eq_decide_of_iff hiff
    rw [onesFrom_get N t ⟨j - 1, by omega⟩]
    rw [hdec]
    simp [hltN, show ¬ j < 1 by omega]

lemma onesFrom_xor_shift_bit (N w i : Nat) (hw : w < N) (hi : i < N) :
    (decide (w ≤ i) ^^ (decide (i < N) && !decide (i < 1) && decide (w ≤ i - 1))) =
      decide (i = w) := by
  by_cases hz : i = 0
  · subst i
    simp
    omega
  · have hpos : 0 < i := Nat.pos_of_ne_zero hz
    have hiff : (w ≤ i - 1) ↔ w < i := by omega
    by_cases hwle : w ≤ i
    · by_cases hwlt : w < i
      · have ht : decide (w ≤ i - 1) = true := by simp [hiff.mpr hwlt]
        simp [hwle, hi, ht, hz, show ¬ i = w by omega]
      · have hweq : w = i := by omega
        subst w
        have hf : decide (i ≤ i - 1) = false := by simp [hpos]
        simp [hz, hi, hf, hpos]
    · have hf : decide (w ≤ i - 1) = false := by simp [show ¬ w ≤ i - 1 by omega]
      simp [hwle, hz, hi, hf, show ¬ i = w by omega]

lemma ppcWinner_get_eq (N : Nat) [NeZero N] (a : BitVec N) (w : Fin N)
    (hw : a.getLsbD w.val = true)
    (hmin : ∀ j : Fin N, a.getLsbD j.val = true → w.val ≤ j.val)
    (i : Fin N) :
    (ppcWinner N a).getLsbD i.val = true ↔ i.val = w.val := by
  have hpref : ppcPrefix N a = onesFrom N w.val :=
    ppcPrefix_eq_onesFrom_of_min N a w hw hmin
  have hbool : (ppcWinner N a).getLsbD i.val = decide (i.val = w.val) := by
    rw [ppcWinner, hpref]
    simp only [BitVec.getLsbD_xor]
    rw [BitVec.getLsbD_shiftLeft]
    rw [onesFrom_get N w.val i]
    have hshift : (onesFrom N w.val).getLsbD (i.val - 1) = decide (w.val ≤ i.val - 1) := by
      rw [onesFrom_get N w.val ⟨i.val - 1, by omega⟩]
    rw [hshift]
    exact onesFrom_xor_shift_bit N w.val i.val w.isLt i.isLt
  rw [hbool]
  simp

lemma mod_add_sub_ge (N i t : Nat) (hN : 0 < N) (hi : i < N) (ht : t ≤ N) (hit : t ≤ i) :
    (i + (N - t)) % N = i - t := by
  have hsum : i + (N - t) = (i - t) + N := by omega
  rw [hsum]
  simp [Nat.mod_eq_of_lt (by omega : i - t < N)]

lemma mod_add_sub_lt (N i t : Nat) (hN : 0 < N) (hi : i < t) (ht : t ≤ N) :
    (i + (N - t)) % N = i + (N - t) := by
  exact Nat.mod_eq_of_lt (by omega)

/-! ## Layer 3: disjunctive rank step and bounded response -/

theorem ppcRank_step (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) (i : Fin N)
    (hM : ppcMaskTop N s.mask) (hi : req.getLsbD i.val = true) :
    (ppcOut N s req).gnt.getLsbD i.val = true ∨
      ppcRank N (ppcStep N s true req true).mask i < ppcRank N s.mask i := by
  let a := arbReq N s.mask req
  have hreqne : req ≠ 0 := by
    intro hzero
    subst req
    simp at hi
  have ha_ne : a ≠ 0 := by
    by_cases hm : s.mask &&& req = 0
    · have ha_eq : a = req := by
        dsimp [a, arbReq]
        split_ifs with h'
        · rfl
        · exact False.elim (h' hm)
      intro ha0
      exact hreqne (by simpa [ha_eq] using ha0)
    · have ha_eq : a = s.mask &&& req := by
        dsimp [a, arbReq]
        split_ifs with h'
        · exact False.elim (hm h')
        · rfl
      intro ha0
      exact hm (by simpa [ha_eq] using ha0)
  have hA : ∃ n : Nat, n < N ∧ a.getLsbD n = true :=
    exists_getLsbD_of_ne_zero N a ha_ne
  let wN : Nat := Nat.find hA
  have hwspec : wN < N ∧ a.getLsbD wN = true := Nat.find_spec hA
  let w : Fin N := ⟨wN, hwspec.1⟩
  have hw : a.getLsbD w.val = true := hwspec.2
  have hmin : ∀ j : Fin N, a.getLsbD j.val = true → w.val ≤ j.val := by
    intro j hj
    exact Nat.find_min' hA ⟨j.isLt, hj⟩
  by_cases hgnt : (ppcOut N s req).gnt.getLsbD i.val = true
  · exact Or.inl hgnt
  · right
    have hpref : ppcPrefix N a = onesFrom N w.val :=
      ppcPrefix_eq_onesFrom_of_min N a w hw hmin
    have hgnt_eq : (ppcOut N s req).gnt.getLsbD i.val = (ppcWinner N a).getLsbD i.val := by
      simp [ppcOut, a]
    have hgnt_iff := ppcWinner_get_eq N a w hw hmin i
    have hwi : i.val ≠ w.val := by
      intro heq
      exact hgnt (by rw [hgnt_eq]; exact hgnt_iff.mpr heq)
    have htopM : s.mask = onesFrom N (N - s.mask.cpop.toNat) := topClosed_eq_onesFrom N s.mask hM
    let t : Nat := N - s.mask.cpop.toNat
    have hmask_eq : s.mask = onesFrom N t := htopM
    have ht_le : t ≤ N := by omega
    have hcop_mask : s.mask.cpop.toNat = N - t := by
      rw [hmask_eq]
      exact cpop_onesFrom N t ht_le
    have hreqne_bool : (req != 0) = true := by
      simpa using hreqne
    have hmasknext : (ppcStep N s true req true).mask = onesFrom N (w.val + 1) := by
      by_cases hz : req = 0
      · exact False.elim (hreqne hz)
      · simp [ppcStep, maskNext, hz, a, hpref, onesFrom_shiftLeft_one N w.val w.isLt]
        intro hzero
        exact False.elim (hreqne hzero)
    have hcop_next : (ppcStep N s true req true).mask.cpop.toNat = N - (w.val + 1) := by
      rw [hmasknext]
      exact cpop_onesFrom N (w.val + 1) (by omega)
    have hold : ppcRank N s.mask i = (i.val + (N - t)) % N := by
      simp [ppcRank, hcop_mask]
    have hnew : ppcRank N (ppcStep N s true req true).mask i =
        (i.val + (N - (w.val + 1))) % N := by
      simp [ppcRank, hcop_next]
    rw [hold, hnew]
    have hN : 0 < N := NeZero.pos N
    by_cases hmasked : s.mask &&& req = 0
    · have ha_eq : a = req := by
        dsimp [a, arbReq]
        exact ite_eq_left hmasked
      have hi_a : a.getLsbD i.val = true := by simpa [ha_eq] using hi
      have hw_le_i : w.val ≤ i.val := hmin ⟨i.val, i.isLt⟩ hi_a
      have hw_lt_i : w.val < i.val := by omega
      have hreq_lt_t : ∀ j : Fin N, req.getLsbD j.val = true → j.val < t := by
        intro j hj
        by_contra hjge
        have hmaskj : s.mask.getLsbD j.val = true := by
          rw [hmask_eq, onesFrom_get N t j]
          exact decide_eq_true_eq.mpr (by omega)
        have hnz : s.mask &&& req ≠ 0 := by
          intro hz
          have hb := congrArg (fun x : BitVec N => x.getLsbD j.val) hz
          rw [BitVec.getLsbD_and, hmaskj, hj] at hb
          simp at hb
        exact hnz hmasked
      have hi_lt_t : i.val < t := hreq_lt_t i hi
      have hw_req : req.getLsbD w.val = true := by simpa [ha_eq] using hw
      rw [mod_add_sub_lt N i.val t hN hi_lt_t ht_le]
      rw [mod_add_sub_ge N i.val (w.val + 1) hN i.isLt (by omega) (by omega)]
      omega
    · have ha_eq : a = s.mask &&& req := by
        dsimp [a, arbReq]
        exact ite_eq_right hmasked
      have hwa' : (s.mask &&& req).getLsbD w.val = true := by simpa [ha_eq] using hw
      have hw_mask : s.mask.getLsbD w.val = true := by
        by_cases hm : s.mask.getLsbD w.val = true
        · exact hm
        · have hf : s.mask.getLsbD w.val = false := by
            cases hval : s.mask.getLsbD w.val
            · rfl
            · exact False.elim (hm hval)
          rw [BitVec.getLsbD_and, hf] at hwa'
          simp at hwa' 
      have ht_le_w : t ≤ w.val := by
        rw [hmask_eq, onesFrom_get N t w] at hw_mask
        exact decide_eq_true_eq.mp hw_mask
      by_cases hwlti : w.val < i.val
      · rw [mod_add_sub_ge N i.val t hN i.isLt ht_le (by omega)]
        rw [mod_add_sub_ge N i.val (w.val + 1) hN i.isLt (by omega) (by omega)]
        omega
      · have hi_lt_w : i.val < w.val := by omega
        have hia_false : a.getLsbD i.val = false := by
          cases hvi : a.getLsbD i.val
          · rfl
          · have hle : w.val ≤ i.val := hmin ⟨i.val, i.isLt⟩ hvi
            omega
        have hm_i : (s.mask &&& req).getLsbD i.val = false := by
          rw [← ha_eq]
          exact hia_false
        have hmask_i_false : s.mask.getLsbD i.val = false := by
          rw [BitVec.getLsbD_and] at hm_i
          cases hmi : s.mask.getLsbD i.val
          · rfl
          · rw [hmi, hi] at hm_i
            simp at hm_i
        have hi_lt_t : i.val < t := by
          rw [hmask_eq, onesFrom_get N t ⟨i.val, i.isLt⟩] at hmask_i_false
          exact Nat.lt_of_not_ge (decide_eq_false_iff_not.mp hmask_i_false)
        rw [mod_add_sub_lt N i.val t hN hi_lt_t ht_le]
        rw [mod_add_sub_lt N i.val (w.val + 1) hN (by omega) (by omega)]
        omega

lemma ppcRun_succ_eq (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) (k : Nat) :
    ppcRun N s req (k + 1) = ppcRun N (ppcStep N s true req true) req k := by
  induction k with
  | zero => simp [ppcRun]
  | succ k ih =>
      change ppcStep N (ppcRun N s req (k + 1)) true req true =
        ppcStep N (ppcRun N (ppcStep N s true req true) req k) true req true
      rw [ih]

lemma ppc_bounded_by_rank (N : Nat) [NeZero N] (req : BitVec N) (i : Fin N)
    (hi : req.getLsbD i.val = true) :
    ∀ r : Nat, ∀ s : PpcState N, ppcMaskTop N s.mask → ppcRank N s.mask i = r →
      ∃ k : Nat, k ≤ r ∧ (ppcOut N (ppcRun N s req k) req).gnt.getLsbD i.val = true := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro s hM hr
      by_cases hg : (ppcOut N s req).gnt.getLsbD i.val = true
      · refine ⟨0, by omega, ?_⟩
        simpa [ppcRun] using hg
      · have hstep := ppcRank_step N s req i hM hi
        have hrankdrop : ppcRank N (ppcStep N s true req true).mask i < r := by
          rw [← hr]
          exact hstep.resolve_left hg
        let s' : PpcState N := ppcStep N s true req true
        have hM' : ppcMaskTop N s'.mask := ppcMaskTop_step N s req true hM
        obtain ⟨k, hk_le, hk_gnt⟩ :=
          ih (ppcRank N s'.mask i) hrankdrop s' hM' rfl
        have hklt : k < r := lt_of_le_of_lt hk_le hrankdrop
        refine ⟨k + 1, by omega, ?_⟩
        rw [ppcRun_succ_eq]
        exact hk_gnt

theorem ppc_bounded_response (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) (i : Fin N)
    (hM : ppcMaskTop N s.mask) (hi : req.getLsbD i.val = true) :
    ∃ k : Fin (N + 1), (ppcOut N (ppcRun N s req k.val) req).gnt.getLsbD i.val = true := by
  have hrlt : ppcRank N s.mask i < N := by
    unfold ppcRank
    exact Nat.mod_lt _ (NeZero.pos N)
  obtain ⟨k, hk_le, hg⟩ :=
    ppc_bounded_by_rank N req i hi (ppcRank N s.mask i) s hM rfl
  exact ⟨⟨k, by omega⟩, hg⟩


/-! ## Layer 4: N=4 one-step bridge (observable level). -/

lemma ppcMaskTop_iff_n4 (m : BitVec 4) :
    ppcMaskTop 4 m ↔ SilicaMine.Spec.maskTopInv m := Iff.rfl

lemma ppcPrefix_eq_n4 (m req : BitVec 4) :
    ppcPrefix 4 (arbReq 4 m req) =
      SilicaMine.Spec.Gen.PrimArbiterPpcN4.ppcOut ⟨m⟩ req := by
  decide +revert

lemma n4_shift1 (p : BitVec 4) :
    p <<< 1 = BitVec.ofBoolListLE [false, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2] := by
  decide +revert

lemma ppcStep_bridge4_mask (s : PpcState 4) (req : BitVec 4) (ready : Bool) :
    (ppcStep 4 s true req ready).mask =
      (SilicaMine.Spec.PrimArbiterPpcLink.gStep ⟨s.mask⟩ true req ready).mask := by
  simp only [ppcStep, maskNext,
    SilicaMine.Spec.Gen.PrimArbiterPpcN4.step,
    SilicaMine.Spec.Gen.PrimArbiterPpcN4.maskNext, ↓reduceIte]
  rw [ppcPrefix_eq_n4]
  rw [n4_shift1]

lemma ppcOut_bridge4_gnt (s : PpcState 4) (req : BitVec 4) (i : Fin 4) :
    (ppcOut 4 s req).gnt.getLsbD i.val =
      (SilicaMine.Spec.PrimArbiterPpcLink.gOut ⟨s.mask⟩ req true).gnt.getLsbD i.val := by
  simp only [ppcOut, ppcWinner,
    SilicaMine.Spec.Gen.PrimArbiterPpcN4.out,
    SilicaMine.Spec.Gen.PrimArbiterPpcN4.winner, ↓reduceIte]
  rw [ppcPrefix_eq_n4]

lemma ppcMaskTop_step_bridge4 (s : PpcState 4) (req : BitVec 4) (ready : Bool)
    (hM : ppcMaskTop 4 s.mask) :
    SilicaMine.Spec.maskTopInv
      (SilicaMine.Spec.PrimArbiterPpcLink.gStep ⟨s.mask⟩ true req ready).mask := by
  exact SilicaMine.Spec.primArbiterPpc_mask_top_step ⟨s.mask⟩ req ready hM


/-! ## Layer 4: N=8 one-step bridge (observable level). -/

lemma ppcMaskTop_iff_n8 (m : BitVec 8) :
    ppcMaskTop 8 m ↔ SilicaMine.Spec.maskTopInv8 m := Iff.rfl

lemma ppcPrefix_eq_list8 (a : BitVec 8) :
    ppcPrefix 8 a = BitVec.ofBoolListLE
      [a.getLsbD 0, a.getLsbD 0 || a.getLsbD 1,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4 || a.getLsbD 5,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4 || a.getLsbD 5 || a.getLsbD 6,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4 || a.getLsbD 5 || a.getLsbD 6 || a.getLsbD 7] := by
  decide +revert

lemma n8_shifts_or_eq_list8 (a : BitVec 8) :
    (a <<< 0 ||| a <<< 1 ||| a <<< 2 ||| a <<< 3 ||| a <<< 4 ||| a <<< 5 ||| a <<< 6 ||| a <<< 7) =
    BitVec.ofBoolListLE
      [a.getLsbD 0, a.getLsbD 0 || a.getLsbD 1,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4 || a.getLsbD 5,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4 || a.getLsbD 5 || a.getLsbD 6,
       a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3 || a.getLsbD 4 || a.getLsbD 5 || a.getLsbD 6 || a.getLsbD 7] := by
  decide +revert

lemma ppcPrefix_eq_n8 (m req : BitVec 8) :
    ppcPrefix 8 (arbReq 8 m req) =
      SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.ppcOut ⟨m⟩ req := by
  rw [ppcPrefix_eq_list8]
  dsimp [SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.ppcOut,
    SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.arbReq, arbReq]
  rw [n8_shifts_or_eq_list8]

lemma ppcStep_bridge8_mask (s : PpcState 8) (req : BitVec 8) (ready : Bool) :
    (ppcStep 8 s true req ready).mask =
      (SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8 ⟨s.mask⟩ true req ready).mask := by
  simp only [ppcStep, maskNext,
    SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.step,
    SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.maskNext, ↓reduceIte]
  rw [ppcPrefix_eq_n8]

lemma ppcOut_bridge8_gnt (s : PpcState 8) (req : BitVec 8) (i : Fin 8) :
    (ppcOut 8 s req).gnt.getLsbD i.val =
      (SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8 ⟨s.mask⟩ req true).gnt.getLsbD i.val := by
  simp only [ppcOut, ppcWinner,
    SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.out,
    SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.winner, ↓reduceIte]
  rw [ppcPrefix_eq_n8]

lemma ppcMaskTop_step_bridge8 (s : PpcState 8) (req : BitVec 8) (ready : Bool)
    (hM : ppcMaskTop 8 s.mask) :
    SilicaMine.Spec.maskTopInv8
      (SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8 ⟨s.mask⟩ true req ready).mask := by
  exact SilicaMine.Spec.primArbiterPpcN8MaskTopStep ⟨s.mask⟩ req ready hM



/-! ## Layer 5: generic abstract liveness transfer (frozen protocol untouched)

The abstract round-robin arbiter has `N + 1` clients while the RTL has `N`;
client `N` is held idle.  A top-closed mask `m` is `onesFrom N t` with
`t = N - popcount(m)`, so the RTL priority cut is `alpha N m := if m = 0
then 0 else t` and the scanned request word is `absReq N req`.  The one-step
lemmas below show that the abstract cyclic scan from `alpha N m` selects the
same client as `ppcWinner N (arbReq N m req)`, and that the abstract pointer
update projects (via `beta N`, which folds idle client `N` back to `0`) onto
the next RTL priority cut.  Feeding the `ppc_bounded_response` trace through
those two commuting squares yields the contractual per-requester transfer at
time `t + 1`; the second conjunct is the frozen `arbiter_starvation_free`
instance for the same input stream. -/

def alpha (N : Nat) (m : BitVec N) : Nat :=
  if m = 0 then 0 else N - (BitVec.cpop m).toNat

def beta (N p : Nat) : Nat := if p = N then 0 else p

def absReq (N : Nat) (req : BitVec N) : Nat → Bool :=
  fun k => if k < N then req.getLsbD k else false

def absInp (N : Nat) (req : BitVec N) : Nat → SilicaMine.Protocol.ArbInput :=
  fun _ => ⟨absReq N req⟩

def ppcInit (N : Nat) [NeZero N] : PpcState N :=
  { mask := BitVec.allOnes N, idx := 0 }

lemma onesFrom_N_self (N : Nat) : onesFrom N N = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [onesFrom_get N N ⟨j, hj⟩]
  simp [show ¬ N ≤ j by omega]

lemma alpha_onesFrom (N t : Nat) (ht : t ≤ N) : alpha N (onesFrom N t) = beta N t := by
  by_cases htN : t = N
  · subst t
    rw [onesFrom_N_self]
    simp [alpha, beta]
  · have htlt : t < N := by omega
    have hne : onesFrom N t ≠ 0 := by
      intro hz
      have hb := congrArg (fun x : BitVec N => x.getLsbD t) hz
      rw [onesFrom_get N t ⟨t, htlt⟩] at hb
      simp at hb
    unfold alpha
    rw [if_neg hne]
    rw [cpop_onesFrom N t ht]
    unfold beta
    rw [if_neg htN]
    omega

lemma alpha_allOnes (N : Nat) [NeZero N] : alpha N (BitVec.allOnes N) = 0 := by
  have hne : (BitVec.allOnes N : BitVec N) ≠ 0 := by
    intro hz
    have hb := congrArg (fun x : BitVec N => x.getLsbD 0) hz
    simp [BitVec.getLsbD_allOnes, NeZero.pos N] at hb
  have hc : (BitVec.allOnes N : BitVec N).cpop.toNat = N := by
    rw [BitVec.cpop_allOnes]
    simp
  unfold alpha
  rw [if_neg hne]
  rw [hc]
  simp

lemma beta_alpha (N : Nat) [NeZero N] (m : BitVec N) (hM : ppcMaskTop N m) :
    beta N (alpha N m) = alpha N m := by
  let t := N - m.cpop.toNat
  have htop : m = onesFrom N t := topClosed_eq_onesFrom N m hM
  by_cases hm : m = 0
  · simp [alpha, beta, hm]
  · have htlt : t < N := by
      by_contra hnot
      have ht_eq : t = N := by omega
      have hmz : m = 0 := by simpa [t, ht_eq, onesFrom_N_self] using htop
      exact hm hmz
    have hal : alpha N m = t := by
      unfold alpha
      rw [if_neg hm]
    rw [hal]
    unfold beta
    rw [if_neg (show t ≠ N by omega)]

lemma ppcInit_top (N : Nat) [NeZero N] : ppcMaskTop N (ppcInit N).mask := by
  intro j
  simp [ppcInit, BitVec.getLsbD_allOnes, show j.val + 1 < N by omega]

lemma ppcRun_top (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N)
    (hM : ppcMaskTop N s.mask) : ∀ t, ppcMaskTop N (ppcRun N s req t).mask := by
  intro t
  induction t with
  | zero => simpa [ppcRun] using hM
  | succ t ih =>
      change ppcMaskTop N (ppcStep N (ppcRun N s req t) true req true).mask
      exact ppcMaskTop_step N (ppcRun N s req t) req true ih

lemma ppcPrefix_zero (N : Nat) [NeZero N] : ppcPrefix N 0 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [ppcPrefix_getLsbD N 0 ⟨j, hj⟩]
  simp

/-! ### Cyclic-scan arithmetic helpers -/

lemma mod_add_eq_of_lt (n p q d : Nat) (hp : p < n) (hq : q < p) (hd : d < n)
    (heq : (p + d) % n = q) : d = q + n - p := by
  have hsum : p + d < 2 * n := by omega
  by_cases hlt : p + d < n
  · have hmod : (p + d) % n = p + d := Nat.mod_eq_of_lt hlt
    rw [hmod] at heq
    omega
  · have hle : n ≤ p + d := by omega
    have hsublt : p + d - n < n := by omega
    have hmod : (p + d) % n = p + d - n := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsublt]
    rw [hmod] at heq
    omega

lemma mod_add_eq_of_ge (n p q d : Nat) (hq : p ≤ q) (hqn : q < n) (hd : d < n)
    (heq : (p + d) % n = q) : d = q - p := by
  by_cases hlt : p + d < n
  · have hmod : (p + d) % n = p + d := Nat.mod_eq_of_lt hlt
    rw [hmod] at heq
    omega
  · have hle : n ≤ p + d := by omega
    have hsublt : p + d - n < n := by omega
    have hmod : (p + d) % n = p + d - n := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsublt]
    rw [hmod] at heq
    omega

lemma scanFrom_add_n (n : Nat) (req : Nat → Bool) (p k : Nat) :
    SilicaMine.Protocol.scanFrom n req (p + n) k =
      SilicaMine.Protocol.scanFrom n req p k := by
  induction k generalizing p with
  | zero => simp [SilicaMine.Protocol.scanFrom]
  | succ k ih =>
      have hmod : (p + n) % n = p % n := by rw [Nat.add_mod_right]
      change (if req ((p + n) % n) then some ((p + n) % n)
                else SilicaMine.Protocol.scanFrom n req (p + n + 1) k) =
             (if req (p % n) then some (p % n)
                else SilicaMine.Protocol.scanFrom n req (p + 1) k)
      rw [hmod]
      by_cases hb : req (p % n) = true
      · simp [hb]
      · simp [hb]
        have harg : p + n + 1 = (p + 1) + n := by omega
        rw [harg]
        exact ih (p + 1)

lemma scanFrom_eq_of_last_false (n : Nat) (req : Nat → Bool) (p k : Nat)
    (h : req ((p + k) % n) = false) :
    SilicaMine.Protocol.scanFrom n req p (k + 1) =
      SilicaMine.Protocol.scanFrom n req p k := by
  induction k generalizing p with
  | zero =>
      have h0 : req (p % n) = false := by simpa using h
      change (if req (p % n) then some (p % n)
                else SilicaMine.Protocol.scanFrom n req (p + 1) 0) =
             SilicaMine.Protocol.scanFrom n req p 0
      simp [h0, SilicaMine.Protocol.scanFrom]
  | succ k ih =>
      change (if req (p % n) then some (p % n)
                else SilicaMine.Protocol.scanFrom n req (p + 1) (k + 1)) =
             (if req (p % n) then some (p % n)
                else SilicaMine.Protocol.scanFrom n req (p + 1) k)
      by_cases hb : req (p % n) = true
      · simp [hb]
      · have harg : p + (k + 1) = (p + 1) + k := by omega
        have h' : req (((p + 1) + k) % n) = false := by
          rwa [harg] at h
        simp [hb, ih (p + 1) h']

lemma findGrant_idle_eq_zero (N : Nat) (req : Nat → Bool) (hNidle : req N = false) :
    SilicaMine.Protocol.findGrant (N + 1) N req =
      SilicaMine.Protocol.findGrant (N + 1) 0 req := by
  unfold SilicaMine.Protocol.findGrant
  have hmod : N % (N + 1) = N := Nat.mod_eq_of_lt (by omega)
  rw [SilicaMine.Protocol.scanFrom]
  simp [hmod, hNidle]
  have hadd : SilicaMine.Protocol.scanFrom (N + 1) req (N + 1) N =
      SilicaMine.Protocol.scanFrom (N + 1) req 0 N := by
    simpa using (scanFrom_add_n (N + 1) req 0 N)
  rw [hadd]
  symm
  apply scanFrom_eq_of_last_false
  simpa [Nat.mod_eq_of_lt (by omega : N < N + 1)] using hNidle

lemma findGrant_eq_of_min_dist {n p i : Nat} {req : Nat → Bool}
    (hn : 0 < n) (hp : p < n) (hi : i < n) (hreqi : req i = true)
    (hmin : ∀ d, d < n → req ((p + d) % n) = true → (i + n - p) % n ≤ d) :
    SilicaMine.Protocol.findGrant n p req = some i := by
  let D := (i + n - p) % n
  have hDlt : D < n := Nat.mod_lt _ hn
  have hsum : p + (i + n - p) = i + n := by omega
  have hpm : (p + D) % n = i := by
    dsimp [D]
    rw [Nat.add_mod_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  obtain ⟨j, k, hfj, hjk, hkD⟩ :=
    SilicaMine.Protocol.findGrant_some_at (n := n) (D := D) (p := p)
      hn hp hDlt (by simpa [hpm] using hreqi)
  have hscan : SilicaMine.Protocol.scanFrom n req p n = some j := by
    simpa [SilicaMine.Protocol.findGrant] using hfj
  obtain ⟨m, hm_lt, hjm, hreqj⟩ := SilicaMine.Protocol.scanFrom_some_spec p n hscan
  have hreq_pk : req ((p + k) % n) = true := by simpa [hjk] using hreqj
  have hDk : D ≤ k := hmin k (lt_of_le_of_lt hkD hDlt) hreq_pk
  have hk_eq : k = D := le_antisymm hkD hDk
  have hji : j = i := by rw [hjk, hk_eq, hpm]
  simpa [hji] using hfj

/-! ### One-step grant / pointer commutation -/

lemma ppc_findGrant_eq_some (N : Nat) [NeZero N] (m : BitVec N) (hM : ppcMaskTop N m)
    (req : BitVec N) (w : Fin N)
    (hw : (arbReq N m req).getLsbD w.val = true)
    (hmin : ∀ j : Fin N, (arbReq N m req).getLsbD j.val = true → w.val ≤ j.val) :
    SilicaMine.Protocol.findGrant (N + 1) (alpha N m) (absReq N req) = some w.val := by
  let a := arbReq N m req
  have hwa : a.getLsbD w.val = true := by simpa [a] using hw
  have ha_ne : a ≠ 0 := by
    intro hz
    rw [hz] at hwa
    simp at hwa
  have htop : m = onesFrom N (N - m.cpop.toNat) := topClosed_eq_onesFrom N m hM
  let t := N - m.cpop.toNat
  have hmask_eq : m = onesFrom N t := htop
  have ht_le : t ≤ N := by omega
  have halpha_of_ne : m ≠ 0 → alpha N m = t := by
    intro hm0
    unfold alpha
    rw [if_neg hm0]
  have hp_lt_n : alpha N m < N + 1 := by
    by_cases hm0 : m = 0
    · simp [alpha, hm0]
    · rw [halpha_of_ne hm0]
      omega
  have hreq_of_a : ∀ j : Fin N, a.getLsbD j.val = true → req.getLsbD j.val = true := by
    intro j hj
    by_cases hmasked : m &&& req = 0
    · have ha_eq : a = req := by dsimp [a, arbReq]; exact ite_eq_left hmasked
      simpa [ha_eq] using hj
    · have ha_eq : a = m &&& req := by dsimp [a, arbReq]; exact ite_eq_right hmasked
      have hj' : (m &&& req).getLsbD j.val = true := by simpa [ha_eq] using hj
      by_cases hmb : m.getLsbD j.val = true
      · simpa [BitVec.getLsbD_and, hmb] using hj'
      · have hf : m.getLsbD j.val = false := by
          cases hval : m.getLsbD j.val
          · rfl
          · exact False.elim (hmb hval)
        rw [BitVec.getLsbD_and, hf] at hj'
        simp at hj'
  have hw_req : req.getLsbD w.val = true := hreq_of_a w hwa
  have habs_w : absReq N req w.val = true := by simp [absReq, w.isLt, hw_req]
  apply findGrant_eq_of_min_dist (n := N + 1) (p := alpha N m) (i := w.val)
    (req := absReq N req) (by omega) hp_lt_n (by omega) habs_w
  intro d hd hgd
  let q := (alpha N m + d) % (N + 1)
  have hqdef : q = (alpha N m + d) % (N + 1) := rfl
  have hq_lt_n : q < N + 1 := Nat.mod_lt _ (by omega)
  have hq_ne_N : q ≠ N := by
    intro hqN
    have hf : absReq N req q = false := by simp [absReq, hqN]
    have ht : absReq N req q = true := by simpa [q] using hgd
    rw [ht] at hf
    simp at hf
  have hq_lt_N : q < N := by omega
  have hq_req : req.getLsbD q = true := by simpa [absReq, q, hq_lt_N] using hgd
  by_cases hmasked : m &&& req = 0
  · have ha_eq : a = req := by dsimp [a, arbReq]; exact ite_eq_left hmasked
    have hqa : a.getLsbD q = true := by simpa [ha_eq] using hq_req
    have hw_le_q : w.val ≤ q := hmin ⟨q, hq_lt_N⟩ hqa
    by_cases hm0 : m = 0
    · have hp0 : alpha N m = 0 := by simp [alpha, hm0]
      have hqeqd : q = d := by simp [q, hp0, Nat.mod_eq_of_lt hd]
      have hw_lt_n : w.val < N + 1 := by omega
      have hD_eq : (w.val + (N + 1) - alpha N m) % (N + 1) = w.val := by
        rw [hp0]
        simp [Nat.mod_eq_of_lt hw_lt_n]
      rw [hD_eq, ← hqeqd]
      exact hw_le_q
    · have hp_eq_t : alpha N m = t := halpha_of_ne hm0
      have hreq_lt_t : ∀ j : Fin N, req.getLsbD j.val = true → j.val < t := by
        intro j hj
        by_contra hjge
        have hmaskj : m.getLsbD j.val = true := by
          rw [hmask_eq, onesFrom_get N t j]
          exact decide_eq_true_eq.mpr (by omega)
        have hnz : m &&& req ≠ 0 := by
          intro hz
          have hb := congrArg (fun x : BitVec N => x.getLsbD j.val) hz
          rw [BitVec.getLsbD_and, hmaskj, hj] at hb
          simp at hb
        exact hnz hmasked
      have hw_lt_p : w.val < alpha N m := by rw [hp_eq_t]; exact hreq_lt_t w hw_req
      have hq_lt_p : q < alpha N m := by rw [hp_eq_t]; exact hreq_lt_t ⟨q, hq_lt_N⟩ hq_req
      have hd_eq : d = q + (N + 1) - alpha N m :=
        mod_add_eq_of_lt (N + 1) (alpha N m) q d (by rw [hp_eq_t]; omega)
          hq_lt_p hd hqdef.symm
      have hD_eq : (w.val + (N + 1) - alpha N m) % (N + 1) =
          w.val + (N + 1) - alpha N m := Nat.mod_eq_of_lt (by omega)
      rw [hD_eq, hd_eq]
      omega
  · have ha_eq : a = m &&& req := by dsimp [a, arbReq]; exact ite_eq_right hmasked
    have hw_and : (m &&& req).getLsbD w.val = true := by simpa [ha_eq] using hwa
    have hw_mask : m.getLsbD w.val = true := by
      by_cases hmb : m.getLsbD w.val = true
      · exact hmb
      · have hf : m.getLsbD w.val = false := by
          cases hval : m.getLsbD w.val
          · rfl
          · exact False.elim (hmb hval)
        rw [BitVec.getLsbD_and, hf] at hw_and
        simp at hw_and
    have ht_le_w : t ≤ w.val := by
      rw [hmask_eq, onesFrom_get N t w] at hw_mask
      exact decide_eq_true_eq.mp hw_mask
    have hm_ne : m ≠ 0 := by
      intro hm0
      apply hmasked
      simp [hm0]
    have hp_eq_t : alpha N m = t := halpha_of_ne hm_ne
    have ht_lt_N : t < N := by omega
    have hD_eq : (w.val + (N + 1) - alpha N m) % (N + 1) = w.val - t := by
      rw [hp_eq_t]
      have hsum : w.val + (N + 1) - t = (w.val - t) + (N + 1) := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : w.val - t < N + 1)]
    by_cases hqt : q < t
    · have hd_eq : d = q + (N + 1) - alpha N m :=
        mod_add_eq_of_lt (N + 1) (alpha N m) q d (by rw [hp_eq_t]; omega)
          (by rw [hp_eq_t]; exact hqt) hd hqdef.symm
      rw [hD_eq, hd_eq, hp_eq_t]
      omega
    · have ht_le_q : t ≤ q := by omega
      have hq_mask : m.getLsbD q = true := by
        rw [hmask_eq, onesFrom_get N t ⟨q, hq_lt_N⟩]
        exact decide_eq_true_eq.mpr ht_le_q
      have hqa : a.getLsbD q = true := by
        rw [ha_eq, BitVec.getLsbD_and, hq_mask, hq_req]
        simp
      have hw_le_q : w.val ≤ q := hmin ⟨q, hq_lt_N⟩ hqa
      have hd_eq : d = q - alpha N m :=
        mod_add_eq_of_ge (N + 1) (alpha N m) q d
          (by rw [hp_eq_t]; exact ht_le_q) (by omega) hd hqdef.symm
      rw [hD_eq, hd_eq, hp_eq_t]
      omega

lemma ppc_findGrant_beta (N : Nat) [NeZero N] (p : Fin (N + 1)) (req : BitVec N) :
    SilicaMine.Protocol.findGrant (N + 1) p.val (absReq N req) =
      SilicaMine.Protocol.findGrant (N + 1) (beta N p.val) (absReq N req) := by
  by_cases hpN : p.val = N
  · cases p with
    | mk pv hpv =>
        simp at hpN
        subst pv
        simp [beta]
        apply findGrant_idle_eq_zero
        simp [absReq]
  · simp [beta, hpN]

lemma ppc_grant_abs (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N) (i : Fin N)
    (hM : ppcMaskTop N s.mask) :
    (SilicaMine.Protocol.mkGrant
      (SilicaMine.Protocol.findGrant (N + 1) (alpha N s.mask) (absReq N req)) i.val = true) ↔
      (ppcOut N s req).gnt.getLsbD i.val = true := by
  let a := arbReq N s.mask req
  by_cases ha : a = 0
  · have hreq0 : req = 0 := by
      by_cases hm : s.mask &&& req = 0
      · have ha_eq : a = req := by dsimp [a, arbReq]; exact ite_eq_left hm
        simpa [ha_eq] using ha
      · have ha_eq : a = s.mask &&& req := by dsimp [a, arbReq]; exact ite_eq_right hm
        have hz : s.mask &&& req = 0 := by simpa [ha_eq] using ha
        exact False.elim (hm hz)
    have hnone : SilicaMine.Protocol.findGrant (N + 1) (alpha N s.mask) (absReq N req) = none := by
      unfold SilicaMine.Protocol.findGrant
      apply (SilicaMine.Protocol.scanFrom_eq_none (alpha N s.mask) (N + 1)).mpr
      intro d hd
      have hq_lt : (alpha N s.mask + d) % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
      simp [absReq, hreq0, hq_lt]
    constructor
    · intro h
      simp [SilicaMine.Protocol.mkGrant, hnone] at h
    · intro h
      have hpw : ppcWinner N a = 0 := by
        rw [ha, ppcWinner, ppcPrefix_zero N]
        simp
      have hf : (ppcOut N s req).gnt.getLsbD i.val = false := by simp [ppcOut, a, hpw]
      rw [hf] at h
      simp at h
  · have hA : ∃ n : Nat, n < N ∧ a.getLsbD n = true := exists_getLsbD_of_ne_zero N a ha
    let wN := Nat.find hA
    have hwspec : wN < N ∧ a.getLsbD wN = true := Nat.find_spec hA
    let w : Fin N := ⟨wN, hwspec.1⟩
    have hw : a.getLsbD w.val = true := hwspec.2
    have hmin : ∀ j : Fin N, a.getLsbD j.val = true → w.val ≤ j.val := by
      intro j hj
      exact Nat.find_min' hA ⟨j.isLt, hj⟩
    have hfg : SilicaMine.Protocol.findGrant (N + 1) (alpha N s.mask) (absReq N req) =
        some w.val :=
      ppc_findGrant_eq_some N s.mask hM req w (by simpa [a] using hw)
        (by intro j hj; exact hmin j (by simpa [a] using hj))
    have hiff : (ppcWinner N a).getLsbD i.val = true ↔ i.val = w.val :=
      ppcWinner_get_eq N a w (by simpa [a] using hw) hmin i
    have hgout : (ppcOut N s req).gnt.getLsbD i.val = (ppcWinner N a).getLsbD i.val := by
      simp [ppcOut, a]
    constructor
    · intro h
      have hsome : SilicaMine.Protocol.findGrant (N + 1) (alpha N s.mask) (absReq N req) =
          some i.val := by simpa [SilicaMine.Protocol.mkGrant] using h
      rw [hfg] at hsome
      have hiw : w.val = i.val := by injection hsome
      rw [hgout]
      exact hiff.mpr hiw.symm
    · intro h
      rw [hgout] at h
      have hiw : i.val = w.val := hiff.mp h
      simp [SilicaMine.Protocol.mkGrant, hfg, hiw]

lemma ppc_alpha_step_proj (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N)
    (p : Fin (N + 1)) (hM : ppcMaskTop N s.mask)
    (hp : beta N p.val = alpha N s.mask) :
    beta N (SilicaMine.Protocol.arbNextPtr N p.val (absReq N req)) =
      alpha N (ppcStep N s true req true).mask := by
  unfold SilicaMine.Protocol.arbNextPtr
  rw [ppc_findGrant_beta N p req]
  let a := arbReq N s.mask req
  by_cases ha : a = 0
  · have hreq0 : req = 0 := by
      by_cases hm : s.mask &&& req = 0
      · have ha_eq : a = req := by dsimp [a, arbReq]; exact ite_eq_left hm
        simpa [ha_eq] using ha
      · have ha_eq : a = s.mask &&& req := by dsimp [a, arbReq]; exact ite_eq_right hm
        have hz : s.mask &&& req = 0 := by simpa [ha_eq] using ha
        exact False.elim (hm hz)
    have hnone : SilicaMine.Protocol.findGrant (N + 1) (beta N p.val) (absReq N req) = none := by
      unfold SilicaMine.Protocol.findGrant
      apply (SilicaMine.Protocol.scanFrom_eq_none (beta N p.val) (N + 1)).mpr
      intro d hd
      have hq_lt : (beta N p.val + d) % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
      simp [absReq, hreq0, hq_lt]
    rw [hnone]
    simp only
    have hmnext : (ppcStep N s true req true).mask = s.mask := by
      simp [ppcStep, maskNext, hreq0]
    calc
      beta N p.val = alpha N s.mask := by simpa [hp] using beta_alpha N s.mask hM
      _ = alpha N (ppcStep N s true req true).mask := by rw [← hmnext]
  · have hA : ∃ n : Nat, n < N ∧ a.getLsbD n = true := exists_getLsbD_of_ne_zero N a ha
    let wN := Nat.find hA
    have hwspec : wN < N ∧ a.getLsbD wN = true := Nat.find_spec hA
    let w : Fin N := ⟨wN, hwspec.1⟩
    have hw : a.getLsbD w.val = true := hwspec.2
    have hmin : ∀ j : Fin N, a.getLsbD j.val = true → w.val ≤ j.val := by
      intro j hj
      exact Nat.find_min' hA ⟨j.isLt, hj⟩
    have hfg : SilicaMine.Protocol.findGrant (N + 1) (alpha N s.mask) (absReq N req) =
        some w.val :=
      ppc_findGrant_eq_some N s.mask hM req w (by simpa [a] using hw)
        (by intro j hj; exact hmin j (by simpa [a] using hj))
    have hfg' : SilicaMine.Protocol.findGrant (N + 1) (beta N p.val) (absReq N req) =
        some w.val := by rw [hp]; exact hfg
    rw [hfg']
    simp only
    have hreqne : req ≠ 0 := by
      intro hz
      apply ha
      dsimp [a, arbReq]
      simp [hz]
    have hpref : ppcPrefix N a = onesFrom N w.val :=
      ppcPrefix_eq_onesFrom_of_min N a w hw hmin
    have hmnext : (ppcStep N s true req true).mask = onesFrom N (w.val + 1) := by
      by_cases hz : req = 0
      · exact False.elim (hreqne hz)
      · simp [ppcStep, maskNext, hz, a, hpref, onesFrom_shiftLeft_one N w.val w.isLt]
        intro hzero
        exact False.elim (hreqne hzero)
    rw [hmnext]
    have hmod : (w.val + 1) % (N + 1) = w.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact (alpha_onesFrom N (w.val + 1) (by omega)).symm

lemma ppc_ptr_run_eq_alpha (N : Nat) [NeZero N] (req : BitVec N) (t : Nat) :
    beta N (SilicaMine.Protocol.ptrRunFrom N 0 (absInp N req) t) =
      alpha N (ppcRun N (ppcInit N) req t).mask := by
  induction t with
  | zero =>
      by_cases hN0 : 0 = N <;>
        simp [SilicaMine.Protocol.ptrRunFrom, ppcRun, ppcInit, alpha_allOnes, beta, hN0]
  | succ t ih =>
      simp only [SilicaMine.Protocol.ptrRunFrom, absInp, ppcRun]
      have hp_lt : SilicaMine.Protocol.ptrRunFrom N 0 (absInp N req) t < N + 1 :=
        SilicaMine.Protocol.ptrRunFrom_lt N 0 (absInp N req) t (by omega)
      let p : Fin (N + 1) := ⟨SilicaMine.Protocol.ptrRunFrom N 0 (absInp N req) t, hp_lt⟩
      change beta N (SilicaMine.Protocol.arbNextPtr N p.val (absReq N req)) =
        alpha N (ppcStep N (ppcRun N (ppcInit N) req t) true req true).mask
      exact ppc_alpha_step_proj N (ppcRun N (ppcInit N) req t) req p
        (ppcRun_top N (ppcInit N) req (ppcInit_top N) t) (by simpa [p] using ih)

/-- **Frozen layer-5 theorem (issue #66), no signature weakened.**  The first
conjunct is the contractual per-requester transfer: the RTL grant witnessed by
`ppc_bounded_response` at cycle `k <= N` is the frozen abstract circuit's
registered grant for the same client at cycle `k + 1`.  The second conjunct is
the frozen `arbiter_starvation_free` instance for the same constant abstract
input (idle client `N`). -/
theorem ppc_liveness_transfer (N : Nat) [NeZero N] (req : BitVec N) (i : Fin N)
    (hi : req.getLsbD i.val = true) :
    (∃ t : Nat, t ≤ N + 1 ∧
      ((SilicaMine.Protocol.arbiterCircuit N).eval (absInp N req) (t + 1)).grant i.val = true) ∧
    (∃ t : Nat, t ≤ N + 2 ∧
      ((SilicaMine.Protocol.arbiterCircuit N).eval (absInp N req) t).grant i.val = true) := by
  constructor
  · obtain ⟨k, hk⟩ := ppc_bounded_response N (ppcInit N) req i (ppcInit_top N) hi
    refine ⟨k.val, by omega, ?_⟩
    rw [SilicaMine.Protocol.arbEval_succ_grant]
    change SilicaMine.Protocol.mkGrant
      (SilicaMine.Protocol.findGrant (N + 1)
        (SilicaMine.Protocol.ptrRunFrom N 0 (absInp N req) k.val) (absReq N req)) i.val = true
    have hp_lt : SilicaMine.Protocol.ptrRunFrom N 0 (absInp N req) k.val < N + 1 :=
      SilicaMine.Protocol.ptrRunFrom_lt N 0 (absInp N req) k.val (by omega)
    rw [ppc_findGrant_beta N ⟨SilicaMine.Protocol.ptrRunFrom N 0 (absInp N req) k.val, hp_lt⟩ req]
    have hproj := ppc_ptr_run_eq_alpha N req k.val
    rw [hproj]
    have hg := ppc_grant_abs N (ppcRun N (ppcInit N) req k.val) req i
      (ppcRun_top N (ppcInit N) req (ppcInit_top N) k.val)
    exact hg.mpr hk
  · exact SilicaMine.Protocol.arbiter_starvation_free N (absInp N req) i.val (by omega)
      (by intro t; simp [absInp, absReq, hi])

end SilicaMine.Spec.PpcArbiterGeneric
