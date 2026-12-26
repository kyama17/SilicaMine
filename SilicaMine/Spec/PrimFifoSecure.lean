import SilicaMine.Spec.Gen.PrimFifoD2
import SilicaMine.Protocol.SyncFifo

/-!
# OpenTitan `prim_fifo_sync` Secure=1 multi-module secure-counter external RTL link (issue #148)

Additive artifact-library extension of the frozen #46 generated Secure=0 model
(`SilicaMine/Spec/Gen/PrimFifoD2.lean`) and `Protocol.SyncFifo`.  No frozen
definition, theorem, generated file or pinned JSON is edited.

The pinned adapted Secure=1 image (`Depth = 2`, `Width = 8`, `Pass = 0`,
`OutputZeroIfEmpty = 1`, `Secure = 1`, `NeverClears = 0`) is the 140-cell Yosys
0.71+164 JSON image at
`research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json`
(SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`),
produced from upstream commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` with
added `prim_count.sv`, `prim_count_pkg.sv`, `prim_generic_flop.sv` and the
documented representation-only shims in `external/opentitan/shim/prim-fifo-secure/`.
The image has seven `$adff` cells (write/read primary and secondary 2-bit
counters, two registered error bits, `under_rst`) and one 16-bit reset-less
`$dff` storage cell.

The hand model below tracks the primary/secondary complement invariant
(`primary + secondary = 3` per pointer), the registered `prim_count` error
registers, `under_rst`, and the two-word storage, and projects the primary
pointers, `under_rst` and storage to frozen `Gen.PrimFifoD2.GState`.

Scope: adapted image only, `clr_i = 0` fixed, reset-deasserted trajectory
projection after cycle-0 reset (the mid-stream reset storage write caveat is
outside scope); hand-model fidelity to the pinned JSON and the
representation-only shim scope are checked by the independent crosscheck
`scripts/crosscheck/prim-fifo-secure.py`.  No physical fault-injection
completeness/security, no full Verilog/SystemVerilog semantics, no
synthesis/timing, no mathematical novelty, no publication.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Spec.Gen

/-- Pinned-cell metadata for the adapted Secure=1 140-cell JSON image. -/
structure PrimFifoSecurePin where
  jsonPath : String
  jsonSha256 : String
  yosysVersion : String
  cells : Nat
  wptrPrimaryCell : String
  wptrSecondaryCell : String
  rptrPrimaryCell : String
  rptrSecondaryCell : String
  wptrErrCell : String
  rptrErrCell : String
  underRstCell : String
  storageCell : String
  storageWidth : Nat

def primFifoSecurePin : PrimFifoSecurePin :=
  { jsonPath := "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json"
    jsonSha256 := "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20"
    yosysVersion := "0.71+164"
    cells := 140
    wptrPrimaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_wptr.\\gen_cnts[0].u_cnt_flop.$procdff$244"
    wptrSecondaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_wptr.\\gen_cnts[1].u_cnt_flop.$procdff$249"
    rptrPrimaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_rptr.\\gen_cnts[0].u_cnt_flop.$procdff$244"
    rptrSecondaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_rptr.\\gen_cnts[1].u_cnt_flop.$procdff$249"
    wptrErrCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_wptr.$procdff$239"
    rptrErrCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_rptr.$procdff$239"
    underRstCell := "$procdff$234"
    storageCell := "$procdff$227"
    storageWidth := 16 }

/-- Full abstract state of the adapted Secure=1 image: primary/secondary
redundant 2-bit pointer counters, two registered error bits, one-cycle
under_rst flag, and two-word reset-less storage. -/
structure SecureFifoState where
  wptrPri : BitVec 2
  wptrSec : BitVec 2
  rptrPri : BitVec 2
  rptrSec : BitVec 2
  wErr : Bool
  rErr : Bool
  underRst : Bool
  mem : Fin 2 → BitVec 8

/-- Top error output is the OR of the two registered prim_count errors. -/
def secureFifoErr (s : SecureFifoState) : Bool :=
  s.wErr || s.rErr

/-- Redundant-counter complement invariant: each pointer's primary and
secondary counter sum to 2^2 - 1 = 3. -/
def secureFifoSumInv (s : SecureFifoState) : Prop :=
  s.wptrPri.toNat + s.wptrSec.toNat = 3 ∧
    s.rptrPri.toNat + s.rptrSec.toNat = 3

/-- Reachable-state invariant: complement sums and no registered error. -/
def secureFifoReachableInv (s : SecureFifoState) : Prop :=
  secureFifoSumInv s ∧ s.wErr = false ∧ s.rErr = false

/-- One pointer pair transition matching prim_count (Width=2, Clr|Set|Incr):
primary increments modulo 4 (wrap-set at low pointer bit 1 sets the wrapped
2-bit value), secondary is the complementary counter with set on wrap and
saturating decrement otherwise. -/
def secureNextCount (p sct : BitVec 2) (incr : Bool) : BitVec 2 × BitVec 2 :=
  let wrapSet : Bool := incr && decide (p.toNat % 2 = 1)
  let setVal : BitVec 2 := if p.toNat < 2 then (2 : BitVec 2) else 0
  let p' : BitVec 2 := if wrapSet then setVal else if incr then p + 1 else p
  let s' : BitVec 2 :=
    if wrapSet then (3 : BitVec 2) - setVal
    else if incr then
      if sct.toNat = 0 then (0 : BitVec 2) else sct - 1
    else sct
  (p', s')

/-- Two-state abstract transition of the Secure=1 adapted image with
clr_i fixed false.  Reset branch mirrors active-low $adff ARST values
(primary 00, secondary 11, error 0, under_rst 1) and holds reset-less storage.
Deasserted branch matches prim_count's primary/secondary update, registered
error cones, under_rst clear, and push/pop storage update. -/
def secureFifoStep (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { wptrPri := (0 : BitVec 2), wptrSec := (3 : BitVec 2),
      rptrPri := (0 : BitVec 2), rptrSec := (3 : BitVec 2),
      wErr := false, rErr := false, underRst := true, mem := s.mem }
  else
    let full : Bool := (s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat
    let empty : Bool := s.wptrPri.toNat == s.rptrPri.toNat
    let push : Bool := i.inValid && !full && !s.underRst
    let pop : Bool := i.outReady && !empty && !s.underRst
    let wnext := secureNextCount s.wptrPri s.wptrSec push
    let rnext := secureNextCount s.rptrPri s.rptrSec pop
    { wptrPri := wnext.1, wptrSec := wnext.2,
      rptrPri := rnext.1, rptrSec := rnext.2,
      wErr := decide (s.wptrPri.toNat + s.wptrSec.toNat ≠ 3),
      rErr := decide (s.rptrPri.toNat + s.rptrSec.toNat ≠ 3),
      underRst := false,
      mem := if push then
          Function.update s.mem
            ⟨s.wptrPri.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- Normalised projection to the frozen two-state generated model: primary
pointer counters, under_rst, and storage. -/
def secureFifoToGState (s : SecureFifoState) : Gen.PrimFifoD2.GState :=
  { wptr := s.wptrPri
    rptr := s.rptrPri
    underRst := s.underRst
    mem := s.mem }

/-! ## Internal helper lemmas (new module only) -/

private lemma secureFifoBitVec2_cases (v : BitVec 2) :
    v = (0 : BitVec 2) ∨ v = (1 : BitVec 2) ∨
      v = (2 : BitVec 2) ∨ v = (3 : BitVec 2) := by
  have h := BitVec.isLt v
  have h' : v.toNat = 0 ∨ v.toNat = 1 ∨ v.toNat = 2 ∨ v.toNat = 3 := by omega
  rcases h' with h0 | h1 | h2 | h3
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [h0]))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h1])))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h2]))))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simp [h3]))))

/-- Primary `prim_count` update at Width=2 is the ordinary wrap-around increment
on every pointer value (the wrap-set branch agrees with `p + 1`). -/
private lemma secureFifoNextCount_primary (p sct : BitVec 2) (incr : Bool) :
    (secureNextCount p sct incr).1 = if incr then p + 1 else p := by
  unfold secureNextCount
  rcases secureFifoBitVec2_cases p with rfl | rfl | rfl | rfl <;>
    cases incr <;> simp

/-- The redundant primary/secondary pair preserves the complement sum `3`. -/
private lemma secureFifoNextCount_sum (p sct : BitVec 2) (incr : Bool)
    (h : p.toNat + sct.toNat = 3) :
    (secureNextCount p sct incr).1.toNat +
      (secureNextCount p sct incr).2.toNat = 3 := by
  unfold secureNextCount
  rcases secureFifoBitVec2_cases p with rfl | rfl | rfl | rfl <;>
    rcases secureFifoBitVec2_cases sct with rfl | rfl | rfl | rfl <;>
    cases incr <;> simp at h ⊢

/-- The Secure=1 `full` comparison is the generated model's `wptr = rptr + 2`. -/
private lemma secureFifoFull_eq (w r : BitVec 2) :
    (((w.toNat + 2) % 4 == r.toNat)) = (w == r + 2) := by
  rcases secureFifoBitVec2_cases w with rfl | rfl | rfl | rfl <;>
    rcases secureFifoBitVec2_cases r with rfl | rfl | rfl | rfl <;> decide

/-- The Secure=1 `empty` comparison is the generated model's `wptr = rptr`. -/
private lemma secureFifoEmpty_eq (w r : BitVec 2) :
    (w.toNat == r.toNat) = (w == r) := by
  rcases secureFifoBitVec2_cases w with rfl | rfl | rfl | rfl <;>
    rcases secureFifoBitVec2_cases r with rfl | rfl | rfl | rfl <;> decide

/-- Kernel binding of the pinned 140-cell JSON SHA/census and register-cell
names/widths. -/
theorem primFifoSecure_pin_binding :
    primFifoSecurePin.jsonPath =
      "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json" ∧
    primFifoSecurePin.jsonSha256 =
      "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20" ∧
    primFifoSecurePin.yosysVersion = "0.71+164" ∧
    primFifoSecurePin.cells = 140 ∧
    primFifoSecurePin.storageWidth = 16 := by
  simp [primFifoSecurePin]

theorem secureFifo_err_zero_of_reachable
    (s : SecureFifoState) (rst_n : Bool) (i : FifoInput (BitVec 8))
    (hs : secureFifoReachableInv s) :
    secureFifoErr (secureFifoStep s rst_n i) = false ∧
      secureFifoReachableInv (secureFifoStep s rst_n i) := by
  rcases hs with ⟨⟨hwsum, hrsum⟩, hwErr, hrErr⟩
  cases rst_n
  · simp [secureFifoStep, secureFifoErr, secureFifoReachableInv,
      secureFifoSumInv]
  · have hw' : (secureNextCount s.wptrPri s.wptrSec
        (i.inValid && !((s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat) &&
          !s.underRst)).1.toNat +
        (secureNextCount s.wptrPri s.wptrSec
        (i.inValid && !((s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat) &&
          !s.underRst)).2.toNat = 3 :=
      secureFifoNextCount_sum s.wptrPri s.wptrSec _ hwsum
    have hr' : (secureNextCount s.rptrPri s.rptrSec
        (i.outReady && !(s.wptrPri.toNat == s.rptrPri.toNat) &&
          !s.underRst)).1.toNat +
        (secureNextCount s.rptrPri s.rptrSec
        (i.outReady && !(s.wptrPri.toNat == s.rptrPri.toNat) &&
          !s.underRst)).2.toNat = 3 :=
      secureFifoNextCount_sum s.rptrPri s.rptrSec _ hrsum
    constructor
    · simp [secureFifoStep, secureFifoErr, hwsum, hrsum]
    · simp [secureFifoStep, secureFifoReachableInv, secureFifoSumInv,
        hwsum, hrsum]
      exact ⟨hw', hr'⟩

theorem secureFifo_one_step_projection
    (s : SecureFifoState) (rst_n : Bool) (i : FifoInput (BitVec 8)) :
    secureFifoToGState (secureFifoStep s rst_n i) =
      Gen.PrimFifoD2.step (secureFifoToGState s) rst_n i := by
  cases rst_n
  · simp [secureFifoStep, secureFifoToGState, Gen.PrimFifoD2.step]
  · simp [secureFifoStep, secureFifoToGState, Gen.PrimFifoD2.step,
      secureFifoNextCount_primary, secureFifoFull_eq, secureFifoEmpty_eq]

theorem secureFifo_secure_bridge
    (s : SecureFifoState) (rst_n : Bool) (i : FifoInput (BitVec 8))
    (hs : secureFifoReachableInv s) :
    secureFifoToGState (secureFifoStep s rst_n i) =
        Gen.PrimFifoD2.step (secureFifoToGState s) rst_n i ∧
      secureFifoErr (secureFifoStep s rst_n i) = false ∧
      secureFifoReachableInv (secureFifoStep s rst_n i) := by
  refine ⟨secureFifo_one_step_projection s rst_n i, ?_⟩
  exact secureFifo_err_zero_of_reachable s rst_n i hs

end SilicaMine.Spec
