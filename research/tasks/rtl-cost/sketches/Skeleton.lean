import SilicaMine.Core.LatencyRefinement
import SilicaMine.Protocol.Axi4Lite

set_option autoImplicit false

/-!
# G2 skeleton: `rtl-cost`

Frozen signatures for the cost-indexed transfer contract of issue #9.  Bodies are
left open; this file lives outside `SilicaMine/` so the production build never
sees a placeholder.  Typecheck with:

    lake env lean research/tasks/rtl-cost/sketches/Skeleton.lean

The two production files are `SilicaMine/Core/CostRefinement.lean` (the relation
`CostRefines` and its generic lemmas) and `SilicaMine/Spec/RtlCost.lean` (the
AXI4-Lite write-transaction instance).  This skeleton keeps both namespaces.
-/

namespace SilicaMine.Core

/-- **Deadline-indexed cost refinement.**  For every cycle `t` at which the input
stream issues a transaction (`evt`), the implementation's observation at some
cycle `t + k` with `k ≤ D` equals the abstract transaction's observation
`goal inp t`.  Unlike `LatencyRefines` there is no fixed shift and no
cycle-indexed specification: the deadline `D` bounds the cost, the witness `k`
may depend on the stream and the cycle. -/
def CostRefines {S I O : Type} (obs : O → ℝ) (D : Nat) (C : SeqCircuit S I O)
    (evt : (Nat → I) → Nat → Prop) (goal : (Nat → I) → Nat → ℝ) : Prop :=
  ∀ (inp : Nat → I) (t : Nat), evt inp t →
    ∃ k, k ≤ D ∧ obs (C.eval inp (t + k)) = goal inp t

/-- A larger deadline is still a valid bound. -/
theorem costRefines_mono {S I O : Type} (obs : O → ℝ) {D D' : Nat}
    {C : SeqCircuit S I O} {evt : (Nat → I) → Nat → Prop}
    {goal : (Nat → I) → Nat → ℝ} (h : CostRefines obs D C evt goal) (hD : D ≤ D') :
    CostRefines obs D' C evt goal :=
  fun inp t he => by
    obtain ⟨k, hk, hobs⟩ := h inp t he
    exact ⟨k, le_trans hk hD, hobs⟩

/-- **Embedding.**  A constant-shift refinement with zero error is a
deadline refinement with `D = l`.  The converse fails on the AXI4-Lite write
channel (`SilicaMine.Spec.axi_write_no_const_latency`), which is why the
deadline form is needed rather than convenient. -/
theorem costRefines_of_latencyRefines {S I O : Type} (obs : O → ℝ) {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs 0 l C F) :
    CostRefines obs l C (fun _ _ => True) (fun inp t => obs (F inp t)) :=
  fun inp t _ => ⟨l, le_rfl, by
    have h' : |obs (C.eval inp (t + l)) - obs (F inp t)| = 0 :=
      le_antisymm (h inp t) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h')⟩

end SilicaMine.Core

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## AXI4-Lite write-transaction cost -/

/-- The pointwise B-valid observation: 1 when a write response is on the wire. -/
def bObs {AddrW DataW : Nat} (o : AxiSlaveOutput AddrW DataW) : ℝ :=
  if o.b.valid then 1 else 0

/-- The cycle-local write-request specification: a response is due in the same
cycle in which AW and W are both offered.  This is the natural `StreamSpec`
reading of "the write completes", and it is the specification the constant-shift
relation is compared against in `axi_write_no_const_latency`. -/
def axiWriteSpec {AddrW DataW : Nat} (inp : Nat → AxiSlaveInput AddrW DataW) (t : Nat) :
    AxiSlaveOutput AddrW DataW where
  awready := true
  wready := true
  b := { resp := AxiResp.OKAY, valid := (inp t).aw.valid && (inp t).w.valid }
  arready := true
  r := { data := 0, resp := AxiResp.OKAY, valid := false }

/-- The canonical write stream: AW is offered at cycle `u` (and nowhere else), W
at cycle `u + c` (and nowhere else), B is always ready, no reads.  `c` is the
AW/W skew. -/
def awFirstStream {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c : Nat) : Nat → AxiSlaveInput AddrW DataW :=
  fun t =>
    { aw := { addr := a, prot := 0, valid := decide (t = u) }
      w := { data := d, strb := BitVec.allOnes DataW, valid := decide (t = u + c) }
      bready := true
      ar := { addr := 0, prot := 0, valid := false }
      rready := true }

/-- **Exact write-completion cost.**  On `awFirstStream a d u c` a B response is
on the wire in exactly one cycle, `u + c + 1`: the transaction issued at `u`
costs `1 + c` cycles, so the cost is a function of the handshake skew `c`, not a
constant of the design. -/
theorem axi_write_cost_eq {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c : Nat) :
    ∀ j, ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream a d u c) j).b.valid
      = true ↔ j = u + c + 1 := sorry

/-- **Certified WCET of a write whose W beat is at most `S` cycles late.** -/
theorem axi_write_wcet {AddrW DataW : Nat} (u S : Nat) :
    ∃ k, k ≤ S + 1 ∧
      bObs (AddrW := AddrW) (DataW := DataW)
        ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream 0 0 u S) (u + k)) = 1 := sorry

/-- The same WCET as an instance of the deadline relation. -/
theorem axi_write_costRefines (AddrW DataW S : Nat) :
    CostRefines (bObs (AddrW := AddrW) (DataW := DataW)) (S + 1)
      (axi4LiteSlaveCircuit AddrW DataW)
      (fun inp t => ∃ c, c ≤ S ∧ inp = awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) t c)
      (fun _ _ => 1) := sorry

/-- **Impossibility: no constant shift carries the write cost.**  For every
shift `l` and every error budget `ε < 1` there is an input stream and a cycle at
which the B-channel observation is off by 1: the response to a write whose W
beat is `l` cycles late lands exactly at the cycle that a shift `l` maps the
specification's (empty) cycle 4 onto.  Hence `LatencyRefines` cannot state the
AXI4-Lite write cost, for any `l`; the deadline form with `D = 2` can. -/
theorem axi_write_no_const_latency (AddrW DataW : Nat) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (bObs (AddrW := AddrW) (DataW := DataW)) ε l
      (axi4LiteSlaveCircuit AddrW DataW)
      (axiWriteSpec (AddrW := AddrW) (DataW := DataW)) := sorry

/-- Sharpness of the WCET: with a one-cycle skew (`c = 1`) the response is not
on the wire at `u + 1`, so cost 2 is attained and `D = 1` is not a bound. -/
theorem axi_write_cost_two_attained (AddrW DataW : Nat) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval
        (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 0 1) 2).b.valid = true ∧
      ((axi4LiteSlaveCircuit AddrW DataW).eval
        (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 0 1) 1).b.valid = false := sorry

end SilicaMine.Spec
