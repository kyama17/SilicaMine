import SilicaMine.Core.CostRefinement
import SilicaMine.Protocol.Axi4Lite

set_option autoImplicit false

/-!
# Cost-indexed property transfer over the RTL-corresponded AXI4-Lite slave

`SilicaMine/Protocol/Axi4Lite.lean` models `rtl/axi4_lite_slave.sv` as a
`SeqCircuit`: the slave accepts AW and W independently, captures whichever beat
arrives first in `awpend`/`wpend`, commits the write when both are present, and
registers the B response one cycle after the commit.

This module prices that transaction.  For a stream whose AW beat is offered at
cycle `u` and whose W beat trails it by `c` cycles, the B response is on the
wire in **exactly one** cycle, `u + c + 1` (`axi_write_cost_eq`).  The cost is
therefore `1 + c` — a function of the handshake skew, not a constant of the
design — which yields

* a sharp WCET `S + 1` for a skew bounded by `S` (`axi_write_wcet`), with `2`
  the bound for the AXI4-Lite obligation `c ≤ 1` and `D = 1` refuted
  (`axi_write_cost_two_attained`);
* an instance of the deadline relation `CostRefines` (`axi_write_costRefines`);
* the **impossibility** of any constant-shift refinement against the
  cycle-local write specification (`axi_write_no_const_latency`): for every
  `l` and every `ε < 1` the relation `LatencyRefines` fails, so the write cost
  of this channel is not expressible in the shift-indexed relation at all.

Together with `SilicaMine.Core.costRefines_of_latencyRefines` (the shift form
embeds in the deadline form) this is the separation: the deadline relation
`CostRefines` can state the AXI4-Lite write cost and the shift relation cannot.

Scope: the cost is proved about the transition system, not extracted from
SystemVerilog; `rtl/axi4_lite_slave.sv` ↔ `axiStep` is a trusted transcription
(see `docs/rtl_correspondence.md`).
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

variable {AddrW DataW : Nat}

/-! ## Observation, specification, canonical stream -/

/-- The pointwise B-valid observation: `1` when a write response is on the wire,
`0` otherwise. -/
def bObs {AddrW DataW : Nat} (o : AxiSlaveOutput AddrW DataW) : ℝ :=
  if o.b.valid then 1 else 0

/-- The observation is `1` exactly when a response is on the wire. -/
theorem bObs_eq_one_iff {AddrW DataW : Nat} (o : AxiSlaveOutput AddrW DataW) :
    bObs o = 1 ↔ o.b.valid = true := by
  simp [bObs]

/-- The observation is `0` exactly when no response is on the wire. -/
theorem bObs_eq_zero_iff {AddrW DataW : Nat} (o : AxiSlaveOutput AddrW DataW) :
    bObs o = 0 ↔ o.b.valid = false := by
  simp [bObs]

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

@[simp] theorem awFirstStream_aw_valid {AddrW DataW : Nat} (a : BitVec AddrW)
    (d : BitVec DataW) (u c t : Nat) :
    (awFirstStream a d u c t).aw.valid = decide (t = u) := rfl

@[simp] theorem awFirstStream_w_valid {AddrW DataW : Nat} (a : BitVec AddrW)
    (d : BitVec DataW) (u c t : Nat) :
    (awFirstStream a d u c t).w.valid = decide (t = u + c) := rfl

@[simp] theorem awFirstStream_bready {AddrW DataW : Nat} (a : BitVec AddrW)
    (d : BitVec DataW) (u c t : Nat) :
    (awFirstStream a d u c t).bready = true := rfl

@[simp] theorem awFirstStream_ar_valid {AddrW DataW : Nat} (a : BitVec AddrW)
    (d : BitVec DataW) (u c t : Nat) :
    (awFirstStream a d u c t).ar.valid = false := rfl

@[simp] theorem awFirstStream_rready {AddrW DataW : Nat} (a : BitVec AddrW)
    (d : BitVec DataW) (u c t : Nat) :
    (awFirstStream a d u c t).rready = true := rfl

/-! ## Trajectory and Boolean helpers -/

/-- State of the slave at cycle `j` on `awFirstStream a d u c`. -/
private abbrev Traj {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c j : Nat) : AxiSlaveState AddrW DataW :=
  (axi4LiteSlaveCircuit AddrW DataW).run (awFirstStream a d u c) j

private theorem decide_true_of {p : Prop} [Decidable p] (h : p) : decide p = true :=
  decide_eq_true h

private theorem decide_false_of {p : Prop} [Decidable p] (h : ¬ p) : decide p = false :=
  decide_eq_false_iff_not.mpr h

/-- The AW beat at cycle `u`. -/
private theorem awv_true {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c t : Nat) (h : t = u) : (awFirstStream a d u c t).aw.valid = true := by
  rw [awFirstStream_aw_valid]
  exact decide_true_of h

/-- Any other cycle carries no AW beat. -/
private theorem awv_false {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c t : Nat) (h : t ≠ u) : (awFirstStream a d u c t).aw.valid = false := by
  rw [awFirstStream_aw_valid]
  exact decide_false_of h

/-- The W beat at cycle `u + c`. -/
private theorem wv_true {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c t : Nat) (h : t = u + c) : (awFirstStream a d u c t).w.valid = true := by
  rw [awFirstStream_w_valid]
  exact decide_true_of h

/-- Any other cycle carries no W beat. -/
private theorem wv_false {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c t : Nat) (h : t ≠ u + c) : (awFirstStream a d u c t).w.valid = false := by
  rw [awFirstStream_w_valid]
  exact decide_false_of h

/-! ## One-step lemmas

The transition is analysed once, in the four shapes that occur on the canonical
stream: a quiet cycle (no beat valid), an AW-only cycle, a committing cycle, and
a drain cycle (B valid and acknowledged). -/

/-- A cycle in which neither beat is valid: the state is untouched. -/
private theorem step_quiet {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hb : s.bvalid = false) (hw : s.wpend = false)
    (haw : inp.aw.valid = false) (hww : inp.w.valid = false) :
    (axiStep s inp).awpend = s.awpend ∧ (axiStep s inp).wpend = false ∧
      (axiStep s inp).bvalid = false := by
  have hc : s.writeCommit inp = false := by
    simp [AxiSlaveState.writeCommit, AxiSlaveState.writeAvailable, fire, haw, hww, hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (axiStep s inp).awpend = s.awpendNext inp from rfl, AxiSlaveState.awpendNext,
      hc, fire, haw]
    simp
  · rw [show (axiStep s inp).wpend = s.wpendNext inp from rfl, AxiSlaveState.wpendNext,
      hc, fire, hww, hw]
    rfl
  · rw [show (axiStep s inp).bvalid = s.bvalidNext inp from rfl, AxiSlaveState.bvalidNext,
      hc, hb]
    rfl

/-- A cycle in which only the AW beat is valid: the address is captured. -/
private theorem step_aw_only {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hb : s.bvalid = false) (ha : s.awpend = false)
    (hw : s.wpend = false) (hav : inp.aw.valid = true) (hww : inp.w.valid = false) :
    (axiStep s inp).awpend = true ∧ (axiStep s inp).wpend = false ∧
      (axiStep s inp).bvalid = false := by
  have hc : s.writeCommit inp = false := by
    simp [AxiSlaveState.writeCommit, AxiSlaveState.writeAvailable, fire, hav, hww, hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (axiStep s inp).awpend = s.awpendNext inp from rfl, AxiSlaveState.awpendNext,
      hc, fire, hav, AxiSlaveState.awready, ha, hb]
    rfl
  · rw [show (axiStep s inp).wpend = s.wpendNext inp from rfl, AxiSlaveState.wpendNext,
      hc, fire, hww, hw]
    rfl
  · rw [show (axiStep s inp).bvalid = s.bvalidNext inp from rfl, AxiSlaveState.bvalidNext,
      hc, hb]
    rfl

/-- Both beats are valid on the wire this cycle and the write commits. -/
private theorem commit_of_both {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hb : s.bvalid = false) (hw : s.wpend = false)
    (hav : inp.aw.valid = true) (hww : inp.w.valid = true) :
    s.writeCommit inp = true := by
  cases ha : s.awpend <;>
    simp [AxiSlaveState.writeCommit, AxiSlaveState.writeAvailable, AxiSlaveState.awready,
      AxiSlaveState.wready, fire, hav, hww, hw, hb, ha]

/-- The address was captured earlier and the W beat arrives this cycle: the
write commits without an AW beat on the wire. -/
private theorem commit_of_captured {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hb : s.bvalid = false) (ha : s.awpend = true)
    (hww : inp.w.valid = true) : s.writeCommit inp = true := by
  cases hw : s.wpend <;>
    simp [AxiSlaveState.writeCommit, AxiSlaveState.writeAvailable, AxiSlaveState.wready,
      fire, ha, hww, hb, hw]

/-- A committing cycle: both capture flags are cleared and B is raised. -/
private theorem step_commit {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hc : s.writeCommit inp = true) :
    (axiStep s inp).awpend = false ∧ (axiStep s inp).wpend = false ∧
      (axiStep s inp).bvalid = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (axiStep s inp).awpend = s.awpendNext inp from rfl, AxiSlaveState.awpendNext, hc]
    simp
  · rw [show (axiStep s inp).wpend = s.wpendNext inp from rfl, AxiSlaveState.wpendNext, hc]
    simp
  · rw [show (axiStep s inp).bvalid = s.bvalidNext inp from rfl, AxiSlaveState.bvalidNext, hc]
    rfl

/-- A cycle in which the response is on the wire and acknowledged: B drops. -/
private theorem step_drain {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hb : s.bvalid = true) (ha : s.awpend = false)
    (hw : s.wpend = false) (hbw : inp.bready = true) (hav : inp.aw.valid = false)
    (hww : inp.w.valid = false) :
    (axiStep s inp).awpend = false ∧ (axiStep s inp).wpend = false ∧
      (axiStep s inp).bvalid = false := by
  have hc : s.writeCommit inp = false := by
    simp [AxiSlaveState.writeCommit, AxiSlaveState.writeAvailable, fire, hav, hww, ha, hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (axiStep s inp).awpend = s.awpendNext inp from rfl, AxiSlaveState.awpendNext,
      hc, fire, hav, ha]
    rfl
  · rw [show (axiStep s inp).wpend = s.wpendNext inp from rfl, AxiSlaveState.wpendNext,
      hc, fire, hww, hw]
    rfl
  · rw [show (axiStep s inp).bvalid = s.bvalidNext inp from rfl, AxiSlaveState.bvalidNext,
      hc, hb, hbw]
    rfl

/-! ## Flags along the trajectory -/

/-- Complete flag description of the trajectory: the address capture flag is
raised exactly on the cycles strictly between the AW beat and the W beat, the
data capture flag is never raised (the W beat always commits immediately), and
the response register is high in exactly one cycle, `u + c + 1`. -/
private theorem flags {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c : Nat) (j : Nat) :
    (Traj a d u c j).awpend = decide (u < j ∧ j ≤ u + c) ∧
      (Traj a d u c j).wpend = false ∧
      (Traj a d u c j).bvalid = decide (j = u + c + 1) := by
  induction j with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · have h : ¬ (u < 0 ∧ 0 ≤ u + c) := by omega
        rw [decide_false_of h]
        simp [Traj, axi4LiteSlaveCircuit, AxiSlaveState.init]
      · simp [Traj, axi4LiteSlaveCircuit, AxiSlaveState.init]
      · have h : ¬ (0 = u + c + 1) := by omega
        rw [decide_false_of h]
        simp [Traj, axi4LiteSlaveCircuit, AxiSlaveState.init]
  | succ n ih =>
      obtain ⟨haw, hwp, hbv⟩ := ih
      unfold Traj at *
      have hrun : (axi4LiteSlaveCircuit AddrW DataW).run (awFirstStream a d u c) (n + 1) =
          axiStep ((axi4LiteSlaveCircuit AddrW DataW).run (awFirstStream a d u c) n)
            (awFirstStream a d u c n) := rfl
      rw [hrun]
      rcases Nat.lt_or_ge n u with hlt | hge
      · -- (A) `n < u`: nothing is offered, the state is untouched
        have hbvc : (Traj a d u c n).bvalid = false := by
          have h : ¬ (n = u + c + 1) := by omega
          rw [hbv]
          exact decide_false_of h
        have hawp : (Traj a d u c n).awpend = false := by
          have h : ¬ (u < n ∧ n ≤ u + c) := by omega
          rw [haw]
          exact decide_false_of h
        obtain ⟨hA, hW, hB⟩ :=
          step_quiet _ _ hbvc hwp (awv_false a d u c n (by omega)) (wv_false a d u c n (by omega))
        refine ⟨?_, ?_, ?_⟩
        · have h : ¬ (u < n + 1 ∧ n + 1 ≤ u + c) := by omega
          rw [hA, hawp]
          exact (decide_false_of h).symm
        · exact hW
        · have h : ¬ (n + 1 = u + c + 1) := by omega
          rw [hB]
          exact (decide_false_of h).symm
      · rcases Nat.eq_or_lt_of_le hge with heq | hgt
        · -- (B) `n = u`: the AW beat is on the wire
          subst heq
          rcases Nat.eq_zero_or_pos c with hc0 | hcpos
          · -- (B1) `c = 0`: AW and W coincide and the write commits
            have hbvc : (Traj a d u c u).bvalid = false := by
              have h : ¬ (u = u + c + 1) := by omega
              rw [hbv]
              exact decide_false_of h
            have hc := commit_of_both _ _ hbvc hwp
              (awv_true a d u c u (by omega)) (wv_true a d u c u (by omega))
            obtain ⟨hA, hW, hB⟩ := step_commit _ _ hc
            refine ⟨?_, ?_, ?_⟩
            · have h : ¬ (u < u + 1 ∧ u + 1 ≤ u + c) := by omega
              rw [hA]
              exact (decide_false_of h).symm
            · exact hW
            · have h : u + 1 = u + c + 1 := by omega
              rw [hB]
              exact (decide_true_of h).symm
          · -- (B2) `c ≥ 1`: only the address is captured
            have hbvc : (Traj a d u c u).bvalid = false := by
              have h : ¬ (u = u + c + 1) := by omega
              rw [hbv]
              exact decide_false_of h
            have hawp : (Traj a d u c u).awpend = false := by
              have h : ¬ (u < u ∧ u ≤ u + c) := by omega
              rw [haw]
              exact decide_false_of h
            obtain ⟨hA, hW, hB⟩ := step_aw_only _ _ hbvc hawp hwp
              (awv_true a d u c u (by omega)) (wv_false a d u c u (by omega))
            refine ⟨?_, ?_, ?_⟩
            · have h : u < u + 1 ∧ u + 1 ≤ u + c := by omega
              rw [hA]
              exact (decide_true_of h).symm
            · exact hW
            · have h : ¬ (u + 1 = u + c + 1) := by omega
              rw [hB]
              exact (decide_false_of h).symm
        · -- (C) `u < n`: the address is captured or the W beat arrives
          rcases Nat.lt_or_ge n (u + c) with hltc | hgec
          · -- (C1) `u < n < u + c`: the address stays captured
            have hbvc : (Traj a d u c n).bvalid = false := by
              have h : ¬ (n = u + c + 1) := by omega
              rw [hbv]
              exact decide_false_of h
            have hawp : (Traj a d u c n).awpend = true := by
              have h : u < n ∧ n ≤ u + c := by omega
              rw [haw]
              exact decide_true_of h
            obtain ⟨hA, hW, hB⟩ :=
              step_quiet _ _ hbvc hwp
                (awv_false a d u c n (by omega)) (wv_false a d u c n (by omega))
            refine ⟨?_, ?_, ?_⟩
            · have h : u < n + 1 ∧ n + 1 ≤ u + c := by omega
              rw [hA, hawp]
              exact (decide_true_of h).symm
            · exact hW
            · have h : ¬ (n + 1 = u + c + 1) := by omega
              rw [hB]
              exact (decide_false_of h).symm
          · rcases Nat.eq_or_lt_of_le hgec with heqc | hgtc
            · -- (C2) `n = u + c`: the W beat arrives and the write commits
              have hbvc : (Traj a d u c n).bvalid = false := by
                have h : ¬ (n = u + c + 1) := by omega
                rw [hbv]
                exact decide_false_of h
              have hawp : (Traj a d u c n).awpend = true := by
                have h : u < n ∧ n ≤ u + c := by omega
                rw [haw]
                exact decide_true_of h
              have hc := commit_of_captured _ _ hbvc hawp (wv_true a d u c n (by omega))
              obtain ⟨hA, hW, hB⟩ := step_commit _ _ hc
              refine ⟨?_, ?_, ?_⟩
              · have h : ¬ (u < n + 1 ∧ n + 1 ≤ u + c) := by omega
                rw [hA]
                exact (decide_false_of h).symm
              · exact hW
              · have h : n + 1 = u + c + 1 := by omega
                rw [hB]
                exact (decide_true_of h).symm
            · -- (D) `u + c < n`: no beat is valid again
              rcases Nat.eq_or_lt_of_le (show u + c + 1 ≤ n by omega) with hd | hd
              · -- (D1) `n = u + c + 1`: the response is on the wire and drained
                have hbvt : (Traj a d u c n).bvalid = true := by
                  have h : n = u + c + 1 := by omega
                  rw [hbv]
                  exact decide_true_of h
                have hawp : (Traj a d u c n).awpend = false := by
                  have h : ¬ (u < n ∧ n ≤ u + c) := by omega
                  rw [haw]
                  exact decide_false_of h
                obtain ⟨hA, hW, hB⟩ := step_drain _ _ hbvt hawp hwp
                  (awFirstStream_bready a d u c n) (awv_false a d u c n (by omega))
                  (wv_false a d u c n (by omega))
                refine ⟨?_, ?_, ?_⟩
                · have h : ¬ (u < n + 1 ∧ n + 1 ≤ u + c) := by omega
                  rw [hA]
                  exact (decide_false_of h).symm
                · exact hW
                · have h : ¬ (n + 1 = u + c + 1) := by omega
                  rw [hB]
                  exact (decide_false_of h).symm
              · -- (D2) `u + c + 1 < n`: quiet again
                have hbvc : (Traj a d u c n).bvalid = false := by
                  have h : ¬ (n = u + c + 1) := by omega
                  rw [hbv]
                  exact decide_false_of h
                have hawp : (Traj a d u c n).awpend = false := by
                  have h : ¬ (u < n ∧ n ≤ u + c) := by omega
                  rw [haw]
                  exact decide_false_of h
                obtain ⟨hA, hW, hB⟩ :=
                  step_quiet _ _ hbvc hwp
                    (awv_false a d u c n (by omega)) (wv_false a d u c n (by omega))
                refine ⟨?_, ?_, ?_⟩
                · have h : ¬ (u < n + 1 ∧ n + 1 ≤ u + c) := by omega
                  rw [hA, hawp]
                  exact (decide_false_of h).symm
                · exact hW
                · have h : ¬ (n + 1 = u + c + 1) := by omega
                  rw [hB]
                  exact (decide_false_of h).symm

/-! ## Exact write cost -/

/-- **Exact write-completion cost.**  On `awFirstStream a d u c` a B response is
on the wire in exactly one cycle, `u + c + 1`: the transaction issued at `u`
costs `1 + c` cycles, so the cost is a function of the handshake skew `c`, not a
constant of the design. -/
theorem axi_write_cost_eq {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (u c : Nat) :
    ∀ j, ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream a d u c) j).b.valid
      = true ↔ j = u + c + 1 := by
  intro j
  have h := (flags a d u c j).2.2
  show (Traj a d u c j).bvalid = true ↔ j = u + c + 1
  rw [h]
  simp

/-- **Certified WCET of a write whose W beat is at most `S` cycles late.**  The
response is observed with cost `S + 1`; for the AXI4-Lite obligation "W within
one cycle of AW" this is `2`. -/
theorem axi_write_wcet {AddrW DataW : Nat} (u S : Nat) :
    ∃ k, k ≤ S + 1 ∧
      bObs (AddrW := AddrW) (DataW := DataW)
        ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream 0 0 u S) (u + k)) = 1 := by
  refine ⟨S + 1, le_rfl, ?_⟩
  rw [bObs_eq_one_iff, show u + (S + 1) = u + S + 1 from rfl]
  exact (axi_write_cost_eq _ _ u S (u + S + 1)).mpr rfl

/-- Sharpness of the WCET: with a one-cycle skew (`c = 1`) the response is not on
the wire at `u + 1`, so cost `2` is attained and `D = 1` is not a bound. -/
theorem axi_write_cost_two_attained (AddrW DataW : Nat) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval
        (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 0 1) 2).b.valid = true ∧
      ((axi4LiteSlaveCircuit AddrW DataW).eval
        (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 0 1) 1).b.valid = false := by
  constructor
  · exact (axi_write_cost_eq _ _ 0 1 2).mpr (by omega)
  · have h : ¬ (1 : Nat) = 0 + 1 + 1 := by omega
    cases hb1 : ((axi4LiteSlaveCircuit AddrW DataW).eval
        (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 0 1) 1).b.valid with
    | false => rfl
    | true => exact absurd ((axi_write_cost_eq _ _ 0 1 1).mp hb1) h

/-- The same WCET as an instance of the deadline relation: for every event
stream of the family "AW at `t`, W at `t + c`, `c ≤ S`" the observation `1` is
produced within `S + 1` cycles. -/
theorem axi_write_costRefines (AddrW DataW S : Nat) :
    CostRefines (bObs (AddrW := AddrW) (DataW := DataW)) (S + 1)
      (axi4LiteSlaveCircuit AddrW DataW)
      (fun inp t => ∃ c, c ≤ S ∧ inp = awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) t c)
      (fun _ _ => 1) := by
  intro inp t hev
  obtain ⟨c, hcS, rfl⟩ := hev
  refine ⟨c + 1, by omega, ?_⟩
  rw [bObs_eq_one_iff, show t + (c + 1) = t + c + 1 from rfl]
  exact (axi_write_cost_eq _ _ t c (t + c + 1)).mpr rfl

/-! ## Impossibility of a constant shift -/

/-- **Impossibility: no constant shift carries the write cost.**  For every
shift `l` and every error budget `ε < 1` there is an input stream and a cycle at
which the B-channel observation is off by 1: the response to a write whose W
beat is `l` cycles late lands exactly at the cycle that a shift `l` maps the
specification's (empty) cycle 4 onto.  Hence `LatencyRefines` cannot state the
AXI4-Lite write cost for any `l`; the deadline form with `D = 2` can
(`axi_write_costRefines`). -/
theorem axi_write_no_const_latency (AddrW DataW : Nat) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (bObs (AddrW := AddrW) (DataW := DataW)) ε l
      (axi4LiteSlaveCircuit AddrW DataW)
      (axiWriteSpec (AddrW := AddrW) (DataW := DataW)) := by
  intro h
  have hb : bObs (AddrW := AddrW) (DataW := DataW)
      ((axi4LiteSlaveCircuit AddrW DataW).eval
        (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 3 l) (4 + l)) = 1 := by
    rw [bObs_eq_one_iff, show 4 + l = 3 + l + 1 by omega]
    exact (axi_write_cost_eq _ _ 3 l (3 + l + 1)).mpr rfl
  have hs : bObs (AddrW := AddrW) (DataW := DataW)
      (axiWriteSpec (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 3 l) 4) = 0 := by
    have h43 : (4 : Nat) ≠ 3 := by norm_num
    rw [bObs_eq_zero_iff]
    simp [axiWriteSpec, awFirstStream, h43]
  have hle := h (awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) 3 l) 4
  rw [hb, hs] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec
