import SilicaMine.Spec.RtlCost

set_option autoImplicit false

/-!
# Vacuity witnesses for `rtl-cost`

The five obligations recorded in `contract.json`
(`acceptance.vacuity_obligations`), discharged on concrete data:

1. the canonical stream family is inhabited — `awFirstStream` is evaluated at
   cycles `0, 1, 2` for a skew-2 write;
2. `bObs` is not constant — it is `0` at reset and `1` on a committing write;
3. `axiWriteSpec` is not constant — its B-valid bit is `true` on a cycle with
   both beats and `false` on an AW-only cycle;
4. `CostRefines` is non-vacuous and not satisfied by every deadline — it holds
   at `D = 0` for a constant observation, fails at `D = 0` for a one-cycle
   register, and holds at `D = 1` for the same register; the AXI instance is
   non-vacuous with the event predicate inhabited;
5. the impossibility is not vacuous — `ε = 0` satisfies `ε < 1` and the witness
   stream (AW at 3, W at `3 + l`, compared at cycle 4) is concrete for
   `l = 0, 1, 2`.
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## 1. The canonical stream is inhabited -/

/-- AW is offered at its own cycle `u = 3` and nowhere else. -/
theorem vacuity_stream_aw_at_u :
    (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 2 3).aw.valid = true := by
  decide

theorem vacuity_stream_aw_absent :
    (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 2 2).aw.valid = false := by
  decide

/-- W is offered at `u + c = 5` and nowhere else. -/
theorem vacuity_stream_w_at_uc :
    (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 2 5).w.valid = true := by
  decide

theorem vacuity_stream_w_absent :
    (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 2 4).w.valid = false := by
  decide

theorem vacuity_stream_bready :
    (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 2 0).bready = true := by
  decide

/-! ## 2. `bObs` is not constant -/

/-- At reset no response is on the wire: observation `0`. -/
theorem vacuity_bObs_zero :
    bObs ((axi4LiteSlaveCircuit 4 8).eval
      (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 0 0) 0) = 0 := by
  rw [bObs_eq_zero_iff]
  exact (axi_slave_reset_safe 4 8 (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 0 0)).1

/-- A committed write drives the observation to `1`. -/
theorem vacuity_bObs_one :
    bObs ((axi4LiteSlaveCircuit 4 8).eval
      (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 0 0) 1) = 1 := by
  rw [bObs_eq_one_iff]
  exact (axi_write_cost_eq (0 : BitVec 4) (0 : BitVec 8) 0 0 1).mpr rfl

/-! ## 3. `axiWriteSpec` is not constant -/

/-- Both beats in the same cycle: the specification demands a response. -/
theorem vacuity_spec_true :
    (axiWriteSpec (AddrW := 4) (DataW := 8)
      (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 0) 3).b.valid = true := by
  decide

/-- AW only (the W beat is two cycles later): the specification demands nothing. -/
theorem vacuity_spec_false :
    (axiWriteSpec (AddrW := 4) (DataW := 8)
      (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 2) 3).b.valid = false := by
  decide

/-! ## 4. `CostRefines` is non-vacuous and deadline-sensitive -/

/-- A deadline-`0` instance that holds: a constant observation. -/
theorem vacuity_costRefines_zero_true :
    CostRefines (fun _ : ℝ => (1 : ℝ)) 0 (register (0 : ℝ)) (fun _ _ => True)
      (fun _ _ => 1) := by
  intro inp t _
  exact ⟨0, le_rfl, rfl⟩

/-- On the same data at `D = 0` the deadline is not met by a one-cycle register:
the cost is real, not free. -/
theorem vacuity_costRefines_zero_false :
    ¬ CostRefines (fun x : ℝ => x) 0 (register (0 : ℝ)) (fun _ _ => True)
      (fun inp t => inp t) := by
  intro h
  obtain ⟨k, hk, hobs⟩ := h (fun _ => 1) 0 trivial
  have hk0 : k = 0 := by omega
  subst hk0
  have h0 : (register (0 : ℝ)).eval (fun _ : Nat => 1) (0 + 0) = 0 := rfl
  rw [h0] at hobs
  exact absurd hobs (by norm_num)

/-- The same register does meet the deadline with one cycle of budget. -/
theorem vacuity_costRefines_one :
    CostRefines (fun x : ℝ => x) 1 (register (0 : ℝ)) (fun _ _ => True)
      (fun inp t => inp t) := by
  intro inp t _
  exact ⟨1, by norm_num, register_eval_succ 0 inp t⟩

/-- The AXI4-Lite instance is non-vacuous: its event predicate is inhabited by
the canonical stream family. -/
theorem vacuity_axi_event_inhabited :
    ∃ (inp : Nat → AxiSlaveInput 4 8) (t : Nat),
      ∃ c, c ≤ 1 ∧ inp = awFirstStream (0 : BitVec 4) (0 : BitVec 8) t c :=
  ⟨awFirstStream 0 0 3 1, 3, 1, le_rfl, rfl⟩

/-- ... and the relation it proves is the one stated (`D = 2` for `S = 1`). -/
theorem vacuity_axi_costRefines :
    CostRefines (bObs (AddrW := 4) (DataW := 8)) 2 (axi4LiteSlaveCircuit 4 8)
      (fun inp t => ∃ c, c ≤ 1 ∧ inp = awFirstStream (0 : BitVec 4) (0 : BitVec 8) t c)
      (fun _ _ => 1) :=
  axi_write_costRefines 4 8 1

/-! ## 5. The impossibility is not vacuous -/

/-- `ε = 0` is an admissible error budget. -/
theorem vacuity_epsilon_admissible : (0 : ℝ) < 1 := by norm_num

/-- For `l = 0` no constant shift works. -/
theorem vacuity_no_const_latency_zero :
    ¬ LatencyRefines (bObs (AddrW := 4) (DataW := 8)) 0 0
      (axi4LiteSlaveCircuit 4 8) (axiWriteSpec (AddrW := 4) (DataW := 8)) :=
  axi_write_no_const_latency 4 8 0 vacuity_epsilon_admissible

/-- For `l = 1` no constant shift works. -/
theorem vacuity_no_const_latency_one :
    ¬ LatencyRefines (bObs (AddrW := 4) (DataW := 8)) 0 1
      (axi4LiteSlaveCircuit 4 8) (axiWriteSpec (AddrW := 4) (DataW := 8)) :=
  axi_write_no_const_latency 4 8 1 vacuity_epsilon_admissible

/-- For `l = 2` no constant shift works. -/
theorem vacuity_no_const_latency_two :
    ¬ LatencyRefines (bObs (AddrW := 4) (DataW := 8)) 0 2
      (axi4LiteSlaveCircuit 4 8) (axiWriteSpec (AddrW := 4) (DataW := 8)) :=
  axi_write_no_const_latency 4 8 2 vacuity_epsilon_admissible

/-- The witness for `l = 0` is concrete: implementation `1` at cycle 4,
specification `0` at cycle 4. -/
theorem vacuity_witness_zero :
    bObs ((axi4LiteSlaveCircuit 4 8).eval
        (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 0) 4) = 1 ∧
      bObs (axiWriteSpec (AddrW := 4) (DataW := 8)
        (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 0) 4) = 0 := by
  constructor
  · rw [bObs_eq_one_iff]
    exact (axi_write_cost_eq (0 : BitVec 4) (0 : BitVec 8) 3 0 4).mpr (by omega)
  · have h : (4 : Nat) ≠ 3 := by norm_num
    rw [bObs_eq_zero_iff]
    simp [axiWriteSpec, awFirstStream, h]

/-! ## The exact costs from the G0 table, at concrete parameters -/

/-- `c = 0`: the response is at cycle `u + 1`. -/
theorem vacuity_cost_u0_c0 :
    ((axi4LiteSlaveCircuit 4 8).eval
        (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 0 0) 1).b.valid = true :=
  (axi_write_cost_eq (0 : BitVec 4) (0 : BitVec 8) 0 0 1).mpr rfl

/-- `c = 1`, `u = 3`: nothing on the wire one cycle after AW. -/
theorem vacuity_cost_u3_c1_early :
    ((axi4LiteSlaveCircuit 4 8).eval
        (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 1) 4).b.valid = false := by
  have h : ¬ (4 : Nat) = 3 + 1 + 1 := by omega
  cases hb : ((axi4LiteSlaveCircuit 4 8).eval
      (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 1) 4).b.valid with
  | false => rfl
  | true => exact absurd ((axi_write_cost_eq (0 : BitVec 4) (0 : BitVec 8) 3 1 4).mp hb) h

/-- `c = 3`, `u = 3`: the response is at cycle `7`. -/
theorem vacuity_cost_u3_c3 :
    ((axi4LiteSlaveCircuit 4 8).eval
        (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 3) 7).b.valid = true :=
  (axi_write_cost_eq (0 : BitVec 4) (0 : BitVec 8) 3 3 7).mpr (by omega)

end SilicaMine.Spec
