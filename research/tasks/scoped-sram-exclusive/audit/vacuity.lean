import SilicaMine.Spec.ScopedSramExclusive

/-!
# Vacuity witnesses for `scoped-sram-exclusive` (issue #113)

Concrete instantiations of all frozen contract witnesses:

* (a) `D = 2, a = 0` write-only known stream satisfies `SramExclusiveKnownProtocol`;
  the positive zero-error scoped recovery theorem instantiates at `l = 0` and
  cycle 5 with both `xTopObs` observations 0;
* (b) frozen `memCollisionStream 0` satisfies `SramDinKnown`, violates
  `SramExclusive` at cycle 0, is admitted by `SramProtocolWithoutExclusivity`,
  and at `ε = 1 / 2` yields failure of the scoped claim;
* (c) `memUnknownDinStream 0` satisfies `SramExclusive`, violates `SramDinKnown`
  at cycle 0 with `din = .x`, is admitted by `SramProtocolWithoutKnownDin`,
  taints cell 0 to `.x` at cycle `1 + l`, and at `ε = 1 / 2` yields failure;
* (d) all four interface laws instantiate concretely, including the correct
  contravariant protocol monotonicity, while the reversed-orientation regression
  witness is exhibited at `D = 2, a = 0, l = 0`;
* (e) `mem_scoped_observer_value_mismatch` instantiates the concrete
  `.cst false` vs `.cst true` disagreement with both `xTopObs = 0`;
* (f) `mem_scoped_uninit_circuit_not_recovered` instantiates the #89 separation
  at `D = 2, a = 0`.

This file contains concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Vacuity

open SilicaMine.Core
open SilicaMine.Spec

/-! ## (a) Clean protocol witness and positive recovery at D = 2, a = 0 -/

example : SramExclusiveKnownProtocol (D := 2)
    (memExclusiveKnownStream (0 : Fin 2)) :=
  sramExclusiveKnownProtocol_witness (0 : Fin 2)

example : SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := 2))
    (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  mem_scoped_exclusive_latencyRefines 2 (0 : Fin 2) 0

example : |xTopObs (0 : Fin 2)
      ((memCircuit 2).eval (memExclusiveKnownStream (0 : Fin 2)) (5 + 0)) -
    xTopObs (0 : Fin 2)
      (memFreeStreamSpec (0 : Fin 2) false
        (memExclusiveKnownStream (0 : Fin 2)) 5)| ≤ (0 : ℝ) :=
  mem_scoped_exclusive_latencyRefines 2 (0 : Fin 2) 0
    (memExclusiveKnownStream (0 : Fin 2))
    (sramExclusiveKnownProtocol_witness (0 : Fin 2)) 5

example : xTopObs (0 : Fin 2)
      ((memCircuit 2).eval (memExclusiveKnownStream (0 : Fin 2)) 5) = 0 :=
  mem_scoped_nonvacuous.2.1

example : xTopObs (0 : Fin 2)
      (memFreeStreamSpec (0 : Fin 2) false
        (memExclusiveKnownStream (0 : Fin 2)) 5) = 0 :=
  mem_scoped_nonvacuous.2.2.1

/-! ## (b) Exclusivity clause witness: collision stream -/

example : SramDinKnown (memCollisionStream (0 : Fin 2)) :=
  (memCollisionStream_clauses (0 : Fin 2)).1

example : ¬ SramExclusive (memCollisionStream (0 : Fin 2)) :=
  (memCollisionStream_clauses (0 : Fin 2)).2.1

example : (memCollisionStream (0 : Fin 2) 0).we = .one ∧
    (memCollisionStream (0 : Fin 2) 0).re = .one ∧
    (memCollisionStream (0 : Fin 2) 0).raddr =
      (memCollisionStream (0 : Fin 2) 0).waddr :=
  ⟨(memCollisionStream_clauses (0 : Fin 2)).2.2.1,
    (memCollisionStream_clauses (0 : Fin 2)).2.2.2.1,
    (memCollisionStream_clauses (0 : Fin 2)).2.2.2.2⟩

example : SramProtocolWithoutExclusivity (memCollisionStream (0 : Fin 2)) :=
  (memCollisionStream_clauses (0 : Fin 2)).1

example : ¬ SramScopedLatencyRefines
    (SramProtocolWithoutExclusivity (D := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  (mem_scoped_drops_exclusivity_counterexample 2 (0 : Fin 2) 0
    (ε := 1 / 2) (by norm_num)).2

/-! ## (c) Known-din clause witness: unknown-din write stream -/

example : SramExclusive (memUnknownDinStream (0 : Fin 2)) :=
  (memUnknownDinStream_clauses (0 : Fin 2)).1

example : ¬ SramDinKnown (memUnknownDinStream (0 : Fin 2)) :=
  (memUnknownDinStream_clauses (0 : Fin 2)).2.1

example : (memUnknownDinStream (0 : Fin 2) 0).din = .x :=
  (memUnknownDinStream_clauses (0 : Fin 2)).2.2

example : SramProtocolWithoutKnownDin (memUnknownDinStream (0 : Fin 2)) :=
  (memUnknownDinStream_clauses (0 : Fin 2)).1

example : (((memCircuit 2).eval (memUnknownDinStream (0 : Fin 2)) (1 + 0))
      (0 : Fin 2)).reg = .x :=
  memUnknownDinStream_reg_x_at_eval 2 (0 : Fin 2) 0

example : (((memCircuit 2).eval (memUnknownDinStream (0 : Fin 2)) (1 + 3))
      (0 : Fin 2)).reg = .x :=
  memUnknownDinStream_reg_x_at_eval 2 (0 : Fin 2) 3

example : ¬ SramScopedLatencyRefines
    (SramProtocolWithoutKnownDin (D := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  (mem_scoped_drops_known_din_counterexample 2 (0 : Fin 2) 0
    (ε := 1 / 2) (by norm_num)).2

/-! ## (d) Interface laws, contravariant monotonicity and reversed regression -/

example :
    SramScopedLatencyRefines (@SramUnrestrictedProtocol (SRAMInput 2))
      (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
      (memFreeStreamSpec (0 : Fin 2) false) ↔
    LatencyRefines (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
      (memFreeStreamSpec (0 : Fin 2) false) :=
  sramScoped_unrestricted_iff (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false)

example : SramScopedLatencyRefines (@SramUnrestrictedProtocol ℝ) id 0 1
    (mapApprox id 0 0) (fun inp t => id (inp t)) :=
  sramScoped_of_latencyRefines (P := @SramUnrestrictedProtocol ℝ) id
    (mapApprox_latency id 0 0 (by norm_num))

example : SramScopedLatencyRefines
    (fun inp : Nat → SRAMInput 2 =>
      SramExclusiveKnownProtocol inp ∧ (0 : Nat) = 0)
    (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  sramScoped_mono_protocol_contravariant
    (P := SramExclusiveKnownProtocol (D := 2))
    (Q := fun inp : Nat → SRAMInput 2 =>
      SramExclusiveKnownProtocol inp ∧ (0 : Nat) = 0)
    (fun _ h => h.1) (xTopObs (0 : Fin 2))
    (mem_scoped_exclusive_latencyRefines 2 (0 : Fin 2) 0)

example : SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  sramScoped_mono_error (xTopObs (0 : Fin 2)) (ε := 0) (ε' := 1 / 2)
    (l := 3) (mem_scoped_exclusive_latencyRefines 2 (0 : Fin 2) 3)
    (by norm_num)

example :
    (∀ inp : Nat → SRAMInput 2,
        SramExclusiveKnownProtocol inp → SramUnrestrictedProtocol inp) ∧
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := 2))
      (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
      (memFreeStreamSpec (0 : Fin 2) false) ∧
    ¬ SramScopedLatencyRefines (@SramUnrestrictedProtocol (SRAMInput 2))
      (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
      (memFreeStreamSpec (0 : Fin 2) false) :=
  mem_scoped_reversed_protocol_orientation_counterexample 2 (0 : Fin 2) 0

example : ¬ SramScopedLatencyRefines (@SramUnrestrictedProtocol (SRAMInput 2))
    (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  (mem_scoped_reversed_protocol_orientation_counterexample 2 (0 : Fin 2)
    0).2.2

/-! ## (e) Observer limitation witness: .cst false vs .cst true, both xTopObs 0 -/

example : xDet (((memCircuit 2).eval
      (memReadOnlyKnownStream (0 : Fin 2)) 1) 0) = .cst false ∧
    xDet (memFreeStreamSpec (0 : Fin 2) false
      (memReadOnlyKnownStream (0 : Fin 2)) 1 0) = .cst true :=
  ⟨mem_scoped_observer_value_mismatch.2.1,
    mem_scoped_observer_value_mismatch.2.2.1⟩

example : xTopObs (0 : Fin 2)
      ((memCircuit 2).eval (memReadOnlyKnownStream (0 : Fin 2)) 1) = 0 ∧
    xTopObs (0 : Fin 2)
      (memFreeStreamSpec (0 : Fin 2) false
        (memReadOnlyKnownStream (0 : Fin 2)) 1) = 0 :=
  ⟨mem_scoped_observer_value_mismatch.2.2.2.1,
    mem_scoped_observer_value_mismatch.2.2.2.2⟩

/-! ## (f) #89 boundary separation at D = 2, a = 0 -/

example : SramExclusiveKnownProtocol (D := 2)
    (memUninitStream (0 : Fin 2)) :=
  (mem_scoped_uninit_circuit_not_recovered 2 (0 : Fin 2) 0).1

example : ¬ SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := 2))
    (xTopObs (0 : Fin 2)) 0 0 (memUninitCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  (mem_scoped_uninit_circuit_not_recovered 2 (0 : Fin 2) 0).2

example : ¬ SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := 2))
    (xTopObs (0 : Fin 2)) 0 3 (memUninitCircuit 2)
    (memFreeStreamSpec (0 : Fin 2) false) :=
  (mem_scoped_uninit_circuit_not_recovered 2 (0 : Fin 2) 3).2

/-! ## Headline instantiation at D = 2, a = 0, l = 0 -/

example :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := 2))
        (xTopObs (0 : Fin 2)) 0 0 (memCircuit 2)
        (memFreeStreamSpec (0 : Fin 2) false) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines
          (SramProtocolWithoutExclusivity (D := 2))
          (xTopObs (0 : Fin 2)) ε 0 (memCircuit 2)
          (memFreeStreamSpec (0 : Fin 2) false)) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines
          (SramProtocolWithoutKnownDin (D := 2))
          (xTopObs (0 : Fin 2)) ε 0 (memCircuit 2)
          (memFreeStreamSpec (0 : Fin 2) false)) :=
  mem_scoped_exclusive_recovery_and_clause_necessity 2 (0 : Fin 2) 0

end SilicaMine.Spec.ScopedSramExclusive.Vacuity
