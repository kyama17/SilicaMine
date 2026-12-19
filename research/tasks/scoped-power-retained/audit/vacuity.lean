import SilicaMine.Spec.ScopedPowerRetained

/-!
# Vacuity witnesses for `scoped-power-retained` (issue #114)

Concrete instantiations of all frozen contract witnesses:

* (a) `powerActiveKnownStream 2` satisfies `PowerRetainedReadProtocol 0`; the
  positive zero-error scoped recovery theorem instantiates at `W = 2, j = 0,
  l = 0` with both `xTopObs` evaluations 0 and `|0 - 0| ≤ 0`;
* (b) `powerLostStream 0` satisfies `PowerProtocolWithoutKeep` (known data),
  violates `PowerSaveKeeps` at cycle 1 (`save` with `keep 0 = false`), is
  admitted by `PowerProtocolWithoutKeep`, and at `ε = 1 / 2` yields failure of
  the scoped claim;
* (c) `powerUnknownDinStream 0` satisfies `PowerSaveKeeps` vacuously (no
  save), violates `PowerDinKnown` at cycle 0 with `din 0 = .x`, is admitted by
  `PowerProtocolWithoutKnownDin 0`, taints cell 0 to `.x` at cycle `1 + l`, and
  at `ε = 1 / 2` yields failure of the scoped claim;
* (d) all four interface laws instantiate concretely, including the correct
  contravariant protocol monotonicity, while the reversed-orientation
  regression witness is exhibited at `W = 2, j = 0, l = 0`;
* (e) `power_scoped_nonvacuous` instantiates the concrete `W = 2, j = 0`
  multi-phase save/off/restore witness (mode restore at cycle 4, target cell 0
  known `.one`, neighbor cell 1 lost `.x`, circuit top observations `(0, 1)`
  against ideal `(0, 0)`);
* (f) `power_scoped_observer_value_mismatch` instantiates the concrete
  `.cst false` vs `.cst true` disagreement with both `xTopObs = 0`;
* (g) `power_scoped_reset_sticky_separation` instantiates the #85 separation
  at `W = 2, j = 0`.

This file contains concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Vacuity

open SilicaMine.Core
open SilicaMine.Spec

/-! ## (a) Clean protocol witness and positive recovery at W = 2, j = 0 -/

example : PowerRetainedReadProtocol (0 : Fin 2) (powerActiveKnownStream 2) :=
  powerRetainedReadProtocol_witness 2 (0 : Fin 2)

example : PowerScopedLatencyRefines
    (PowerRetainedReadProtocol (0 : Fin 2)) (xTopObs (0 : Fin 2))
    0 0 (powerCircuit 2) (powerFreeStreamSpec (0 : Fin 2) false) :=
  power_scoped_retained_latencyRefines 2 (0 : Fin 2) 0

example : xTopObs (0 : Fin 2)
      ((powerCircuit 2).eval (powerActiveKnownStream 2) 0) = 0 := by
  simp [xTopObs, xDet, powerCircuit, SeqCircuit.eval, SeqCircuit.run,
    powerInit, powerActiveKnownStream]

example : xTopObs (0 : Fin 2)
      (powerFreeStreamSpec (0 : Fin 2) false
        (powerActiveKnownStream 2) 0) = 0 := by
  simp [powerFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet,
    powerActiveKnownStream, powerToSkidInput]

example : |xTopObs (0 : Fin 2)
      ((powerCircuit 2).eval (powerActiveKnownStream 2) (0 + 0)) -
    xTopObs (0 : Fin 2)
      (powerFreeStreamSpec (0 : Fin 2) false
        (powerActiveKnownStream 2) 0)| ≤ (0 : ℝ) :=
  power_scoped_retained_latencyRefines 2 (0 : Fin 2) 0
    (powerActiveKnownStream 2)
    (powerRetainedReadProtocol_witness 2 (0 : Fin 2)) 0

/-! ## (b) Keep-clause witness: frozen `powerLostStream 0` -/

example : PowerProtocolWithoutKeep (powerLostStream (0 : Fin 2)) :=
  (powerLostStream_clauses (0 : Fin 2)).1

example : ¬ PowerSaveKeeps (0 : Fin 2) (powerLostStream (0 : Fin 2)) :=
  (powerLostStream_clauses (0 : Fin 2)).2.1

example : (powerLostStream (0 : Fin 2) 1).cmd = .save ∧
    (powerLostStream (0 : Fin 2) 1).keep (0 : Fin 2) = false :=
  ⟨(powerLostStream_clauses (0 : Fin 2)).2.2.1,
    (powerLostStream_clauses (0 : Fin 2)).2.2.2⟩

example : ¬ PowerScopedLatencyRefines
    (PowerProtocolWithoutKeep (W := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  (power_scoped_drops_keep_counterexample 2 (0 : Fin 2) 0
    (ε := 1 / 2) (by norm_num)).2

example : ¬ PowerScopedLatencyRefines
    (PowerProtocolWithoutKeep (W := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  power_scoped_blocks_if_admits_lost 2 (0 : Fin 2) 3
    (ε := 1 / 2) (by norm_num) (PowerProtocolWithoutKeep (W := 2))
    (powerLostStream_clauses (0 : Fin 2)).1

/-! ## (c) Known-din clause witness: `powerUnknownDinStream 0` -/

example : PowerSaveKeeps (0 : Fin 2) (powerUnknownDinStream (0 : Fin 2)) :=
  (powerUnknownDinStream_clauses (0 : Fin 2)).1

example : ¬ PowerDinKnown (powerUnknownDinStream (0 : Fin 2)) :=
  (powerUnknownDinStream_clauses (0 : Fin 2)).2.1

example : (powerUnknownDinStream (0 : Fin 2) 0).din (0 : Fin 2) = .x :=
  (powerUnknownDinStream_clauses (0 : Fin 2)).2.2

example : PowerProtocolWithoutKnownDin (0 : Fin 2)
    (powerUnknownDinStream (0 : Fin 2)) :=
  (powerUnknownDinStream_clauses (0 : Fin 2)).1

example : (((powerCircuit 2).eval (powerUnknownDinStream (0 : Fin 2))
      (1 + 0)) (0 : Fin 2)).reg = .x :=
  powerUnknownDinStream_reg_x_at_eval 2 (0 : Fin 2) 0

example : (((powerCircuit 2).eval (powerUnknownDinStream (0 : Fin 2))
      (1 + 3)) (0 : Fin 2)).reg = .x :=
  powerUnknownDinStream_reg_x_at_eval 2 (0 : Fin 2) 3

example : ¬ PowerScopedLatencyRefines
    (PowerProtocolWithoutKnownDin (0 : Fin 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  (power_scoped_drops_known_din_counterexample 2 (0 : Fin 2) 0
    (ε := 1 / 2) (by norm_num)).2

example : ¬ PowerScopedLatencyRefines
    (PowerProtocolWithoutKnownDin (0 : Fin 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 2 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  power_scoped_blocks_if_admits_unknown_din 2 (0 : Fin 2) 2
    (ε := 1 / 2) (by norm_num)
    (PowerProtocolWithoutKnownDin (0 : Fin 2))
    (powerUnknownDinStream_clauses (0 : Fin 2)).1

/-! ## (d) Interface laws, contravariant monotonicity and reversed regression -/

example :
    PowerScopedLatencyRefines (@PowerUnrestrictedProtocol (PowerInput 2))
      (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
      (powerFreeStreamSpec (0 : Fin 2) false) ↔
    LatencyRefines (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
      (powerFreeStreamSpec (0 : Fin 2) false) :=
  powerScoped_unrestricted_iff (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false)

example : PowerScopedLatencyRefines (@PowerUnrestrictedProtocol ℝ) id 0 1
    (mapApprox id 0 0) (fun inp t => id (inp t)) :=
  powerScoped_of_latencyRefines (P := @PowerUnrestrictedProtocol ℝ) id
    (mapApprox_latency id 0 0 (by norm_num))

example : PowerScopedLatencyRefines
    (fun inp : Nat → PowerInput 2 =>
      PowerRetainedReadProtocol (0 : Fin 2) inp ∧ (0 : Nat) = 0)
    (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  powerScoped_mono_protocol_contravariant
    (P := PowerRetainedReadProtocol (0 : Fin 2))
    (Q := fun inp : Nat → PowerInput 2 =>
      PowerRetainedReadProtocol (0 : Fin 2) inp ∧ (0 : Nat) = 0)
    (fun _ h => h.1) (xTopObs (0 : Fin 2))
    (power_scoped_retained_latencyRefines 2 (0 : Fin 2) 0)

example : PowerScopedLatencyRefines
    (PowerRetainedReadProtocol (0 : Fin 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  powerScoped_mono_error (xTopObs (0 : Fin 2)) (ε := 0) (ε' := 1 / 2)
    (l := 3) (power_scoped_retained_latencyRefines 2 (0 : Fin 2) 3)
    (by norm_num)

example :
    (∀ inp : Nat → PowerInput 2,
        PowerRetainedReadProtocol (0 : Fin 2) inp →
          PowerKnownDinOnlyProtocol (0 : Fin 2) inp) ∧
    PowerScopedLatencyRefines (PowerRetainedReadProtocol (0 : Fin 2))
      (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
      (powerFreeStreamSpec (0 : Fin 2) false) ∧
    ¬ PowerScopedLatencyRefines (PowerKnownDinOnlyProtocol (0 : Fin 2))
      (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
      (powerFreeStreamSpec (0 : Fin 2) false) :=
  power_scoped_reversed_protocol_orientation_counterexample 2 (0 : Fin 2) 0

example : ¬ PowerScopedLatencyRefines (PowerKnownDinOnlyProtocol (0 : Fin 2))
    (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
    (powerFreeStreamSpec (0 : Fin 2) false) :=
  (power_scoped_reversed_protocol_orientation_counterexample 2 (0 : Fin 2)
    0).2.2

/-! ## (e) W = 2, j = 0 multi-phase save/off/restore non-vacuity witness -/

example :
    PowerRetainedReadProtocol (0 : Fin 2)
        (powerRetainedTargetStream (0 : Fin 2)) ∧
      (((powerCircuit 2).run
          (powerRetainedTargetStream (0 : Fin 2)) 4).mode = .restore) ∧
      (((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) 0).reg = .one ∧
      (((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) 1).reg = .x ∧
      xTopObs (0 : Fin 2)
        ((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 0 ∧
      xTopObs (1 : Fin 2)
        ((powerCircuit 2).eval
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 1 ∧
      xTopObs (0 : Fin 2)
        (powerFreeStreamSpec (0 : Fin 2) false
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 0 ∧
      xTopObs (1 : Fin 2)
        (powerFreeStreamSpec (0 : Fin 2) false
          (powerRetainedTargetStream (0 : Fin 2)) 4) = 0 :=
  power_scoped_nonvacuous

/-! ## (f) Observer limitation witness: .cst false vs .cst true, both xTopObs 0 -/

example : xDet (((powerCircuit 2).eval
      (powerDataMismatchStream (0 : Fin 2)) 1) 0) = .cst false ∧
    xDet (powerFreeStreamSpec (0 : Fin 2) false
      (powerDataMismatchStream (0 : Fin 2)) 1 0) = .cst true :=
  ⟨power_scoped_observer_value_mismatch.2.1,
    power_scoped_observer_value_mismatch.2.2.1⟩

example : xTopObs (0 : Fin 2)
      ((powerCircuit 2).eval (powerDataMismatchStream (0 : Fin 2)) 1) = 0 ∧
    xTopObs (0 : Fin 2)
      (powerFreeStreamSpec (0 : Fin 2) false
        (powerDataMismatchStream (0 : Fin 2)) 1) = 0 :=
  ⟨power_scoped_observer_value_mismatch.2.2.2.1,
    power_scoped_observer_value_mismatch.2.2.2.2⟩

/-! ## (g) #85 reset-seeded boundary separation at W = 2, j = 0 -/

example : PowerRetainedReadProtocol (0 : Fin 2) (powerActiveKnownStream 2) :=
  (power_scoped_reset_sticky_separation 2 (0 : Fin 2) 0).1

example : (((xResetInitCircuit 2).eval
      (fun _ _ => { inValid := .one, inData := .one, outReady := .one })
      1) (0 : Fin 2)).reg = .x :=
  (power_scoped_reset_sticky_separation 2 (0 : Fin 2) 0).2.1

example : ¬ LatencyRefines (xTopObs (0 : Fin 2)) 0 0
    (xResetInitCircuit 2) (xFreeStreamSpec (0 : Fin 2) false) :=
  (power_scoped_reset_sticky_separation 2 (0 : Fin 2) 0).2.2

example : ¬ LatencyRefines (xTopObs (0 : Fin 2)) 0 3
    (xResetInitCircuit 2) (xFreeStreamSpec (0 : Fin 2) false) :=
  (power_scoped_reset_sticky_separation 2 (0 : Fin 2) 3).2.2

/-! ## Headline instantiation at W = 2, j = 0, l = 0 -/

example :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol (0 : Fin 2))
        (xTopObs (0 : Fin 2)) 0 0 (powerCircuit 2)
        (powerFreeStreamSpec (0 : Fin 2) false) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ PowerScopedLatencyRefines
          (PowerProtocolWithoutKeep (W := 2))
          (xTopObs (0 : Fin 2)) ε 0 (powerCircuit 2)
          (powerFreeStreamSpec (0 : Fin 2) false)) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ PowerScopedLatencyRefines
          (PowerProtocolWithoutKnownDin (0 : Fin 2))
          (xTopObs (0 : Fin 2)) ε 0 (powerCircuit 2)
          (powerFreeStreamSpec (0 : Fin 2) false)) :=
  power_scoped_retained_recovery_and_clause_necessity 2 (0 : Fin 2) 0

end SilicaMine.Spec.ScopedPowerRetained.Vacuity
