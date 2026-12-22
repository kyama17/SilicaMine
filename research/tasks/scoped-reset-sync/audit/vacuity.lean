import SilicaMine.Spec.ScopedLatencyRefines

/-!
# Vacuity witnesses for `scoped-reset-sync` (issue #112)

Concrete `W = 2`, `S = 2`, `j = 0` instantiations of the additive
protocol-scoped latency-refinement interface and the clause-wise necessity
witnesses:

* (a) `resetSyncCleanStream` satisfies `ResetSyncCleanProtocol`; the positive
  scoped recovery theorem instantiates at `l = 0` and cycle 5 with both
  `xTopObs` evaluations 0 and `|0 - 0| ≤ 0`;
* (b) frozen `resetSyncWindowStream` violates `ResetSyncCleanProtocol` at
  cycle 2 (`nearEdge = true`);
* (c) `resetSyncNearEdgeOnlyStream 0` satisfies `ResetSyncArstClean` and
  `ResetSyncDinKnown`, violates `ResetSyncNearEdgeClean` at cycle 1, is
  admitted by `ResetSyncProtocolWithoutNearEdge`, and at `ε = 1 / 2` yields
  failure of the scoped claim;
* (d) `resetSyncArstOnlyStream 0` satisfies `ResetSyncNearEdgeClean` and
  `ResetSyncDinKnown`, violates `ResetSyncArstClean` at cycle 0
  (`arstN = .x`), is admitted by `ResetSyncProtocolWithoutArst`, and at
  `ε = 1 / 2` yields failure;
* (e) `resetSyncDinOnlyStream 0` satisfies `ResetSyncArstClean` and
  `ResetSyncNearEdgeClean`, violates `ResetSyncDinKnown` at cycle `S + 1 = 3`
  (`din 0 = .x`), is admitted by `ResetSyncProtocolWithoutDin`, and at
  `ε = 1 / 2` yields failure;
* (f) all interface laws instantiate concretely (conservativity against frozen
  `LatencyRefines`, implication, contravariant protocol monotonicity and error
  monotonicity) and the headline conjoins positive recovery with nearEdge-only
  sharpness.

All hypotheses are satisfiable and concrete; this file contains
instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Vacuity

open SilicaMine.Core
open SilicaMine.Spec

/-! ## (a) Clean protocol witness and positive recovery at W = 2, S = 2 -/

example : ResetSyncCleanProtocol (W := 2) (resetSyncCleanStream (W := 2)) :=
  resetSyncCleanProtocol_witness 2

example : ScopedLatencyRefines (ResetSyncCleanProtocol (W := 2))
    (xTopObs (0 : Fin 2)) 0 0 (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false) :=
  resetSync_scoped_clean_release_latencyRefines 2 2 (0 : Fin 2) 0

example : |xTopObs (0 : Fin 2)
      ((resetSyncCircuit 2 2).eval (resetSyncCleanStream (W := 2)) (5 + 0)) -
    xTopObs (0 : Fin 2)
      (resetSyncFreeStreamSpec (0 : Fin 2) false
        (resetSyncCleanStream (W := 2)) 5)| ≤ (0 : ℝ) :=
  resetSync_scoped_clean_release_latencyRefines 2 2 (0 : Fin 2) 0
    (resetSyncCleanStream (W := 2)) (resetSyncCleanProtocol_witness 2) 5

example : xTopObs (0 : Fin 2)
      ((resetSyncCircuit 2 2).eval (resetSyncCleanStream (W := 2)) 5) = 0 ∧
    xTopObs (0 : Fin 2)
      (resetSyncFreeStreamSpec (0 : Fin 2) false
        (resetSyncCleanStream (W := 2)) 5) = 0 :=
  ⟨resetSync_scoped_nonvacuous.2.1, resetSync_scoped_nonvacuous.2.2.1⟩

/-! ## (b) Frozen window stream rejects the clean protocol at cycle 2 -/

example : ¬ ResetSyncCleanProtocol (W := 2)
    (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) :=
  resetSyncCleanProtocol_rejects_window 2 (0 : Fin 2)

example : (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2) 2).nearEdge = true := by
  simp [resetSyncWindowStream]

/-! ## (c) NearEdge-only clause witness -/

example : ResetSyncArstClean
      (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) ∧
    ResetSyncDinKnown
      (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) := by
  have h := resetSyncNearEdgeOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact ⟨h.1, h.2.1⟩

example : ¬ ResetSyncNearEdgeClean
    (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) :=
  (resetSyncNearEdgeOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)).2.2.1

example : (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2) 1).nearEdge = true :=
  (resetSyncNearEdgeOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)).2.2.2

example : ResetSyncProtocolWithoutNearEdge (W := 2)
    (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) := by
  have h := resetSyncNearEdgeOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact ⟨h.1, h.2.1⟩

example : ¬ ScopedLatencyRefines
    (ResetSyncProtocolWithoutNearEdge (W := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false) := by
  have h := resetSyncNearEdgeOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact resetSync_scoped_blocks_if_admits_nearEdge_only 2 2 (0 : Fin 2) 0
    (ε := (1 / 2 : ℝ)) (by norm_num)
    (ResetSyncProtocolWithoutNearEdge (W := 2)) ⟨h.1, h.2.1⟩

/-! ## (d) arstN-only clause witness -/

example : ResetSyncNearEdgeClean
      (resetSyncArstOnlyStream (W := 2) (0 : Fin 2)) ∧
    ResetSyncDinKnown
      (resetSyncArstOnlyStream (W := 2) (0 : Fin 2)) := by
  have h := resetSyncArstOnlyStream_clauses (W := 2) (0 : Fin 2)
  exact ⟨h.1, h.2.1⟩

example : ¬ ResetSyncArstClean
    (resetSyncArstOnlyStream (W := 2) (0 : Fin 2)) :=
  (resetSyncArstOnlyStream_clauses (W := 2) (0 : Fin 2)).2.2.1

example : (resetSyncArstOnlyStream (W := 2) (0 : Fin 2) 0).arstN = .x :=
  (resetSyncArstOnlyStream_clauses (W := 2) (0 : Fin 2)).2.2.2

example : ResetSyncProtocolWithoutArst (W := 2)
    (resetSyncArstOnlyStream (W := 2) (0 : Fin 2)) := by
  have h := resetSyncArstOnlyStream_clauses (W := 2) (0 : Fin 2)
  exact ⟨h.1, h.2.1⟩

example : ¬ ScopedLatencyRefines
    (ResetSyncProtocolWithoutArst (W := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false) := by
  have h := resetSyncArstOnlyStream_clauses (W := 2) (0 : Fin 2)
  exact resetSync_scoped_blocks_if_admits_arst_only 2 2 (0 : Fin 2) 0
    (ε := (1 / 2 : ℝ)) (by norm_num)
    (ResetSyncProtocolWithoutArst (W := 2)) ⟨h.1, h.2.1⟩

/-! ## (e) Known-din-only clause witness -/

example : ResetSyncArstClean
      (resetSyncDinOnlyStream (W := 2) (S := 2) (0 : Fin 2)) ∧
    ResetSyncNearEdgeClean
      (resetSyncDinOnlyStream (W := 2) (S := 2) (0 : Fin 2)) := by
  have h := resetSyncDinOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact ⟨h.1, h.2.1⟩

example : ¬ ResetSyncDinKnown
    (resetSyncDinOnlyStream (W := 2) (S := 2) (0 : Fin 2)) :=
  (resetSyncDinOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)).2.2.1

example : (resetSyncDinOnlyStream (W := 2) (S := 2) (0 : Fin 2) (2 + 1)).din 0 = .x :=
  (resetSyncDinOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)).2.2.2

example : ResetSyncProtocolWithoutDin (W := 2)
    (resetSyncDinOnlyStream (W := 2) (S := 2) (0 : Fin 2)) := by
  have h := resetSyncDinOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact ⟨h.1, h.2.1⟩

example : ¬ ScopedLatencyRefines
    (ResetSyncProtocolWithoutDin (W := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false) := by
  have h := resetSyncDinOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact resetSync_scoped_blocks_if_admits_din_only 2 2 (0 : Fin 2) 0
    (ε := (1 / 2 : ℝ)) (by norm_num)
    (ResetSyncProtocolWithoutDin (W := 2)) ⟨h.1, h.2.1⟩

/-! ## (f) Interface laws and headline instantiation -/

example :
    ScopedLatencyRefines (@UnrestrictedProtocol (ResetSyncInput 2))
      (xTopObs (0 : Fin 2)) 0 0 (resetSyncCircuit 2 2)
      (resetSyncFreeStreamSpec (0 : Fin 2) false) ↔
    LatencyRefines (xTopObs (0 : Fin 2)) 0 0 (resetSyncCircuit 2 2)
      (resetSyncFreeStreamSpec (0 : Fin 2) false) :=
  scopedLatencyRefines_unrestricted_iff (xTopObs (0 : Fin 2))
    (ε := (0 : ℝ)) (l := 0) (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false)

example : ScopedLatencyRefines (@UnrestrictedProtocol ℝ) id 0 1
    (mapApprox id 0 0) (fun inp t => id (inp t)) :=
  latencyRefines_to_scopedLatencyRefines (P := @UnrestrictedProtocol ℝ) id
    (mapApprox_latency id 0 0 (by norm_num))

example : ScopedLatencyRefines
    (fun inp : Nat → ResetSyncInput 2 =>
      ResetSyncCleanProtocol (W := 2) inp ∧ (0 : Nat) = 0)
    (xTopObs (0 : Fin 2)) 0 0 (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false) :=
  scopedLatencyRefines_mono_protocol
    (P := fun inp : Nat → ResetSyncInput 2 =>
      ResetSyncCleanProtocol (W := 2) inp ∧ (0 : Nat) = 0)
    (Q := ResetSyncCleanProtocol (W := 2))
    (fun _ h => h.1) (xTopObs (0 : Fin 2))
    (resetSync_scoped_clean_release_latencyRefines 2 2 (0 : Fin 2) 0)

example : ScopedLatencyRefines (ResetSyncCleanProtocol (W := 2))
    (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3 (resetSyncCircuit 2 2)
    (resetSyncFreeStreamSpec (0 : Fin 2) false) :=
  scopedLatencyRefines_mono_error (xTopObs (0 : Fin 2))
    (ε := (0 : ℝ)) (ε' := (1 / 2 : ℝ)) (l := 3)
    (resetSync_scoped_clean_release_latencyRefines 2 2 (0 : Fin 2) 3)
    (by norm_num)

example :
    ScopedLatencyRefines (ResetSyncCleanProtocol (W := 2))
        (xTopObs (0 : Fin 2)) 0 0 (resetSyncCircuit 2 2)
        (resetSyncFreeStreamSpec (0 : Fin 2) false) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ ScopedLatencyRefines
            (ResetSyncProtocolWithoutNearEdge (W := 2))
            (xTopObs (0 : Fin 2)) ε 0 (resetSyncCircuit 2 2)
            (resetSyncFreeStreamSpec (0 : Fin 2) false)) :=
  resetSync_scoped_clean_release_and_nearEdge_sharpness 2 2 (0 : Fin 2) 0

end SilicaMine.Spec.ScopedLatencyRefines.Vacuity
