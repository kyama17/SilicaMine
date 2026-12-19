/-
MUTANT (must be rejected): the sharpness/counterexample assumes `ε < 0`
instead of `ε < 1`, and then attempts to derive the contract's required
`ε = 1 / 2 < 1` refusal.  The weakened hypothesis cannot produce the contract
claim at `ε = 1 / 2`.  Killed by `power_scoped_blocks_if_admits_lost`,
`power_scoped_blocks_if_admits_unknown_din`,
`power_scoped_drops_keep_counterexample`,
`power_scoped_drops_known_din_counterexample` and the headline.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Weakened sharpness: assumes `ε < 0` rather than `ε < 1`. -/
theorem sharpness_weakened_epsilon
    (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 0)
    (P : (Nat → PowerInput W) → Prop) (hbad : P (powerLostStream j)) :
    ¬ PowerScopedLatencyRefines P (xTopObs j) ε l
        (powerCircuit W) (powerFreeStreamSpec j false) :=
  power_scoped_blocks_if_admits_lost W j l (by linarith) P hbad

/-- The kill: the contract demands refusal at `ε = 1 / 2`, but the weakened
hypothesis `1 / 2 < 0` is false and cannot be supplied. -/
theorem mutant_sharpness_weakens_epsilon :
    ¬ PowerScopedLatencyRefines
        (PowerProtocolWithoutKeep (W := 2))
        (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (powerCircuit 2)
        (powerFreeStreamSpec (0 : Fin 2) false) :=
  sharpness_weakened_epsilon 2 (0 : Fin 2) 0 (ε := 1 / 2)
    (by norm_num) _ (powerLostStream_clauses (0 : Fin 2)).1

end SilicaMine.Spec.ScopedPowerRetained.Mutants
