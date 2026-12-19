/-
MUTANT (must be rejected): the sharpness/counterexample assumes `ε < 0`
instead of `ε < 1`, and then attempts to derive the contract's required
`ε = 1 / 2 < 1` refusal.  The weakened hypothesis cannot produce the contract
claim at `ε = 1 / 2`.  Killed by `mem_scoped_blocks_if_admits_collision` /
`mem_scoped_drops_exclusivity_counterexample`.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Weakened sharpness: assumes `ε < 0` rather than `ε < 1`. -/
theorem sharpness_weakened_epsilon
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 0)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memCollisionStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) :=
  mem_scoped_blocks_if_admits_collision D a l (by linarith) P hbad

/-- The kill: the contract demands refusal at `ε = 1 / 2`, but the weakened
hypothesis `1 / 2 < 0` is false and cannot be supplied. -/
theorem mutant_sharpness_weakens_epsilon :
    ¬ SramScopedLatencyRefines
        (SramProtocolWithoutExclusivity (D := 2))
        (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 0 (memCircuit 2)
        (memFreeStreamSpec (0 : Fin 2) false) :=
  sharpness_weakened_epsilon 2 (0 : Fin 2) 0 (ε := 1 / 2)
    (by norm_num) _ (memCollisionStream_clauses (0 : Fin 2)).1

end SilicaMine.Spec.ScopedSramExclusive.Mutants
