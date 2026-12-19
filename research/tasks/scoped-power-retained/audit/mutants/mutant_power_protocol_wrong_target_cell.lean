/-
MUTANT (must be rejected): the positive theorem tracks the wrong target cell
(neighbor cell 1 instead of retained cell 0 at W = 2).  The one-step/run
invariant `PowerTargetInv 0` only states knownness at cell 0, so the attempted
claim that cell 1's live register is known at cycle `t` cannot be derived.
Killed by `powerScoped_retained_run_invariant`,
`power_scoped_retained_latencyRefines`, `power_scoped_nonvacuous` and
`power_scoped_blocks_if_admits_lost`.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant positive recovery claim for the non-retained neighbor cell 1 under
the protocol retaining only cell 0. -/
theorem mutant_power_protocol_wrong_target_cell :
    PowerScopedLatencyRefines (PowerRetainedReadProtocol (0 : Fin 2))
      (xTopObs (1 : Fin 2)) 0 0 (powerCircuit 2)
      (powerFreeStreamSpec (1 : Fin 2) false) := by
  intro inp hP t
  have hinv := powerScoped_retained_run_invariant 2 (0 : Fin 2) inp hP (t + 0)
  have hknown : (((powerCircuit 2).run inp (t + 0)).live 1).reg = .zero ∨
      (((powerCircuit 2).run inp (t + 0)).live 1).reg = .one := hinv.1
  have hcirc : xTopObs (1 : Fin 2) ((powerCircuit 2).eval inp (t + 0)) = 0 := by
    simpa [SeqCircuit.eval, powerCircuit] using
      powerScoped_obs_zero_of_known (1 : Fin 2)
        (((powerCircuit 2).run inp (t + 0)).live) hknown
        ⟨hinv.2.1, hinv.2.2.1⟩
  rw [hcirc]
  norm_num

end SilicaMine.Spec.ScopedPowerRetained.Mutants
