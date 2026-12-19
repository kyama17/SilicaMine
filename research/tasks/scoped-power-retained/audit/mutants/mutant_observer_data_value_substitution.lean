/-
MUTANT (must be rejected): substitute a known-0/1 data-value observer for
frozen `xTopObs` and assert the positive zero-error bound at the concrete
data-mismatch stream `W = 2, j = 0`.  The smooth `.top`-only argument no longer
closes: on `powerDataMismatchStream 0` the circuit detector is `.cst false`
(value 0) while the ideal is `.cst true` (value 1), so the value difference is
1, contradicting `power_scoped_observer_value_mismatch`.  No data-value
observer is claimed.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant observer: known detector verdict mapped to its 0/1 data value. -/
def xValueObs {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  match xDet (s j) with
  | .cst b => if b then (1 : ℝ) else 0
  | _ => 0

/-- The kill: the substituted value observer would need both observations at
the data-mismatch stream to be within 0, but they are 0 and 1. -/
theorem mutant_observer_data_value_substitution :
    |xValueObs (0 : Fin 2)
        ((powerCircuit 2).eval
          (powerDataMismatchStream (0 : Fin 2)) 1) -
      xValueObs (0 : Fin 2)
        (powerFreeStreamSpec (0 : Fin 2) false
          (powerDataMismatchStream (0 : Fin 2)) 1)| ≤ (0 : ℝ) := by
  simp [xValueObs, xDet, SeqCircuit.eval, SeqCircuit.run, powerCircuit,
    powerStep, powerDataMismatchStream, powerInit, xStepW, xStep,
    powerFreeStreamSpec, xFreeStreamSpec, powerToSkidInput]

end SilicaMine.Spec.ScopedPowerRetained.Mutants
