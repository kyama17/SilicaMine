/-
MUTANT (must be rejected): substitute a known-0/1 data-value observer for
frozen `xTopObs` and assert the positive zero-error bound on a clean-release
stream at `W = 2, S = 2, j = 0, l = 0`.  The smooth `.top`-only argument no
longer closes: at cycle 0 the circuit's initial live register is known
`.zero` (value 0) while the ideal spec already maps the cycle-0 input
`din 0 = .one` to known `.one` (value 1), so the value difference is 1 and the
`≤ 0` bound fails.  No data-value observer is claimed.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant observer: known detector verdict mapped to its 0/1 data value. -/
def xValueObs {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  match xDet (s j) with
  | .cst b => if b then (1 : ℝ) else 0
  | _ => 0

/-- Mutant clean-release stream: cycle 0 drives `din 0 = .one`, all other
cycles and lanes are known `.zero`. -/
def mutantCleanStepStream : Nat → ResetSyncInput 2 :=
  fun n =>
    if n = 0 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = (0 : Fin 2) then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-- The kill: under the substituted value observer the clean-release stream is
not zero-error at cycle 0, contradicting the claimed `≤ 0` bound. -/
theorem mutant_observer_data_value_substitution :
    |xValueObs (0 : Fin 2)
        ((resetSyncCircuit 2 2).eval mutantCleanStepStream (0 + 0)) -
      xValueObs (0 : Fin 2)
        (resetSyncFreeStreamSpec (0 : Fin 2) false mutantCleanStepStream 0)| ≤
      (0 : ℝ) := by
  simp [xValueObs, xDet, SeqCircuit.eval, resetSyncCircuit, resetSyncInit,
    resetSyncFreeStreamSpec, xFreeStreamSpec, resetSyncToSkidInput,
    mutantCleanStepStream]

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
