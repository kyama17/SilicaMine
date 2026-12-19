/-
INDEPENDENT MUTANT (Stage 4 reviewer; must be rejected): keep-on-save is
mutated to constrain `keep j` only at cycle 0 instead of at every `save`
cycle.  The contract requires `PowerRetainedReadProtocol j` to reject frozen
#90 `powerLostStream j` because cycle 1 is a `save` with `keep j = false`;
under the mutated clause that later violation is invisible (cycle 0 is a
`run`), so the attempted rejection cannot close.  This is independent of the
implementer mutants, which drop the keep clause entirely: only saves at
nonzero cycles are left unconstrained.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Indep

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant keep clause: only cycle 0 save is checked. -/
def PowerSaveKeepsCycleZeroMut {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  (inp 0).cmd = .save → (inp 0).keep j = true

/-- Mutant retained protocol: known data plus the cycle-0-only keep clause. -/
def PowerRetainedReadProtocolMut {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerDinKnown inp ∧ PowerSaveKeepsCycleZeroMut j inp

/-- The kill: the mutated protocol must still reject `powerLostStream j`, but
its cycle-1 save with `keep j = false` is not constrained and the frozen
rejection lemma needs the full `PowerSaveKeeps j` hypothesis. -/
theorem indep_keep_clause_only_cycle_zero_rejects_lost {W : Nat} (j : Fin W) :
    ¬ PowerRetainedReadProtocolMut j (powerLostStream j) := by
  intro h
  exact (powerLostStream_clauses j).2.1 h.2

end SilicaMine.Spec.ScopedPowerRetained.Indep
