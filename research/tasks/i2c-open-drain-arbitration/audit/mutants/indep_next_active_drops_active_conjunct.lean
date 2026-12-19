/-
INDEPENDENT MUTANT (Stage 4 reviewer, must be rejected): `I2cNextActive`
drops the `active i` conjunct, allowing a previously dropped master to
resurrect whenever it drives dominant-low (or the mutilated bus step fires).
On `i2cFrameDemo` (master 0 always low; master 1 high at bit 0 then low),
master 1 drops at cycle 1 and is inactive, but at bit 1 it drives low again
and the mutant resurrects it at cycle 2, violating the contract's active
monotonicity.

Written from `contract.json` only.  `lake env lean` must exit non-zero; the
audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.IndepMutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant next-active relation that drops the `active i` conjunct. -/
def I2cNextActiveMut {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  drives i = false ∨ I2cBusHigh active drives

/-- Mutant active run using the dropped-active-conjunct step. -/
def I2cActiveRunMut {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i =>
      I2cNextActiveMut (I2cActiveRunMut frame t) (fun j => frame j t) i

/-- The kill: monotonicity of active membership must forbid resurrection;
under the mutant master 1 is active at cycle 2 but inactive at cycle 1. -/
theorem indep_next_active_drops_active_conjunct :
    I2cActiveRunMut i2cFrameDemo 2 (1 : Fin 2) →
      I2cActiveRunMut i2cFrameDemo 1 (1 : Fin 2) := by
  intro h
  simp [I2cActiveRunMut, I2cNextActiveMut, I2cBusHigh, i2cFrameDemo] at h ⊢

end SilicaMine.Protocol.I2cArbitration.IndepMutants
