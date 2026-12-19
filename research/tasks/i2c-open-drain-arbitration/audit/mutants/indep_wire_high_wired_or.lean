/-
INDEPENDENT MUTANT (Stage 4 reviewer, must be rejected): `I2cWireHigh` is
mutated from wired-AND ("every active master drives high") to wired-OR
("some active master drives high").  The two agree on all-high and all-low
bits but diverge when a dominant-low master coexists with a recessive-high
master: on `i2cFrameDemo` at cycle 0 master 0 drives low and master 1 drives
high, so the correct wired-AND wire is low, while the mutant asserts high.
This contradicts the contract's cycle-0 low-wire witness.

Written from `contract.json` only.  `lake env lean` must exit non-zero; the
audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.IndepMutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant wire-high predicate: wired-OR over active masters. -/
def I2cWireHighMut {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) : Prop :=
  ∃ i : Fin N, I2cActiveRun frame t i ∧ frame i t = true

/-- The kill: the contract requires cycle-0 wire low on `i2cFrameDemo`, which
is false for the wired-OR mutant because master 1 drives high at bit 0. -/
theorem indep_wire_high_wired_or :
    ¬ I2cWireHighMut i2cFrameDemo 0 := by
  intro h
  simp [I2cWireHighMut, I2cActiveRun, i2cFrameDemo] at h

end SilicaMine.Protocol.I2cArbitration.IndepMutants
