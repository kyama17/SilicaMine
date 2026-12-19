/-
MUTANT (must be rejected): `I2cBusHigh` inverts the wired-AND drive check,
requiring every active master to drive `false` instead of `true`.  The
contract's high-wire witness requires cycle-0 wire high on `i2cFrameHighDemo`
(both masters drive `true` at bit 0), which is false under the mutant.
Killed by `i2c_wire_high_witness`, `i2c_kept_matches_wire` /
`i2c_wire_eq_survivor`, and the headline wire clause.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Mutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant wired-AND bus: requires every active master to drive `false`. -/
def I2cBusHighMut {N : Nat} (active : I2cActive N) (drives : Fin N → Bool) : Prop :=
  ∀ i, active i → drives i = false

/-- Mutant wire-high predicate using the inverted bus-high test. -/
def I2cWireHighMut {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) : Prop :=
  I2cBusHighMut (I2cActiveRun frame t) (fun i => frame i t)

/-- The kill: the contract's high-wire witness requires cycle-0 wire high on
`i2cFrameHighDemo`, where both masters drive `true` at bit 0. -/
theorem mutant_bus_high_inverts_drive_check :
    I2cWireHighMut i2cFrameHighDemo 0 := by
  intro i hi
  rfl

end SilicaMine.Protocol.I2cArbitration.Mutants
