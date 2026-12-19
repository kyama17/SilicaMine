/-
MUTANT (must be rejected): `I2cNextActive` drops the `I2cBusHigh` disjunct, so
co-survival on an all-high bus is lost: a recessive-high master only survives
when it drove dominant-low.  The contract's high-wire witness requires both
masters active at cycle 1 after the all-high bit 0 of `i2cFrameHighDemo`,
which is false under the mutant.
Killed by `i2c_wire_high_witness`, `i2c_active_iff_prefix_le`,
`i2c_active_monotone`, and `i2c_nonempty_active`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Mutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant next-active: drops the `I2cBusHigh` co-survival disjunct. -/
def I2cNextActiveMut {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  active i ∧ drives i = false

/-- Mutant active run using the dropped-bus-high step. -/
def I2cActiveRunMut {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i =>
      I2cNextActiveMut (I2cActiveRunMut frame t) (fun j => frame j t) i

/-- The kill: both masters drive high at bit 0, so both must survive to cycle 1
on `i2cFrameHighDemo`; the mutant drops both. -/
theorem mutant_next_active_drops_bus_high_or_active :
    I2cActiveRunMut i2cFrameHighDemo 1 (0 : Fin 2) := by
  refine ⟨trivial, ?_⟩
  rfl

end SilicaMine.Protocol.I2cArbitration.Mutants
