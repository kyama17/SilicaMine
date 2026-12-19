/-
MUTANT (must be rejected): `I2cNextActive` swaps the dominant/recessive survival
test (`drives i = true` instead of `drives i = false`), so recessive-high
masters survive while dominant-low masters drop.  The contract's low-wire
dropout witness requires master 0 (always `false`) to survive at cycle 1 on
`i2cFrameDemo`, which is false under the mutant.
Killed by `i2c_arbitration_witness`, `i2c_active_iff_prefix_le`, and
`i2c_wire_eq_prefix_min`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Mutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant next-active: recessive-high survivors, dominant-low masters drop. -/
def I2cNextActiveMut {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  active i ∧ (drives i = true ∨ I2cBusHigh active drives)

/-- Mutant active run using the swapped dominant/recessive test. -/
def I2cActiveRunMut {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i =>
      I2cNextActiveMut (I2cActiveRunMut frame t) (fun j => frame j t) i

/-- The kill: master 0 (always `false`) must survive cycle 1 on
`i2cFrameDemo`, but the mutant lets the recessive-high master 1 survive instead. -/
theorem mutant_next_active_inverts_dominant :
    I2cActiveRunMut i2cFrameDemo 1 (0 : Fin 2) := by
  refine ⟨trivial, Or.inl ?_⟩
  rfl

end SilicaMine.Protocol.I2cArbitration.Mutants
