/-
MUTANT (must be rejected): the concrete witness frame `i2cFrameDemo` flips
master 1's bit 0 from `true` to `false` (making master 1 dominant-low at bit
0), so master 1 no longer drops out at cycle 1.  The contract's low-wire
dropout witness requires `¬ I2cActiveRun i2cFrameDemo 1 1`, which is false
under the mutated frame.
Killed by `i2c_arbitration_witness` and `i2c_wire_eq_prefix_min` on
`i2cFrameDemo`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Mutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant witness frame: master 1 drives `false` at bit 0, destroying the
dropout/wire-low witness. -/
def i2cFrameDemoMut (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 1 then (if t = 0 then false else false) else false

/-- The kill: the contract requires master 1 to drop out at cycle 1; with the
mutated bit-0 value it survives alongside master 0. -/
theorem mutant_frame_demo_wrong_bit :
    ¬ I2cActiveRun i2cFrameDemoMut 1 (1 : Fin 2) := by
  intro h
  have hle :=
    ((i2c_active_iff_prefix_le i2cFrameDemoMut 1 (1 : Fin 2)).mp h) (0 : Fin 2)
  simp [PrefixLe, prefixCode, i2cFrameDemoMut] at hle

end SilicaMine.Protocol.I2cArbitration.Mutants
