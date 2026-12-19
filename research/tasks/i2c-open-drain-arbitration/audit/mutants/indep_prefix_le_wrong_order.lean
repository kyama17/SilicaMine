/-
INDEPENDENT MUTANT (Stage 4 reviewer, must be rejected): the lexicographic
prefix order uses the wrong Boolean order `true < false` instead of the
contract's `false < true`.  Under the wrong order, on `i2cFrameDemo` at cycle
1 master 0 (always dominant-low) is active and must be prefix-minimal, but
master 1's bit-0 `true` now has the smaller code.

Written from `contract.json` only.  `lake env lean` must exit non-zero; the
audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.IndepMutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant length-t prefix code with the wrong order `true = 0 < false = 1`. -/
def prefixCodeWrongOrder {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) : Nat → Nat
  | 0 => 0
  | t + 1 => 2 * prefixCodeWrongOrder frame i t + (if frame i t then 0 else 1)

/-- Mutant prefix order induced by `prefixCodeWrongOrder`. -/
def PrefixLeWrongOrder {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N) (t : Nat) : Prop :=
  prefixCodeWrongOrder frame i t ≤ prefixCodeWrongOrder frame j t

/-- The kill: the contract's prefix characterization says an active master is
prefix-minimal; master 0 is active on `i2cFrameDemo` at cycle 1, but under the
wrong order master 1 has the strictly smaller length-1 code. -/
theorem indep_prefix_le_wrong_order :
    I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) →
      PrefixLeWrongOrder i2cFrameDemo (0 : Fin 2) (1 : Fin 2) 1 := by
  intro _
  simp [PrefixLeWrongOrder, prefixCodeWrongOrder, i2cFrameDemo]

end SilicaMine.Protocol.I2cArbitration.IndepMutants
