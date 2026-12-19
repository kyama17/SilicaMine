/-
MUTANT (must be rejected): `I2cActiveRun` starts with an empty active set
(`fun _ => False` at `t = 0`) instead of all masters active from bit 0.  The
contract's nonempty-survivor theorem for `0 < N` fails already at `t = 0`:
no master is active on `i2cFrameDemo`.
Killed by `i2c_nonempty_active`, `i2c_active_iff_prefix_le` at `t = 0`, and
`i2c_arbitration_witness`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Mutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant active run: empty initial active set at bit 0. -/
def I2cActiveRunMut {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => False
  | t + 1 => fun i =>
      I2cNextActive (I2cActiveRunMut frame t) (fun j => frame j t) i

/-- The kill: for `0 < 2` there must be an active master at cycle 0. -/
theorem mutant_active_run_init_false :
    ∃ i : Fin 2, I2cActiveRunMut i2cFrameDemo 0 i := by
  refine ⟨0, ?_⟩
  trivial

end SilicaMine.Protocol.I2cArbitration.Mutants
