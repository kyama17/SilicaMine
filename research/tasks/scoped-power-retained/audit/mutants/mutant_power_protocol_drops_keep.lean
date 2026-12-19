/-
MUTANT (must be rejected): `PowerRetainedReadProtocol` omits the keep-on-save
clause (becomes `PowerDinKnown` only), so `powerLostStream j` is admitted.  The
proof attempt asks the contract's rejection of `powerLostStream j` to close
from the mutated protocol and fails.  Killed by `powerLostStream_clauses`,
`powerRetainedReadProtocol_rejects_lost`,
`power_scoped_drops_keep_counterexample` and the headline.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant protocol: keep-on-save clause omitted. -/
def PowerRetainedReadProtocolMut {W : Nat}
    (inp : Nat → PowerInput W) : Prop :=
  PowerDinKnown inp

/-- The kill: the mutated protocol must still reject the loss stream, which is
false. -/
theorem mutant_power_protocol_drops_keep {W : Nat} (j : Fin W) :
    ¬ PowerRetainedReadProtocolMut (powerLostStream j) := by
  intro h
  exact (powerLostStream_clauses j).2.1 h

end SilicaMine.Spec.ScopedPowerRetained.Mutants
