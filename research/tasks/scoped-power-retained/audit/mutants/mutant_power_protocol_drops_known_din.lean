/-
MUTANT (must be rejected): `PowerRetainedReadProtocol` omits the known-din
clause (becomes `PowerSaveKeeps` only), so `powerUnknownDinStream` is admitted.
The proof attempt asks the contract's rejection of `powerUnknownDinStream` to
close from the mutated protocol and fails.  Killed by
`powerUnknownDinStream_clauses`, `powerRetainedReadProtocol_rejects_unknown_din`,
`power_scoped_drops_known_din_counterexample` and the headline.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant protocol: known-din clause omitted. -/
def PowerRetainedReadProtocolMut {W : Nat} (j : Fin W)
    (inp : Nat → PowerInput W) : Prop :=
  PowerSaveKeeps j inp

/-- The kill: the mutated protocol must still reject the unknown-din stream,
which is false. -/
theorem mutant_power_protocol_drops_known_din {W : Nat} (j : Fin W) :
    ¬ PowerRetainedReadProtocolMut j (powerUnknownDinStream j) := by
  intro h
  exact (powerUnknownDinStream_clauses j).2.1 h

end SilicaMine.Spec.ScopedPowerRetained.Mutants
