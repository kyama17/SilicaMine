/-
MUTANT (must be rejected): `SramExclusiveKnownProtocol` omits the exclusivity
clause (becomes `SramDinKnown` only), so `memCollisionStream` is admitted.
The proof attempt asks the contract's rejection of `memCollisionStream` to
close from the mutated protocol and fails.  Killed by
`memCollisionStream_clauses`, `mem_scoped_drops_exclusivity_counterexample`
and the headline.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant protocol: exclusivity clause omitted. -/
def SramExclusiveKnownProtocolMut {D : Nat}
    (inp : Nat → SRAMInput D) : Prop :=
  SramDinKnown inp

/-- The kill: the mutated protocol must still reject the collision stream,
which is false. -/
theorem mutant_sram_protocol_drops_exclusivity {D : Nat} (a : Fin D) :
    ¬ SramExclusiveKnownProtocolMut (memCollisionStream a) := by
  intro h
  exact (memCollisionStream_clauses a).2.1 h

end SilicaMine.Spec.ScopedSramExclusive.Mutants
