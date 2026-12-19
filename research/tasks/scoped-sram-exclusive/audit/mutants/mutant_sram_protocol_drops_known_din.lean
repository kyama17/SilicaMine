/-
MUTANT (must be rejected): `SramExclusiveKnownProtocol` omits the known-din
clause (becomes `SramExclusive` only), so `memUnknownDinStream` is admitted.
The proof attempt asks the contract's rejection of `memUnknownDinStream` to
close from the mutated protocol and fails.  Killed by
`memUnknownDinStream_clauses`, `mem_scoped_drops_known_din_counterexample`
and the headline.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant protocol: known-din clause omitted. -/
def SramExclusiveKnownProtocolMut {D : Nat}
    (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp

/-- The kill: the mutated protocol must still reject the unknown-din stream,
which is false. -/
theorem mutant_sram_protocol_drops_known_din {D : Nat} (a : Fin D) :
    ¬ SramExclusiveKnownProtocolMut (memUnknownDinStream a) := by
  intro h
  exact (memUnknownDinStream_clauses a).2.1 h

end SilicaMine.Spec.ScopedSramExclusive.Mutants
