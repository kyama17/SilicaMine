/-
MUTANT (must be rejected): the mutated initial state `hsInitMut` is the bad
acknowledged state `(true, true, true, false)` (`ack = true ∧ rxData ≠ data`),
making that bad state reachable by the empty trace.  This contradicts the
exact reachability characterization (`hs_inv_iff_reachable`) and
`hs_bad_state_unreachable`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant initial state: a bad `ack = true ∧ rxData ≠ data` state. -/
def hsInitMut : HsState :=
  { req := true, ack := true, data := true, rxData := false }

/-- The kill: the contract proves the bad state unreachable from `hsInit`;
from `hsInitMut` it is reachable by `[]`, so the negation is unprovable. -/
theorem mutant_reachability_bad_state_reachable :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInitMut es
        { req := true, ack := true, data := true, rxData := false } := by
  rintro ⟨es, htrace⟩
  cases htrace

end SilicaMine.Protocol.AsyncHandshake.Mutants
