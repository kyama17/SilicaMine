/-
MUTANT (must be rejected): protocol monotonicity stated in the reversed
orientation `P ⊆ Q => Scoped P → Scoped Q` instead of the approved
contravariant orientation `Q ⊆ P => Scoped P → Scoped Q / P ⊆ Q =>
Scoped Q → Scoped P`.  The proof cannot apply the hypothesis in the wrong
direction, and the concrete instance `P = ResetSyncCleanProtocol`,
`Q = ResetSyncProtocolWithoutNearEdge` is refuted at `ε = 0 < 1` by the
headline's nearEdge-only sharpness conjunct.
-/
import SilicaMine.Spec.ScopedLatencyRefines

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedLatencyRefines.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant law: reversed protocol monotonicity (pre-erratum #112
orientation). -/
theorem mutant_protocol_monotonicity_reversed
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hPQ : ∀ inp, P inp → Q inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : ScopedLatencyRefines P obs ε l C F) :
    ScopedLatencyRefines Q obs ε l C F := by
  intro inp hQ t
  exact h inp (hPQ inp hQ) t

end SilicaMine.Spec.ScopedLatencyRefines.Mutants
