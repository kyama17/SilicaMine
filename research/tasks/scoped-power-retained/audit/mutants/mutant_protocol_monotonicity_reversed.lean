/-
MUTANT (must be rejected): protocol monotonicity stated in #112's reversed
orientation `P ⊆ Q => Scoped P → Scoped Q` instead of the frozen contravariant
orientation `Q ⊆ P => Scoped P → Scoped Q`.  The proof cannot even apply the
hypothesis in the wrong direction, and the `P = PowerRetainedReadProtocol j`,
`Q = PowerKnownDinOnlyProtocol j` instance is refuted at `ε = 0 < 1` by
`power_scoped_reversed_protocol_orientation_counterexample`.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant law: reversed protocol monotonicity (#112 orientation). -/
theorem mutant_protocol_monotonicity_reversed
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hPQ : ∀ inp, P inp → Q inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : PowerScopedLatencyRefines P obs ε l C F) :
    PowerScopedLatencyRefines Q obs ε l C F := by
  intro inp hQ t
  exact h inp (hPQ inp hQ) t

end SilicaMine.Spec.ScopedPowerRetained.Mutants
