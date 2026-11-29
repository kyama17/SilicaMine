import SilicaMine.Approx.StochasticDeadline

/-!
Mutant: replace the floor `⌊(D−k)/c⌋` by `⌊(D−k)/c⌋ + 1` and claim the
latency still fits.  This is false: at `k = 0`, `c = 2`, `D = 3` it gives
`T = 2`, so the latency is `4 > 3`.  The proof below cannot close; the mutant
must be rejected by Lean.
-/

set_option autoImplicit false

namespace SilicaMine.Approx

/-- Wrong latency claim with one extra round. -/
theorem mutant_round_up_latency (k c D : ℕ) (hk : k ≤ D) :
    pipelineLatency k c (roundsByDeadline k c D + 1) ≤ D := by
  unfold pipelineLatency roundsByDeadline
  have h' : c * (((D - k) / c) + 1) ≤ D - k := by
    simpa [mul_comm, Nat.mul_add, Nat.mul_one] using Nat.div_mul_le_self (D - k) c
  omega

end SilicaMine.Approx
