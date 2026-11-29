import SilicaMine.Approx.StochasticDeadline

/-!
# Independent Stage-4 mutant: the deadline index drops the `k` startup cycles

Written by the Stage-4 reviewer from `research/tasks/stochastic-deadline/contract.json`
only (frozen definitions `roundsByDeadline`, `pipelineLatency`), not from the
proof.

**Misreading targeted.** The contract freezes
`T = ⌊(D − k) / c⌋` and `latency = k + c·T`.  A plausible reader treats the
whole deadline as spendable on rounds, i.e. reads the index as `T = D / c`
("all `D` cycles are accumulation rounds") and keeps the affine `k + c·T`
latency.  The `k` startup cycles then get counted twice.

**Refuting numbers** (`k`-stage latency ignored):

- `k = 3`, `c = 2`, `D = 4`: the mutated index gives `T = 4 / 2 = 2`, so the
  latency is `3 + 2·2 = 7 > 4` — overrun by `3 = k` cycles.  The contract's
  index gives `⌊(4−3)/2⌋ = 0`, latency `3 ≤ 4`.
- Smallest instance `k = 1`, `c = 1`, `D = 1`: mutated `T = 1`, latency
  `1 + 1 = 2 > 1`; contract `⌊(1−1)/1⌋ = 0`, latency `1 ≤ 1`.

The checked `example` below records the `7 > 4` instance; the theorem after it
states the false general claim, so `lake env lean` must reject this file.
-/

set_option autoImplicit false

namespace SilicaMine.Approx

/-- Checked refuting instance for the mutant below: `k + c·(D/c) = 7 > 4`. -/
example : ¬ pipelineLatency 3 2 (4 / 2) ≤ 4 := by
  unfold pipelineLatency
  decide

/-- Mutant: the deadline buys `D / c` rounds, ignoring the `k` startup cycles,
while the latency is still `k + c·T`. -/
theorem indep_k_stage_ignored (k c D : ℕ) (hk : k ≤ D) :
    pipelineLatency k c (D / c) ≤ D := by
  unfold pipelineLatency
  omega

end SilicaMine.Approx
