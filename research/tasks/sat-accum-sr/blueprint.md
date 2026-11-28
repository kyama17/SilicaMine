# Blueprint: `sat-accum-sr`

## Goal
Prove unbounded-cycle error bounds for a saturating accumulator with `valid/ready` stall control and unbiasedness/variance bounds for stochastic rounding in `SilicaMine/Approx/SaturatingAccum.lean` (+ `rtl/sat_accum.sv`).

## Lemma DAG
- [ ] **L1** `satClamp_bounded`, `satClamp_eq_self`, `satClamp_lipschitz`, `satClamp_overflow_penalty`.
- [ ] **L2** `satAcc_stall_invariance`: stalled cycles leave accumulator unchanged.
- [ ] **L3** `satAcc_no_overflow`: when `activeFires * (B + ε_r) ≤ M`, saturation never triggers.
- [ ] **T1** `satAcc_error_bound`: `∀ t`, error bounded by rounding term + overflow penalty.
- [ ] **T2** `satAcc_error_tight`: constructive witness achieving equality.
- [ ] **T3** `stochastic_round_unbiased`, `stochastic_round_variance_bound`, `stochastic_round_sum_unbiased`.
