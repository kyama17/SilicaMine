# Blueprint: `mxfp8-systolic-e2e`

## Goal
Unify `MXFP8.lean`, `SystolicArray.lean`, and `ApproxRefinement.lean` into a single compositional end-to-end theorem in `SilicaMine/Approx/MXFP8Systolic.lean`.

## Lemma DAG (Leaf-First)
- [ ] **L1** `mxfp8_beat_dot_error`: single-PE MXFP8 block dot product error bound reusing `mxBlockDot_eq_factored` and `mx_block_dot_error_bound`.
- [ ] **L2** `mxfp8_systolic_stall_invariance`: `valid/ready` stall cycles preserve accumulated state exactly (`!fire` → unchanged).
- [ ] **L3** `mxfp8_systolic_step_error`: single active beat error bound combining MXFP8 block-scale quantization error + PE arithmetic error `ε_pe`.
- [ ] **T1** `mxfp8_systolic_accum_error`: arbitrary-cycle `t` accumulated error bound for `N`-PE MXFP8 systolic chain (`activeCount * stepErr`).
- [ ] **T2** `mxfp8_systolic_leaky_approxRefines`: compositional `ApproxRefines` instance for contractive leaky MXFP8 systolic accumulator (`0 ≤ α < 1`), yielding uniform unbounded-cycle (`∀ t`) error bound `stepErr / (1 - α)` via `approxRefines_feedback_contraction` / `approxRefines_trans`.
- [ ] **T3** `mxfp8_systolic_outlier_impact`: end-to-end impact of an outlier forcing shared E8M0 scale `s_before → s_after` on the accumulated systolic error bound (reusing `mx_outlier_scale_coupling`).
