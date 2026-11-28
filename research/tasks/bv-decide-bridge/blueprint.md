# Blueprint: `bv-decide-bridge`

## Goal
Demonstrate and benchmark the hybrid Lean 4 verification pattern (`bv_decide` on fixed-width leaves vs `∀ W` structural induction) in `SilicaMine/Spec/BVDecideBridge.lean` and `scripts/benchmark_scaling.py`.

## Lemma DAG
- [ ] **L1** Fixed-width `BitVec` adder equivalence (`W = 4, 8, 16`) via `bv_decide` (or `Std.Tactic.BVDecide`).
- [ ] **L2** Fixed-width `prefixAdder` vs `rca` equivalence (`W = 4, 8`) via `bv_decide` / `simp` + `bv_decide`.
- [ ] **L3** Fixed-width `approxMul` truncation property (`W = 4, 8`, `K = 1, 2`) verified at bit-level.
- [ ] **B1** `scripts/benchmark_scaling.py`: measures compile time of `bv_decide` across increasing widths (`W = 4, 8, 16, 32`) vs our arbitrary-width inductive `rca_eq_add` / `prefixAdder_eq_rca`, outputting JSON + Markdown table to `docs/benchmark_scaling.md`.
