# SilicaMine Roadmap

## Completed Milestones
- **Phase 0**: Toolchain pinning (`lean-toolchain`), Lake configuration (`lakefile.toml`), CI & purity gate (`scripts/verify.sh`).
- **Phase 1**: Core `BitVec (W + 1)` LSB decomposition (`BitVecExt.lean`) and arbitrary-width Ripple-Carry Adder (`RippleCarryAdder.lean`).
- **Phase 2**: Generic synchronous sequential circuit abstraction (`Circuit.lean`), `valid/ready` protocol specification (`ValidReady.lean`), and 2-entry Skid Buffer (`SkidBuffer.lean`) with end-to-end FIFO trace integrity.

## Planned Verification Veins (鉱脈)

### 1. Parameterized Arithmetic & Datapath IPs
- **Parallel-Prefix Adders** (Kogge-Stone / Brent-Kung): prove functional equivalence against `rca` for `W = 2^k` and arbitrary `W`.
- **Parameterized Multipliers**: array / Booth / Wallace-tree multipliers over arbitrary `W`.
- **Arbitrary-Depth `N` Synchronous FIFO**: generalized ring-buffer pointer arithmetic and wrap-around safety (`∀ N > 0`).
- **Round-Robin Arbiter**: mutual exclusion (`onehot0`) and starvation-freedom / bounded fairness across `N` requesters.

### 2. RTL Auto-Formalization & Protocol Verification
- Systematic correspondence checks between SystemVerilog RTL (`rtl/`) and Lean 4 `SeqCircuit` models.
- **AXI4-Lite / TileLink-UL** channel composition, deadlock-freedom, and ID-ordering properties.

### 3. Approximate & Quantized Arithmetic for AI Accelerators
- Add `Mathlib` + `aesop` when starting real-valued error bound proofs.
- **INT4 / INT8 / FP8 Quantization & Approximate Multipliers**: connect bit-level `BitVec` models to `ℝ` and prove worst-case error `|approx(x, y) - exact(x, y)| ≤ ε`.
