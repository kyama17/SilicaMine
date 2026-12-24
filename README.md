# SilicaMine (真理鉱山)

**Width-Independent & Unbounded-Cycle Formal Hardware Verification in Lean 4**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25613983.svg)](https://doi.org/10.5281/zenodo.25613983)

**alphaXiv preprints:** [From Verilog to Protocols](https://www.alphaxiv.org/abs/2612.machine-checked-rtl-cycle-costs) (RTL links, Paper 7 `rtl-link`) · [Four-State RTL Scoped Refinement and X-Optimism](https://www.alphaxiv.org/abs/2612.four-state-rtl-scoped-refinement-x-optimism) (four-state/X semantics, Paper 8 `xfree-semantics`) · [Lean Hardware Verification Adversarial Audit](https://www.alphaxiv.org/abs/2612.lean-hardware-verification-adversarial-audit) (methodology and audit, Paper 4 `agent-audit`) · [Four-State Uncertainty at Silicon Boundaries](https://www.alphaxiv.org/abs/2612.four-state-silicon-latency-refinement) (boundary X blind spots, Paper 9 `silicon-boundary-x`).

SilicaMine is an open formal hardware verification framework built on **Lean 4**. Instead of checking fixed bit-widths or bounded cycle depths via SAT/SMT model checking, SilicaMine proves **universally quantified correctness theorems** (`∀ W : Nat`, `∀ t : Nat`, `∀ α : Type`) using structural and temporal induction—eliminating state-space explosion by construction.

## Architecture

- **Verification Engine (`SilicaMine/`)**: Strictly type-checked Lean 4 definitions and machine-checked proofs with zero `sorry`, zero `admit`, and zero custom axioms.
- **Reference RTL (`rtl/`)**: Parameterized SystemVerilog RTL corresponding to the verified Lean 4 hardware models.
- **Purity Gate (`scripts/verify.sh`)**: Automated CI/local verification script enforcing `lake build`, `sorry`/`admit` absence, and `#print axioms` audit.

## Proven Targets

### 1. Arbitrary-Width Ripple-Carry Adder (`∀ W : Nat`)
- Lean model & proofs: [RippleCarryAdder.lean](SilicaMine/Arithmetic/RippleCarryAdder.lean), [FullAdder.lean](SilicaMine/Arithmetic/FullAdder.lean), [BitVecExt.lean](SilicaMine/Core/BitVecExt.lean)
- Reference RTL: [rca.sv](rtl/rca.sv)

| Theorem | Statement (Informal) |
| --- | --- |
| `rca_toNat` | `(rca W a b cin).1.toNat + cout.toNat * 2^W = a.toNat + b.toNat + cin.toNat` for all `W` |
| `rca_eq_add` | `(rca W a b cin).1 = a + b + BitVec.ofNat W cin.toNat` for all `W` |
| `rca_cout_iff` | Carry-out is `true` iff `2^W ≤ a.toNat + b.toNat + cin.toNat` |
| `rca_comm` | `rca W a b cin = rca W b a cin` for all `W` |
| `fullAdder_eq_fromHA` | Structural equivalence between direct full adder and two-half-adder composition |

### 2. Registered `valid/ready` Skid Buffer (`∀ t : Nat, ∀ α : Type`)
- Lean model & proofs: [SkidBuffer.lean](SilicaMine/Protocol/SkidBuffer.lean), [ValidReady.lean](SilicaMine/Protocol/ValidReady.lean), [Circuit.lean](SilicaMine/Core/Circuit.lean)
- Reference RTL: [skid_buffer.sv](rtl/skid_buffer.sv)

| Theorem | Statement (Informal) |
| --- | --- |
| `skid_inv_holds` | Structural invariant (`skid.isSome → main.isSome`) holds at every cycle `t` |
| `skid_reset_safe` | At cycle `0`, `outValid = false` and `inReady = true` |
| `skid_output_stable` | `StableUnderBackpressure`: when `outValid && !outReady`, `outValid` and `outData` remain unchanged |
| `skid_data_integrity` | `emittedTrace inp t ++ state.queue = acceptedTrace inp t` (zero loss, zero duplication, exact FIFO order) |
| `skid_bounded_occupancy` | Buffered beat count never exceeds `2` |
| `skid_zero_bubble_streaming` | If downstream is always ready, upstream never sees backpressure (`inReady = true`) |

### 3. Datapath IPs (`∀ W`, `∀ N`)
- [Multiplier.lean](SilicaMine/Arithmetic/Multiplier.lean): width-generic shift-add exact multiplier `mul : BitVec W → BitVec W → BitVec (2*W)` (`mul_toNat`, `mul_eq_mul`, `mul_comm`, `mul_zero`, `mul_one`) · RTL: [multiplier.sv](rtl/multiplier.sv)
- [PrefixAdder.lean](SilicaMine/Arithmetic/PrefixAdder.lean) (`prefixOp_assoc`, `prefixAdder_eq_rca`, `prefixAdder_eq_add`, `prefixAdder_cout_iff`) · RTL: [prefix_adder.sv](rtl/prefix_adder.sv)
- [SyncFifo.lean](SilicaMine/Protocol/SyncFifo.lean) (depth `N+1`: `fifo_data_integrity`, `fifo_output_stable`, `fifo_bounded_occupancy`, …) · RTL: [sync_fifo.sv](rtl/sync_fifo.sv)
- [RoundRobinArbiter.lean](SilicaMine/Protocol/RoundRobinArbiter.lean) (`arbiter_onehot0`, `arbiter_work_conserving`, `arbiter_starvation_free`) · RTL: [rr_arbiter.sv](rtl/rr_arbiter.sv)

### 4. Bus Protocols: AXI4-Lite & TileLink-UL (arbitrary `AddrW`, `DataW`, `SourceW`)
- [Axi4Lite.lean](SilicaMine/Protocol/Axi4Lite.lean): B/R stability under backpressure, no spurious responses, write-then-read, bounded liveness · RTL: [axi4_lite_slave.sv](rtl/axi4_lite_slave.sv) · Mapping: [rtl_correspondence.md](docs/rtl_correspondence.md)
- [TileLinkUL.lean](SilicaMine/Protocol/TileLinkUL.lean): TL-UL Channel A/D slave (`Get`/`PutFullData`/`PutPartialData` → `AccessAck`/`AccessAckData`), Channel D backpressure stability, opcode/source/size matching, no spurious D, Put-then-Get consistency, bounded liveness · RTL: [tilelink_ul_slave.sv](rtl/tilelink_ul_slave.sv)

### 5. Approximate Arithmetic, MXFP8, Systolic Array, Saturating Accumulator & Compositional Refinement (Mathlib)
- [UniformQuant.lean](SilicaMine/Approx/UniformQuant.lean): uniform / INT4 / INT8 quantization error ≤ scale/2, dot-product bound for arbitrary length
- [FP8.lean](SilicaMine/Approx/FP8.lean): FP8 E4M3 bit-level model with sign symmetry and rounding error bound
- [ApproxMul.lean](SilicaMine/Approx/ApproxMul.lean): truncated multiplier worst-case error bound for arbitrary `W`, `K` · RTL: [approx_mul.sv](rtl/approx_mul.sv)
- [MXFP8.lean](SilicaMine/Approx/MXFP8.lean): OCP Microscaling MXFP8 (E8M0 shared exponent + E4M3 elements) factored dot-product equivalence, block-coupled & multi-block dot error bounds, outlier scale coupling · RTL: [mxfp8_dot.sv](rtl/mxfp8_dot.sv)
- [MXScale.lean](SilicaMine/Approx/MXScale.lean): verified cost of E8M0 block-scale selection (no-saturation policy, step < 2× ideal, subnormal separation witness, block-dot budget propagation)
- [MXScaleGap.lean](SilicaMine/Approx/MXScaleGap.lean): the step bound is not an error bound — for every n a subnormal block whose E8M0 error exceeds n× the aligned-scale error
- [SatTree.lean](SilicaMine/Approx/SatTree.lean): saturated reduction trees — additive clamp-penalty decomposition, final-clamp optimality, a strict distributed-saturation counterexample, and all-ones tightness
- [SystolicArray.lean](SilicaMine/Approx/SystolicArray.lean): weight-stationary systolic PE/chain over `SeqCircuit` with `valid/ready` stall invariance, end-to-end error decomposition, and tightness witness · RTL: [systolic_pe.sv](rtl/systolic_pe.sv)
- [ApproxRefinement.lean](SilicaMine/Core/ApproxRefinement.lean): compositional `ApproxRefines ε impl spec` on `SeqCircuit` (serial Lipschitz, parallel max/add, unbounded-cycle contractive feedback `ε / (1 - α)`, truncated multiplier instance)
- [MXFP8Systolic.lean](SilicaMine/Approx/MXFP8Systolic.lean): unified end-to-end MXFP8 systolic array theorem via `ApproxRefines` (stall invariance, block-coupled + PE error decomposition, contractive `∀ t` uniform bound `stepErr / (1 - α)`, outlier propagation)
- [SaturatingAccum.lean](SilicaMine/Approx/SaturatingAccum.lean): saturating accumulator on `SeqCircuit` (`satClamp_lipschitz`, stall invariance, no-overflow sufficient condition, rounding + overflow error decomposition, tightness) + stochastic rounding unbiasedness & variance bound `≤ 1/4` over arbitrary length `N` · RTL: [sat_accum.sv](rtl/sat_accum.sv)
- [BVDecideBridge.lean](SilicaMine/Spec/BVDecideBridge.lean) & [benchmark_scaling.md](docs/benchmark_scaling.md): hybrid `bv_decide` (CaDiCaL + LRAT) fixed-width leaf verification (`W = 4..32`) and scaling benchmark vs `∀ W` structural induction
- **Papers (IEEE 2-column LaTeX / Overleaf-ready)**: nine manuscripts under [papers/](papers/): [mxfp8-accelerator](papers/mxfp8-accelerator/) (DAC/ICCAD), [approx-refinement](papers/approx-refinement/) (CPP/FMCAD/ITP), [protocol-library](papers/protocol-library/) (FMCAD/CAV tool), [agent-audit](papers/agent-audit/) (CAV/NeurIPS D&B), the DAC/ICCAD shorts [mx-scale-gap](papers/mx-scale-gap/) and [sat-tree](papers/sat-tree/), [rtl-link](papers/rtl-link/) (FMCAD tool), [xfree-semantics](papers/xfree-semantics/) (CPP/CAV), and [silicon-boundary-x](papers/silicon-boundary-x/) (FMCAD/ICCAD/DATE). The pre-split unified draft is archived at [paper/main.tex](paper/main.tex). **Latest PDFs:** [Releases → papers-latest](https://github.com/kyama17/SilicaMine/releases/tag/papers-latest).
- v2 Research Agent Protocol & Adversarial Audit (Gate G4 vacuity + mutation testing): [AGENTS.md](AGENTS.md), [scripts/audit_runner.py](scripts/audit_runner.py), [scripts/lemma_index.py](scripts/lemma_index.py)
- **SilicaMineBench** (quantitative-error spec + mutant adequacy harness): [bench/](bench/), [docs/silicamine_bench.md](docs/silicamine_bench.md)
- **RTL co-simulation** (self-checking testbenches, Icarus Verilog): [scripts/rtl_cosim.py](scripts/rtl_cosim.py), [rtl/tb/](rtl/tb/), [docs/rtl_cosim.md](docs/rtl_cosim.md)
- **Next-theme survey** (14 ranked candidates): [docs/survey_next_themes.md](docs/survey_next_themes.md)
- **Where the RTL link is usable, and what it does not promise**: [docs/positioning.md](docs/positioning.md)
- Literature & research-agent surveys: [survey_itp_hardware.md](docs/survey_itp_hardware.md), [survey_llm_fv_and_approx.md](docs/survey_llm_fv_and_approx.md), [survey_research_agents.md](docs/survey_research_agents.md)

> Note: `rca_toNat`-style proofs and the Approx modules use `Classical.choice` (via Mathlib/`omega`); no custom axioms and no `sorry` anywhere. The first build fetches the prebuilt Mathlib cache (`lake exe cache get`).

## Mining Dashboard & Already-Mined Checker

- **Live Dashboard (GitHub Pages)**: https://kyama17.github.io/SilicaMine/
- **Mermaid Mine Map**: [docs/mine_map.md](docs/mine_map.md)

```bash
# Inspect progress across main, git worktrees, and active workers
python3 scripts/mine_map.py status

# Check whether a target or theorem has already been mined (or is in progress)
python3 scripts/mine_map.py check "ripple carry adder"

# Render docs/mine_map.md and docs/index.html
python3 scripts/mine_map.py render
```

## Quick Start

### Prerequisites
- [elan](https://github.com/leanprover/elan) (Lean 4 toolchain manager; reads [`lean-toolchain`](lean-toolchain) automatically)

### Build & Verify
```bash
bash scripts/verify.sh
```

Or run Lake directly:
```bash
lake build
lake env lean scripts/check_axioms.lean
```

## Directory Structure

```text
SilicaMine/
├── lean-toolchain                  # Pinned Lean 4 release
├── lakefile.toml                   # Lake build configuration
├── SilicaMine.lean                 # Root module
├── SilicaMine/
│   ├── Core/
│   │   ├── BitVecExt.lean          # Arbitrary-width BitVec LSB/tail decomposition
│   │   ├── Circuit.lean            # Generic synchronous sequential circuit & temporal induction
│   │   └── Tactics.lean            # Hardware simp attribute and Bool/Nat helpers
│   ├── Arithmetic/
│   │   ├── FullAdder.lean          # 1-bit HA/FA definitions and equivalence proofs
│   │   └── RippleCarryAdder.lean   # Arbitrary-width RCA and generalized proofs
│   └── Protocol/
│       ├── ValidReady.lean         # valid/ready handshake specification predicates
│       └── SkidBuffer.lean         # 2-entry registered skid buffer & trace integrity proofs
├── rtl/
│   ├── rca.sv                      # Parameterized SystemVerilog RCA
│   └── skid_buffer.sv              # Parameterized SystemVerilog Skid Buffer
├── scripts/
│   ├── check_axioms.lean           # Axiom audit via #print axioms
│   └── verify.sh                   # Build + sorry/axiom gate
└── docs/
    └── roadmap.md                  # Future verification targets
```

## Cite

The artifact is released as [`artifact-v1.7`](https://github.com/kyama17/SilicaMine/releases/tag/artifact-v1.7)
and archived with DOI [`10.5281/zenodo.25613983`](https://doi.org/10.5281/zenodo.25613983) (concept [`10.5281/zenodo.24736256`](https://doi.org/10.5281/zenodo.24736256)) (metadata in [`.zenodo.json`](.zenodo.json),
citation stub in [`CITATION.cff`](CITATION.cff)).  When you use the artifact,
cite the release and the paper(s) it accompanies; the nine manuscripts are
listed in [`papers/README.md`](papers/README.md).

## License

- **Code** (Lean, Python, RTL, scripts): MIT — see [LICENSE](LICENSE).
- **Papers** (manuscripts and figures under `papers/`): CC BY 4.0 — see
  [`papers/LICENSE`](papers/LICENSE).
