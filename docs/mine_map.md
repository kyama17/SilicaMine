# SilicaMine 採掘状況マップ (Mining Map)

> Generated at `2026-12-26T18:02:41+09:00` by `scripts/mine_map.py render`

## 1. 全体サマリー

- **Main 検証済み**: `106 / 106` 坑道
- **Worktree 採掘完了（未マージ）**: `0` 坑道
- **現在採掘中**: `0` 坑道
- **未踏（未着手）**: `0` 坑道
- **観測された定理総数**: `1363` 件

## 2. 論文カバレッジ (Paper Coverage)

各ターゲットは、そのモジュールを所有する論文に割り当てられている。件数は §6 のターゲット表と同じ統計から算出される。

| Paper | Venue | Targets | Theorems | Source |
| --- | --- | :---: | :---: | --- |
| **mxfp8-accelerator**<br/>Block-Scale Error Verification for Low-Precision AI-Accelerator Datapaths | DAC / ICCAD | 12 / 12 | 174 | [`papers/mxfp8-accelerator/`](../papers/mxfp8-accelerator/) |
| **approx-refinement**<br/>A Compositional Approximate-Refinement Calculus with a Fixed-Width/Width-Generic Bridge | CPP / FMCAD / ITP | 17 / 17 | 183 | [`papers/approx-refinement/`](../papers/approx-refinement/) |
| **protocol-library**<br/>Unbounded-Cycle Handshake and Bus Protocols in Lean 4 | FMCAD / CAV (tool track) | 13 / 13 | 249 | [`papers/protocol-library/`](../papers/protocol-library/) |
| **agent-audit**<br/>Kernel Acceptance Is Not Enough: Adversarial Vacuity and Mutation Auditing | CAV / NeurIPS D&B | _meta-paper_ | 0 | [`papers/agent-audit/`](../papers/agent-audit/) |
| **mx-scale-gap**<br/>The E8M0 Step Bound Is Not an Error Bound | DAC / ICCAD (short) | _companion of mxfp8-accelerator_ | 0 | [`papers/mx-scale-gap/`](../papers/mx-scale-gap/) |
| **sat-tree**<br/>Saturate Once: Verified Optimality of a Single Final Clamp | DAC / ICCAD (short) | _companion of mxfp8-accelerator_ | 0 | [`papers/sat-tree/`](../papers/sat-tree/) |
| **rtl-link**<br/>From Verilog to Protocols: Machine-Checked RTL Links, Pointer Arithmetic, and Cycle Costs | FMCAD (tool) / DATE-ICCAD artifact | 32 / 32 | 334 | [`papers/rtl-link/`](../papers/rtl-link/) |
| **xfree-semantics**<br/>Two-State from Four-State: Scoped Refinement, X-Optimism, and Pinned Yosys Netlist X-Shadows | CPP / CAV | 8 / 8 | 203 | [`papers/xfree-semantics/`](../papers/xfree-semantics/) |
| **silicon-boundary-x**<br/>Four-State Uncertainty at Silicon Boundaries: Kernel-Checked Blind Spots for Two-State Latency Refinement | FMCAD / ICCAD / DATE | 12 / 12 | 220 | [`papers/silicon-boundary-x/`](../papers/silicon-boundary-x/) |
| **(unassigned)**<br/>Targets without a paper assignment | - | 12 / 12 | 0 | - |

## 3. 鉱脈マップ (Mermaid)

```mermaid
flowchart LR
    Root["SilicaMine (真理鉱山)"]
    Root --> V_Core["Core (7/7)"]
    Root --> V_Arithmetic["Arithmetic (5/5)"]
    Root --> V_Protocol["Protocol (12/12)"]
    Root --> V_Approx["Approx (17/17)"]
    Root --> V_Spec["Spec (65/65)"]

    V_Core --> T_core_tactics["Hardware Simp & Bool/Nat Tactics<br/>[VERIFIED] 3 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_core_tactics verified
    V_Core --> T_core_bitvec_ext["Arbitrary-Width BitVec Decomposition<br/>[VERIFIED] 8 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_core_bitvec_ext verified
    V_Core --> T_core_circuit["Synchronous Sequential Circuit Model<br/>[VERIFIED] 3 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_core_circuit verified
    V_Arithmetic --> T_arith_full_adder["1-bit Half & Full Adder<br/>[VERIFIED] 4 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_arith_full_adder verified
    V_Arithmetic --> T_arith_rca["Arbitrary-Width Ripple-Carry Adder<br/>[VERIFIED] 5 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_arith_rca verified
    V_Arithmetic --> T_arith_prefix_adder["Parallel-Prefix Adder (Kogge-Stone / Brent-Kung)<br/>[VERIFIED] 11 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_arith_prefix_adder verified
    V_Arithmetic --> T_arith_multiplier["Parameterized Exact Multiplier<br/>[VERIFIED] 8 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_arith_multiplier verified
    V_Arithmetic --> T_arith_mul_refinement["Approximate-to-Exact Multiplier Refinement<br/>[VERIFIED] 5 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_arith_mul_refinement verified
    V_Protocol --> T_proto_valid_ready["Valid/Ready Handshake Specification<br/>[VERIFIED] 1 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_valid_ready verified
    V_Protocol --> T_proto_skid_buffer["Registered 2-Entry Skid Buffer<br/>[VERIFIED] 11 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_skid_buffer verified
    V_Protocol --> T_proto_sync_fifo["Arbitrary-Depth Synchronous FIFO<br/>[VERIFIED] 12 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_sync_fifo verified
    V_Protocol --> T_proto_rr_arbiter["N-Port Round-Robin Arbiter<br/>[VERIFIED] 21 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_rr_arbiter verified
    V_Protocol --> T_proto_axi4_lite["AXI4-Lite 5-Channel Slave<br/>[VERIFIED] 22 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_axi4_lite verified
    V_Protocol --> T_proto_tilelink_ul["TileLink-UL Bus Protocol & Slave<br/>[VERIFIED] 24 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_tilelink_ul verified
    V_Protocol --> T_proto_cdc_fifo["Two-Clock FIFO with Gray-Coded Pointers<br/>[VERIFIED] 39 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_cdc_fifo verified
    V_Protocol --> T_proto_cdc_latency["Bounded-Gap End-to-End Latency of the Two-Clock FIFO<br/>[VERIFIED] 28 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_cdc_latency verified
    V_Protocol --> T_proto_i2c_arbitration["Open-Drain Multi-Master Wired-AND Arbitration<br/>[VERIFIED] 23 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_i2c_arbitration verified
    V_Protocol --> T_proto_async_handshake["Asynchronous Four-Phase Bundled-Data Handshake<br/>[VERIFIED] 18 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_async_handshake verified
    V_Protocol --> T_proto_axi4lite_crossbar["Parametric AXI4-Lite Crossbar Response Routing<br/>[VERIFIED] 12 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_axi4lite_crossbar verified
    V_Protocol --> T_proto_axi4lite_crossbar_liveness["Arbitrary-N AXI4-Lite Crossbar Liveness<br/>[VERIFIED] 16 thm / 0 sorry<br/>paper: protocol-library"]
    class T_proto_axi4lite_crossbar_liveness verified
    V_Approx --> T_approx_uniform_quant["Uniform INT4/INT8 Quantization Error Bounds<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_uniform_quant verified
    V_Approx --> T_approx_fp8["FP8 E4M3 Representation & Rounding Bound<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_fp8 verified
    V_Approx --> T_approx_fp8_bridge["E4M3 Surrogate-to-FloatLib Bridge and Its Two NaN Codes<br/>[VERIFIED] 32 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_fp8_bridge verified
    V_Approx --> T_approx_mul["Truncated Approximate Multiplier<br/>[VERIFIED] 5 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_mul verified
    V_Approx --> T_approx_mxfp8["MXFP8 Block-Scale Error Theory (E8M0 + E4M3)<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_mxfp8 verified
    V_Approx --> T_approx_systolic["Approximate Systolic Array End-to-End Error Bounds<br/>[VERIFIED] 25 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_systolic verified
    V_Approx --> T_approx_mxfp8_systolic["Unified MXFP8 Systolic Array via ApproxRefines<br/>[VERIFIED] 19 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_mxfp8_systolic verified
    V_Approx --> T_approx_sat_accum["Saturating Accumulator & Stochastic Rounding<br/>[VERIFIED] 36 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_sat_accum verified
    V_Approx --> T_approx_mx_scale["E8M0 Block-Scale Policy Cost Analysis<br/>[VERIFIED] 6 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_mx_scale verified
    V_Approx --> T_approx_mx_scale_gap["E8M0 Step-vs-Error Gap<br/>[VERIFIED] 4 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_mx_scale_gap verified
    V_Approx --> T_approx_top2_mask["2:4 Structured-Sparsity Mask Optimality<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_top2_mask verified
    V_Approx --> T_approx_sat_tree["Saturated Reduction Tree Optimality<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: mxfp8-accelerator"]
    class T_approx_sat_tree verified
    V_Core --> T_core_approx_refinement["Compositional Approximate Refinement (ApproxRefines)<br/>[VERIFIED] 26 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_core_approx_refinement verified
    V_Core --> T_core_latency_refinement["Latency-Indexed Approximate Refinement<br/>[VERIFIED] 8 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_core_latency_refinement verified
    V_Spec --> T_spec_bv_decide_bridge["Hybrid bv_decide Fixed-Width Bridge & Scaling Benchmark<br/>[VERIFIED] 20 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_spec_bv_decide_bridge verified
    V_Spec --> T_spec_closure_soundness["Kernel-Checked Closure Soundness: Deadline-Witness Reveal and Survivor Classification<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_spec_closure_soundness verified
    V_Spec --> T_spec_rtl_correspondence["SystemVerilog RTL Correspondence Map<br/>[VERIFIED] 0 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_rtl_correspondence verified
    V_Spec --> T_spec_onfi_timing["ONFI 6.0 Timing Contract for NAND Controllers<br/>[VERIFIED] 22 thm / 0 sorry<br/>paper: protocol-library"]
    class T_spec_onfi_timing verified
    V_Approx --> T_approx_anytime_refinement["Deadline-Indexed Anytime Refinement with a Certified Early Exit<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_approx_anytime_refinement verified
    V_Approx --> T_approx_stochastic_deadline["Deadline-Indexed Stochastic-Rounding Mean-Error Contract<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_approx_stochastic_deadline verified
    V_Approx --> T_approx_deadline_policy["Deadline-Indexed 2:4-versus-Dense Policy Crossover<br/>[VERIFIED] 19 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_approx_deadline_policy verified
    V_Spec --> T_spec_rtl_skid["RTL Refinement Link for the Skid Buffer<br/>[VERIFIED] 15 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_rtl_skid verified
    V_Spec --> T_spec_yosys_skid["Kernel-Checked Yosys-JSON to RTL Link for the Skid Buffer (DATA_W = 1)<br/>[VERIFIED] 14 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_skid verified
    V_Spec --> T_spec_yosys_skid_param["Width-Symbolic Yosys-JSON Link for the Skid Buffer (DATA_W = W)<br/>[VERIFIED] 14 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_skid_param verified
    V_Spec --> T_spec_yosys_fifo_param["Width-Symbolic Yosys-JSON Link for sync_fifo with a Memory Array (DEPTH = 2, DATA_W = W)<br/>[VERIFIED] 15 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_fifo_param verified
    V_Spec --> T_spec_yosys_prim_fifo["External OpenTitan prim_fifo_sync Link (Depth = 2, Width = 8) to Protocol.SyncFifo through a Documented Yosys Shim<br/>[VERIFIED] 20 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_fifo verified
    V_Spec --> T_spec_prim_fifo_observables["Recovered raw-port observables of the adapted OpenTitan FIFO<br/>[VERIFIED] 3 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_prim_fifo_observables verified
    V_Spec --> T_spec_yosys_arbiter["Bit-Level Yosys-JSON Link for rr_arbiter (N_REQ = 4): $mod, $shiftx, $shift, $neg, $or, $logic_and<br/>[VERIFIED] 13 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_arbiter verified
    V_Spec --> T_spec_prim_arbiter_ppc["First stateful external-RTL link: adapted OpenTitan prim_arbiter_ppc (N=4, EnDataPort=0) one-step mask and grant facts<br/>[VERIFIED] 7 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_prim_arbiter_ppc verified
    V_Spec --> T_spec_fifo_depth_harness["Sampled-DEPTH Yosys-JSON Translation Validation for sync_fifo (DEPTH in {2,3,4}, DATA_W = 1) and the 2^k Schema Boundary<br/>[VERIFIED] 18 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_fifo_depth_harness verified
    V_Spec --> T_spec_fifo_depth_schema["The 2^k Schema Boundary for the Generated sync_fifo (BitVec vs Nat Transcription)<br/>[VERIFIED] 11 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_fifo_depth_schema verified
    V_Spec --> T_spec_rtl_sync_fifo["RTL Refinement Link for the Synchronous FIFO<br/>[VERIFIED] 37 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_rtl_sync_fifo verified
    V_Spec --> T_spec_rtl_arbiter["RTL Refinement Link for the Four-Requester Round-Robin Arbiter<br/>[VERIFIED] 19 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_rtl_arbiter verified
    V_Spec --> T_spec_xfree_refinement["Four-State to Two-State RTL Refinement with an X-Free Witness<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_xfree_refinement verified
    V_Spec --> T_spec_xoptimism_check["A Syntactic X-Optimism Checker with a Conservativeness Witness<br/>[VERIFIED] 23 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_xoptimism_check verified
    V_Approx --> T_approx_softmax_l1_sensitivity["Sharp l-infinity to l-1 Sensitivity of Softmax with an MXFP8 Interface<br/>[VERIFIED] 25 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_approx_softmax_l1_sensitivity verified
    V_Approx --> T_approx_width_div["W-bit Truncated Divider Feasible Region<br/>[VERIFIED] 8 thm / 0 sorry<br/>paper: approx-refinement"]
    class T_approx_width_div verified
    V_Core --> T_core_cost_refinement["Deadline-Indexed Cost Refinement<br/>[VERIFIED] 2 thm / 0 sorry<br/>paper: rtl-link"]
    class T_core_cost_refinement verified
    V_Spec --> T_spec_rtl_cost["RTL Write-Transaction Cost: Exact 1+Skew, Sharp WCET, No Constant Shift<br/>[VERIFIED] 25 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_rtl_cost verified
    V_Spec --> T_spec_rtl_template["Generic RTL Semantics Template<br/>[VERIFIED] 3 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_rtl_template verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_large_edp1["TCB-free MetaM reduction and EDP=1/N=4 regression links for OpenTitan prim_arbiter_ppc<br/>[VERIFIED] 7 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_large_edp1 verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_n8_base["Shared N=8 link aliases and bit-trick predicate equivalences<br/>[VERIFIED] 2 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_n8_base verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_n8_mask["N=8 top-closed mask step<br/>[VERIFIED] 1 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_n8_mask verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_n8_gnt["N=8 grant one-hot-or-zero<br/>[VERIFIED] 1 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_n8_gnt verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_n8_idxgnt["N=8 index/grant agreement<br/>[VERIFIED] 1 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_n8_idxgnt verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_n8_lock["N=8 backpressure index lock<br/>[VERIFIED] 1 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_n8_lock verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_n8_helpers["N=8 kernel bit-trick helpers for winner one-hot and index/grant agreement<br/>[VERIFIED] 2 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_n8_helpers verified
    V_Spec --> T_spec_yosys_prim_arbiter_ppc_large_facade["Facade for the TCB-free MetaM reduction and larger-parameter prim_arbiter_ppc links<br/>[VERIFIED] 0 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_yosys_prim_arbiter_ppc_large_facade verified
    V_Spec --> T_spec_arbiter_liveness_n4["Kernel-checked bounded response and rank certificate for OpenTitan prim_arbiter_ppc at N=4<br/>[VERIFIED] 7 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_arbiter_liveness_n4 verified
    V_Spec --> T_spec_arbiter_liveness_n8["N=8 lift of kernel-checked bounded response for OpenTitan prim_arbiter_ppc<br/>[VERIFIED] 12 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_arbiter_liveness_n8 verified
    V_Spec --> T_spec_arbiter_liveness_abstract["Abstract liveness wrappers and RTL-to-protocol transfer for prim_arbiter_ppc<br/>[VERIFIED] 3 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_arbiter_liveness_abstract verified
    V_Spec --> T_spec_ppc_arbiter_generic["Generic forall-N prim_arbiter_ppc kernel API (top-closed mask step, disjunctive rank, bounded response, liveness transfer)<br/>[VERIFIED] 59 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_ppc_arbiter_generic verified
    V_Spec --> T_spec_stateful_x_detector["Stateful X-taint detector (multi-cycle hold, reset boundary, mux optimism)<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_stateful_x_detector verified
    V_Spec --> T_spec_stateful_x_detector_width["Width-generalised stateful X-taint detector (component hold, mux verdict, aggregate taint count)<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_stateful_x_detector_width verified
    V_Spec --> T_gen_prim_fifo_async_d4_w8["Generated adapted OpenTitan prim_fifo_async netlist model (Depth=4, Width=8, 59 cells)<br/>[VERIFIED] 0 thm / 0 sorry<br/>paper: rtl-link"]
    class T_gen_prim_fifo_async_d4_w8 verified
    V_Spec --> T_spec_prim_fifo_async_model["Two-clock nondeterministic resolve model and stale-pointer invariant for prim_fifo_async<br/>[VERIFIED] 2 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_prim_fifo_async_model verified
    V_Spec --> T_spec_cdc_fifo_async["Kernel-checked CDC safety headline theorems for adapted prim_fifo_async<br/>[VERIFIED] 11 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_cdc_fifo_async verified
    V_Spec --> T_spec_x_sticky_latency["Stateful X vs timing: sticky-X latency blind spot and unsatisfiable default-repair premise<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_sticky_latency verified
    V_Spec --> T_spec_x_reset_sticky["Async-reset release X: flag/reg separation and forall-input persistence<br/>[VERIFIED] 7 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_reset_sticky verified
    V_Spec --> T_spec_x_sram_collision["SRAM/array R-W collision X: sparse target-only taint and persistence<br/>[VERIFIED] 7 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_sram_collision verified
    V_Spec --> T_spec_x_sram_uninit["Uninitialised SRAM/array X: per-cell flag, sparse write init, monotone persistence<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_sram_uninit verified
    V_Spec --> T_spec_x_power_retention["Power-domain retention X: multi-phase save-off-restore FSM and persistence<br/>[VERIFIED] 15 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_power_retention verified
    V_Spec --> T_spec_x_bus_arbiter["Bus arbitration/backpressure X: pending-request and in-flight-grant separation<br/>[VERIFIED] 30 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_bus_arbiter verified
    V_Spec --> T_spec_x_dft_scan["DFT scan-boundary X: registered scan-enable mode and scan-chain bleed/persistence<br/>[VERIFIED] 12 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_dft_scan verified
    V_Spec --> T_spec_x_clock_gate["Clock-gating/glitch boundary X: ICG latch phases, gated-clock merge and persistence<br/>[VERIFIED] 15 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_clock_gate verified
    V_Spec --> T_spec_x_reset_sync["Reset-synchronizer recovery/removal X: pending/released flags, stage chain and live taint<br/>[VERIFIED] 33 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_x_reset_sync verified
    V_Spec --> T_spec_scoped_latency_refines["Scoped Recovery interface and reset-synchronizer clean-release recovery with clause necessity<br/>[VERIFIED] 29 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_scoped_latency_refines verified
    V_Spec --> T_spec_scoped_sram_exclusive["Scoped SRAM R/W-exclusive and known-write-data recovery with both-clause necessity<br/>[VERIFIED] 26 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_scoped_sram_exclusive verified
    V_Spec --> T_spec_scoped_power_retained["Scoped power-retention retained-only and known-din recovery with both-clause necessity<br/>[VERIFIED] 28 thm / 0 sorry<br/>paper: silicon-boundary-x"]
    class T_spec_scoped_power_retained verified
    V_Spec --> T_spec_yosys_netlist_xshadow["Cell-level X-shadow of pinned Yosys skid_buffer images and W=2 control-vs-data taint fan-out<br/>[VERIFIED] 10 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_yosys_netlist_xshadow verified
    V_Spec --> T_spec_prim_fifo_d2_xshadow["Pinned Yosys prim_fifo_sync (Depth=2, Width=8) X-shadow: reset-less $dff storage preservation and known-state compatibility<br/>[VERIFIED] 48 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_prim_fifo_d2_xshadow verified
    V_Spec --> T_spec_prim_arbiter_ppc_xshadow["Pinned Yosys prim_arbiter_ppc (N=4, EnDataPort=0) mask $adff X-shadow: reset clear, backpressure branches and grant fan-out<br/>[VERIFIED] 36 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_prim_arbiter_ppc_xshadow verified
    V_Spec --> T_spec_prim_fifo_xbridge["Pinned OpenTitan prim_fifo_sync X-shadow write-before-read recovery and X-aware bridge<br/>[VERIFIED] 57 thm / 0 sorry<br/>paper: xfree-semantics"]
    class T_spec_prim_fifo_xbridge verified
    V_Spec --> T_spec_prim_fifo_secure["OpenTitan prim_fifo_sync Secure=1 external RTL link<br/>[VERIFIED] 9 thm / 0 sorry<br/>paper: rtl-link"]
    class T_spec_prim_fifo_secure verified
    V_Core --> T_unregistered_SilicaMine_Core_ModelReduce_lean["ModelReduce<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Core_ModelReduce_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_ArbiterN4_lean["ArbiterN4<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_ArbiterN4_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_FifoD2_lean["FifoD2<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_FifoD2_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_FifoD3_lean["FifoD3<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_FifoD3_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_FifoD4_lean["FifoD4<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_FifoD4_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_PrimArbiterPpcN4_lean["PrimArbiterPpcN4<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_PrimArbiterPpcN4_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_PrimArbiterPpcN4Edp1Dw8_lean["PrimArbiterPpcN4Edp1Dw8<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_PrimArbiterPpcN4Edp1Dw8_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_PrimArbiterPpcN8Edp0_lean["PrimArbiterPpcN8Edp0<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_PrimArbiterPpcN8Edp0_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_PrimFifoD2_lean["PrimFifoD2<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_PrimFifoD2_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_Gen_SkidDw1_lean["SkidDw1<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_Gen_SkidDw1_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_YosysFifoParam_lean["YosysFifoParam<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_YosysFifoParam_lean verified
    V_Spec --> T_unregistered_SilicaMine_Spec_YosysSkidParam_lean["YosysSkidParam<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_unregistered_SilicaMine_Spec_YosysSkidParam_lean verified

    classDef verified fill:#14532d,stroke:#22c55e,color:#f0fdf4
    classDef ready fill:#1e3a8a,stroke:#3b82f6,color:#eff6ff
    classDef mining fill:#78350f,stroke:#f59e0b,color:#fffbeb
    classDef todo fill:#1f2937,stroke:#6b7280,color:#d1d5db
```

## 4. 鉱脈別進捗

| 鉱脈 | テーマ | Main 検証済 | 採掘中 / 未マージ | 定理数 | `sorry` |
| --- | --- | :---: | :---: | :---: | :---: |
| **Core** | Foundation | 7 / 7 | 0 | 50 | 0 |
| **Arithmetic** | Theme 1 | 5 / 5 | 0 | 33 | 0 |
| **Protocol** | Theme 2 & 4 | 12 / 12 | 0 | 227 | 0 |
| **Approx** | Theme 3 | 17 / 17 | 0 | 246 | 0 |
| **Spec** | Theme 2 | 65 / 65 | 0 | 807 | 0 |

## 5. 稼働中マイナー & Worktree

_現在アクティブな worktree はありません。_

## 6. 坑道・定理インデックス（既掘チェック用）

| Status | Vein | Target | Module / Path | Paper | Theorems | `sorry` | Location |
| --- | --- | --- | --- | --- | :---: | :---: | --- |
| `VERIFIED` | Core | Hardware Simp & Bool/Nat Tactics | [`SilicaMine/Core/Tactics.lean`](../SilicaMine/Core/Tactics.lean) | [`approx-refinement`](../papers/approx-refinement/) | 3 | 0 | `main (SilicaMine/Core/Tactics.lean)` |
| `VERIFIED` | Core | Arbitrary-Width BitVec Decomposition | [`SilicaMine/Core/BitVecExt.lean`](../SilicaMine/Core/BitVecExt.lean) | [`approx-refinement`](../papers/approx-refinement/) | 8 | 0 | `main (SilicaMine/Core/BitVecExt.lean)` |
| `VERIFIED` | Core | Synchronous Sequential Circuit Model | [`SilicaMine/Core/Circuit.lean`](../SilicaMine/Core/Circuit.lean) | [`approx-refinement`](../papers/approx-refinement/) | 3 | 0 | `main (SilicaMine/Core/Circuit.lean)` |
| `VERIFIED` | Arithmetic | 1-bit Half & Full Adder | [`SilicaMine/Arithmetic/FullAdder.lean`](../SilicaMine/Arithmetic/FullAdder.lean) | [`approx-refinement`](../papers/approx-refinement/) | 4 | 0 | `main (SilicaMine/Arithmetic/FullAdder.lean)` |
| `VERIFIED` | Arithmetic | Arbitrary-Width Ripple-Carry Adder | [`SilicaMine/Arithmetic/RippleCarryAdder.lean`](../SilicaMine/Arithmetic/RippleCarryAdder.lean) | [`approx-refinement`](../papers/approx-refinement/) | 5 | 0 | `main (SilicaMine/Arithmetic/RippleCarryAdder.lean)` |
| `VERIFIED` | Arithmetic | Parallel-Prefix Adder (Kogge-Stone / Brent-Kung) | [`SilicaMine/Arithmetic/PrefixAdder.lean`](../SilicaMine/Arithmetic/PrefixAdder.lean) | [`approx-refinement`](../papers/approx-refinement/) | 11 | 0 | `main (SilicaMine/Arithmetic/PrefixAdder.lean)` |
| `VERIFIED` | Arithmetic | Parameterized Exact Multiplier | [`SilicaMine/Arithmetic/Multiplier.lean`](../SilicaMine/Arithmetic/Multiplier.lean) | [`approx-refinement`](../papers/approx-refinement/) | 8 | 0 | `main (SilicaMine/Arithmetic/Multiplier.lean)` |
| `VERIFIED` | Arithmetic | Approximate-to-Exact Multiplier Refinement | [`SilicaMine/Arithmetic/MulRefinement.lean`](../SilicaMine/Arithmetic/MulRefinement.lean) | [`approx-refinement`](../papers/approx-refinement/) | 5 | 0 | `main (SilicaMine/Arithmetic/MulRefinement.lean)` |
| `VERIFIED` | Protocol | Valid/Ready Handshake Specification | [`SilicaMine/Protocol/ValidReady.lean`](../SilicaMine/Protocol/ValidReady.lean) | [`protocol-library`](../papers/protocol-library/) | 1 | 0 | `main (SilicaMine/Protocol/ValidReady.lean)` |
| `VERIFIED` | Protocol | Registered 2-Entry Skid Buffer | [`SilicaMine/Protocol/SkidBuffer.lean`](../SilicaMine/Protocol/SkidBuffer.lean) | [`protocol-library`](../papers/protocol-library/) | 11 | 0 | `main (SilicaMine/Protocol/SkidBuffer.lean)` |
| `VERIFIED` | Protocol | Arbitrary-Depth Synchronous FIFO | [`SilicaMine/Protocol/SyncFifo.lean`](../SilicaMine/Protocol/SyncFifo.lean) | [`protocol-library`](../papers/protocol-library/) | 12 | 0 | `main (SilicaMine/Protocol/SyncFifo.lean)` |
| `VERIFIED` | Protocol | N-Port Round-Robin Arbiter | [`SilicaMine/Protocol/RoundRobinArbiter.lean`](../SilicaMine/Protocol/RoundRobinArbiter.lean) | [`protocol-library`](../papers/protocol-library/) | 21 | 0 | `main (SilicaMine/Protocol/RoundRobinArbiter.lean)` |
| `VERIFIED` | Protocol | AXI4-Lite 5-Channel Slave | [`SilicaMine/Protocol/Axi4Lite.lean`](../SilicaMine/Protocol/Axi4Lite.lean) | [`protocol-library`](../papers/protocol-library/) | 22 | 0 | `main (SilicaMine/Protocol/Axi4Lite.lean)` |
| `VERIFIED` | Protocol | TileLink-UL Bus Protocol & Slave | [`SilicaMine/Protocol/TileLinkUL.lean`](../SilicaMine/Protocol/TileLinkUL.lean) | [`protocol-library`](../papers/protocol-library/) | 24 | 0 | `main (SilicaMine/Protocol/TileLinkUL.lean)` |
| `VERIFIED` | Protocol | Two-Clock FIFO with Gray-Coded Pointers | [`SilicaMine/Protocol/CdcFifo.lean`](../SilicaMine/Protocol/CdcFifo.lean) | [`protocol-library`](../papers/protocol-library/) | 39 | 0 | `main (SilicaMine/Protocol/CdcFifo.lean)` |
| `VERIFIED` | Protocol | Bounded-Gap End-to-End Latency of the Two-Clock FIFO | [`SilicaMine/Protocol/CdcLatency.lean`](../SilicaMine/Protocol/CdcLatency.lean) | [`protocol-library`](../papers/protocol-library/) | 28 | 0 | `main (SilicaMine/Protocol/CdcLatency.lean)` |
| `VERIFIED` | Protocol | Open-Drain Multi-Master Wired-AND Arbitration | [`SilicaMine/Protocol/I2cArbitration.lean`](../SilicaMine/Protocol/I2cArbitration.lean) | [`protocol-library`](../papers/protocol-library/) | 23 | 0 | `main (SilicaMine/Protocol/I2cArbitration.lean)` |
| `VERIFIED` | Protocol | Asynchronous Four-Phase Bundled-Data Handshake | [`SilicaMine/Protocol/AsyncHandshake.lean`](../SilicaMine/Protocol/AsyncHandshake.lean) | [`protocol-library`](../papers/protocol-library/) | 18 | 0 | `main (SilicaMine/Protocol/AsyncHandshake.lean)` |
| `VERIFIED` | Protocol | Parametric AXI4-Lite Crossbar Response Routing | [`SilicaMine/Protocol/Axi4LiteCrossbar.lean`](../SilicaMine/Protocol/Axi4LiteCrossbar.lean) | [`protocol-library`](../papers/protocol-library/) | 12 | 0 | `main (SilicaMine/Protocol/Axi4LiteCrossbar.lean)` |
| `VERIFIED` | Protocol | Arbitrary-N AXI4-Lite Crossbar Liveness | [`SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean`](../SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean) | [`protocol-library`](../papers/protocol-library/) | 16 | 0 | `main (SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean)` |
| `VERIFIED` | Approx | Uniform INT4/INT8 Quantization Error Bounds | [`SilicaMine/Approx/UniformQuant.lean`](../SilicaMine/Approx/UniformQuant.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 10 | 0 | `main (SilicaMine/Approx/UniformQuant.lean)` |
| `VERIFIED` | Approx | FP8 E4M3 Representation & Rounding Bound | [`SilicaMine/Approx/FP8.lean`](../SilicaMine/Approx/FP8.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 9 | 0 | `main (SilicaMine/Approx/FP8.lean)` |
| `VERIFIED` | Approx | E4M3 Surrogate-to-FloatLib Bridge and Its Two NaN Codes | [`SilicaMine/Approx/FP8Bridge.lean`](../SilicaMine/Approx/FP8Bridge.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 32 | 0 | `main (SilicaMine/Approx/FP8Bridge.lean)` |
| `VERIFIED` | Approx | Truncated Approximate Multiplier | [`SilicaMine/Approx/ApproxMul.lean`](../SilicaMine/Approx/ApproxMul.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 5 | 0 | `main (SilicaMine/Approx/ApproxMul.lean)` |
| `VERIFIED` | Approx | MXFP8 Block-Scale Error Theory (E8M0 + E4M3) | [`SilicaMine/Approx/MXFP8.lean`](../SilicaMine/Approx/MXFP8.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 10 | 0 | `main (SilicaMine/Approx/MXFP8.lean)` |
| `VERIFIED` | Approx | Approximate Systolic Array End-to-End Error Bounds | [`SilicaMine/Approx/SystolicArray.lean`](../SilicaMine/Approx/SystolicArray.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 25 | 0 | `main (SilicaMine/Approx/SystolicArray.lean)` |
| `VERIFIED` | Approx | Unified MXFP8 Systolic Array via ApproxRefines | [`SilicaMine/Approx/MXFP8Systolic.lean`](../SilicaMine/Approx/MXFP8Systolic.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 19 | 0 | `main (SilicaMine/Approx/MXFP8Systolic.lean)` |
| `VERIFIED` | Approx | Saturating Accumulator & Stochastic Rounding | [`SilicaMine/Approx/SaturatingAccum.lean`](../SilicaMine/Approx/SaturatingAccum.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 36 | 0 | `main (SilicaMine/Approx/SaturatingAccum.lean)` |
| `VERIFIED` | Approx | E8M0 Block-Scale Policy Cost Analysis | [`SilicaMine/Approx/MXScale.lean`](../SilicaMine/Approx/MXScale.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 6 | 0 | `main (SilicaMine/Approx/MXScale.lean)` |
| `VERIFIED` | Approx | E8M0 Step-vs-Error Gap | [`SilicaMine/Approx/MXScaleGap.lean`](../SilicaMine/Approx/MXScaleGap.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 4 | 0 | `main (SilicaMine/Approx/MXScaleGap.lean)` |
| `VERIFIED` | Approx | 2:4 Structured-Sparsity Mask Optimality | [`SilicaMine/Approx/SparseMask.lean`](../SilicaMine/Approx/SparseMask.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 9 | 0 | `main (SilicaMine/Approx/SparseMask.lean)` |
| `VERIFIED` | Approx | Saturated Reduction Tree Optimality | [`SilicaMine/Approx/SatTree.lean`](../SilicaMine/Approx/SatTree.lean) | [`mxfp8-accelerator`](../papers/mxfp8-accelerator/) | 9 | 0 | `main (SilicaMine/Approx/SatTree.lean)` |
| `VERIFIED` | Core | Compositional Approximate Refinement (ApproxRefines) | [`SilicaMine/Core/ApproxRefinement.lean`](../SilicaMine/Core/ApproxRefinement.lean) | [`approx-refinement`](../papers/approx-refinement/) | 26 | 0 | `main (SilicaMine/Core/ApproxRefinement.lean)` |
| `VERIFIED` | Core | Latency-Indexed Approximate Refinement | [`SilicaMine/Core/LatencyRefinement.lean`](../SilicaMine/Core/LatencyRefinement.lean) | [`approx-refinement`](../papers/approx-refinement/) | 8 | 0 | `main (SilicaMine/Core/LatencyRefinement.lean)` |
| `VERIFIED` | Spec | Hybrid bv_decide Fixed-Width Bridge & Scaling Benchmark | [`SilicaMine/Spec/BVDecideBridge.lean`](../SilicaMine/Spec/BVDecideBridge.lean) | [`approx-refinement`](../papers/approx-refinement/) | 20 | 0 | `main (SilicaMine/Spec/BVDecideBridge.lean)` |
| `VERIFIED` | Spec | Kernel-Checked Closure Soundness: Deadline-Witness Reveal and Survivor Classification | [`SilicaMine/Spec/ClosureSoundness.lean`](../SilicaMine/Spec/ClosureSoundness.lean) | [`approx-refinement`](../papers/approx-refinement/) | 10 | 0 | `main (SilicaMine/Spec/ClosureSoundness.lean)` |
| `VERIFIED` | Spec | SystemVerilog RTL Correspondence Map | [`docs/rtl_correspondence.md`](../docs/rtl_correspondence.md) | [`rtl-link`](../papers/rtl-link/) | 0 | 0 | `main (docs/rtl_correspondence.md)` |
| `VERIFIED` | Spec | ONFI 6.0 Timing Contract for NAND Controllers | [`SilicaMine/Spec/OnfiTiming.lean`](../SilicaMine/Spec/OnfiTiming.lean) | [`protocol-library`](../papers/protocol-library/) | 22 | 0 | `main (SilicaMine/Spec/OnfiTiming.lean)` |
| `VERIFIED` | Approx | Deadline-Indexed Anytime Refinement with a Certified Early Exit | [`SilicaMine/Approx/AnytimeRefinement.lean`](../SilicaMine/Approx/AnytimeRefinement.lean) | [`approx-refinement`](../papers/approx-refinement/) | 10 | 0 | `main (SilicaMine/Approx/AnytimeRefinement.lean)` |
| `VERIFIED` | Approx | Deadline-Indexed Stochastic-Rounding Mean-Error Contract | [`SilicaMine/Approx/StochasticDeadline.lean`](../SilicaMine/Approx/StochasticDeadline.lean) | [`approx-refinement`](../papers/approx-refinement/) | 10 | 0 | `main (SilicaMine/Approx/StochasticDeadline.lean)` |
| `VERIFIED` | Approx | Deadline-Indexed 2:4-versus-Dense Policy Crossover | [`SilicaMine/Approx/DeadlinePolicy.lean`](../SilicaMine/Approx/DeadlinePolicy.lean) | [`approx-refinement`](../papers/approx-refinement/) | 19 | 0 | `main (SilicaMine/Approx/DeadlinePolicy.lean)` |
| `VERIFIED` | Spec | RTL Refinement Link for the Skid Buffer | [`SilicaMine/Spec/RtlSkid.lean`](../SilicaMine/Spec/RtlSkid.lean) | [`rtl-link`](../papers/rtl-link/) | 15 | 0 | `main (SilicaMine/Spec/RtlSkid.lean)` |
| `VERIFIED` | Spec | Kernel-Checked Yosys-JSON to RTL Link for the Skid Buffer (DATA_W = 1) | [`SilicaMine/Spec/YosysSkid.lean`](../SilicaMine/Spec/YosysSkid.lean) | [`rtl-link`](../papers/rtl-link/) | 14 | 0 | `main (SilicaMine/Spec/YosysSkid.lean)` |
| `VERIFIED` | Spec | Width-Symbolic Yosys-JSON Link for the Skid Buffer (DATA_W = W) | [`SilicaMine/Spec/YosysSkidParamLink.lean`](../SilicaMine/Spec/YosysSkidParamLink.lean) | [`rtl-link`](../papers/rtl-link/) | 14 | 0 | `main (SilicaMine/Spec/YosysSkidParamLink.lean)` |
| `VERIFIED` | Spec | Width-Symbolic Yosys-JSON Link for sync_fifo with a Memory Array (DEPTH = 2, DATA_W = W) | [`SilicaMine/Spec/YosysFifoParamLink.lean`](../SilicaMine/Spec/YosysFifoParamLink.lean) | [`rtl-link`](../papers/rtl-link/) | 15 | 0 | `main (SilicaMine/Spec/YosysFifoParamLink.lean)` |
| `VERIFIED` | Spec | External OpenTitan prim_fifo_sync Link (Depth = 2, Width = 8) to Protocol.SyncFifo through a Documented Yosys Shim | [`SilicaMine/Spec/YosysPrimFifo.lean`](../SilicaMine/Spec/YosysPrimFifo.lean) | [`rtl-link`](../papers/rtl-link/) | 20 | 0 | `main (SilicaMine/Spec/YosysPrimFifo.lean)` |
| `VERIFIED` | Spec | Recovered raw-port observables of the adapted OpenTitan FIFO | [`SilicaMine/Spec/PrimFifoObservables.lean`](../SilicaMine/Spec/PrimFifoObservables.lean) | [`rtl-link`](../papers/rtl-link/) | 3 | 0 | `main (SilicaMine/Spec/PrimFifoObservables.lean)` |
| `VERIFIED` | Spec | Bit-Level Yosys-JSON Link for rr_arbiter (N_REQ = 4): $mod, $shiftx, $shift, $neg, $or, $logic_and | [`SilicaMine/Spec/YosysArbiter.lean`](../SilicaMine/Spec/YosysArbiter.lean) | [`rtl-link`](../papers/rtl-link/) | 13 | 0 | `main (SilicaMine/Spec/YosysArbiter.lean)` |
| `VERIFIED` | Spec | First stateful external-RTL link: adapted OpenTitan prim_arbiter_ppc (N=4, EnDataPort=0) one-step mask and grant facts | [`SilicaMine/Spec/YosysPrimArbiterPpc.lean`](../SilicaMine/Spec/YosysPrimArbiterPpc.lean) | [`rtl-link`](../papers/rtl-link/) | 7 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpc.lean)` |
| `VERIFIED` | Spec | Sampled-DEPTH Yosys-JSON Translation Validation for sync_fifo (DEPTH in {2,3,4}, DATA_W = 1) and the 2^k Schema Boundary | [`SilicaMine/Spec/FifoDepthLink.lean`](../SilicaMine/Spec/FifoDepthLink.lean) | [`rtl-link`](../papers/rtl-link/) | 18 | 0 | `main (SilicaMine/Spec/FifoDepthLink.lean)` |
| `VERIFIED` | Spec | The 2^k Schema Boundary for the Generated sync_fifo (BitVec vs Nat Transcription) | [`SilicaMine/Spec/FifoDepthSchema.lean`](../SilicaMine/Spec/FifoDepthSchema.lean) | [`rtl-link`](../papers/rtl-link/) | 11 | 0 | `main (SilicaMine/Spec/FifoDepthSchema.lean)` |
| `VERIFIED` | Spec | RTL Refinement Link for the Synchronous FIFO | [`SilicaMine/Spec/RtlSyncFifo.lean`](../SilicaMine/Spec/RtlSyncFifo.lean) | [`rtl-link`](../papers/rtl-link/) | 37 | 0 | `main (SilicaMine/Spec/RtlSyncFifo.lean)` |
| `VERIFIED` | Spec | RTL Refinement Link for the Four-Requester Round-Robin Arbiter | [`SilicaMine/Spec/RtlArbiter.lean`](../SilicaMine/Spec/RtlArbiter.lean) | [`rtl-link`](../papers/rtl-link/) | 19 | 0 | `main (SilicaMine/Spec/RtlArbiter.lean)` |
| `VERIFIED` | Spec | Four-State to Two-State RTL Refinement with an X-Free Witness | [`SilicaMine/Spec/XFreeRefinement.lean`](../SilicaMine/Spec/XFreeRefinement.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 9 | 0 | `main (SilicaMine/Spec/XFreeRefinement.lean)` |
| `VERIFIED` | Spec | A Syntactic X-Optimism Checker with a Conservativeness Witness | [`SilicaMine/Spec/XOptimismCheck.lean`](../SilicaMine/Spec/XOptimismCheck.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 23 | 0 | `main (SilicaMine/Spec/XOptimismCheck.lean)` |
| `VERIFIED` | Approx | Sharp l-infinity to l-1 Sensitivity of Softmax with an MXFP8 Interface | [`SilicaMine/Approx/SoftmaxSensitivity.lean`](../SilicaMine/Approx/SoftmaxSensitivity.lean) | [`approx-refinement`](../papers/approx-refinement/) | 25 | 0 | `main (SilicaMine/Approx/SoftmaxSensitivity.lean)` |
| `VERIFIED` | Approx | W-bit Truncated Divider Feasible Region | [`SilicaMine/Approx/WidthDivider.lean`](../SilicaMine/Approx/WidthDivider.lean) | [`approx-refinement`](../papers/approx-refinement/) | 8 | 0 | `main (SilicaMine/Approx/WidthDivider.lean)` |
| `VERIFIED` | Core | Deadline-Indexed Cost Refinement | [`SilicaMine/Core/CostRefinement.lean`](../SilicaMine/Core/CostRefinement.lean) | [`rtl-link`](../papers/rtl-link/) | 2 | 0 | `main (SilicaMine/Core/CostRefinement.lean)` |
| `VERIFIED` | Spec | RTL Write-Transaction Cost: Exact 1+Skew, Sharp WCET, No Constant Shift | [`SilicaMine/Spec/RtlCost.lean`](../SilicaMine/Spec/RtlCost.lean) | [`rtl-link`](../papers/rtl-link/) | 25 | 0 | `main (SilicaMine/Spec/RtlCost.lean)` |
| `VERIFIED` | Spec | Generic RTL Semantics Template | [`SilicaMine/Spec/Rtl.lean`](../SilicaMine/Spec/Rtl.lean) | [`rtl-link`](../papers/rtl-link/) | 3 | 0 | `main (SilicaMine/Spec/Rtl.lean)` |
| `VERIFIED` | Spec | TCB-free MetaM reduction and EDP=1/N=4 regression links for OpenTitan prim_arbiter_ppc | [`SilicaMine/Spec/YosysPrimArbiterPpcEdp1Link.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcEdp1Link.lean) | [`rtl-link`](../papers/rtl-link/) | 7 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcEdp1Link.lean)` |
| `VERIFIED` | Spec | Shared N=8 link aliases and bit-trick predicate equivalences | [`SilicaMine/Spec/YosysPrimArbiterPpcN8Base.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcN8Base.lean) | [`rtl-link`](../papers/rtl-link/) | 2 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcN8Base.lean)` |
| `VERIFIED` | Spec | N=8 top-closed mask step | [`SilicaMine/Spec/YosysPrimArbiterPpcN8MaskLink.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcN8MaskLink.lean) | [`rtl-link`](../papers/rtl-link/) | 1 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcN8MaskLink.lean)` |
| `VERIFIED` | Spec | N=8 grant one-hot-or-zero | [`SilicaMine/Spec/YosysPrimArbiterPpcN8GntLink.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcN8GntLink.lean) | [`rtl-link`](../papers/rtl-link/) | 1 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcN8GntLink.lean)` |
| `VERIFIED` | Spec | N=8 index/grant agreement | [`SilicaMine/Spec/YosysPrimArbiterPpcN8IdxGntLink.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcN8IdxGntLink.lean) | [`rtl-link`](../papers/rtl-link/) | 1 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcN8IdxGntLink.lean)` |
| `VERIFIED` | Spec | N=8 backpressure index lock | [`SilicaMine/Spec/YosysPrimArbiterPpcN8BackpressureLink.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcN8BackpressureLink.lean) | [`rtl-link`](../papers/rtl-link/) | 1 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcN8BackpressureLink.lean)` |
| `VERIFIED` | Spec | N=8 kernel bit-trick helpers for winner one-hot and index/grant agreement | [`SilicaMine/Spec/YosysPrimArbiterPpcN8Helpers.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcN8Helpers.lean) | [`rtl-link`](../papers/rtl-link/) | 2 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcN8Helpers.lean)` |
| `VERIFIED` | Spec | Facade for the TCB-free MetaM reduction and larger-parameter prim_arbiter_ppc links | [`SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean`](../SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean) | [`rtl-link`](../papers/rtl-link/) | 0 | 0 | `main (SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean)` |
| `VERIFIED` | Spec | Kernel-checked bounded response and rank certificate for OpenTitan prim_arbiter_ppc at N=4 | [`SilicaMine/Spec/ArbiterLiveness.lean`](../SilicaMine/Spec/ArbiterLiveness.lean) | [`rtl-link`](../papers/rtl-link/) | 7 | 0 | `main (SilicaMine/Spec/ArbiterLiveness.lean)` |
| `VERIFIED` | Spec | N=8 lift of kernel-checked bounded response for OpenTitan prim_arbiter_ppc | [`SilicaMine/Spec/ArbiterLivenessLarge.lean`](../SilicaMine/Spec/ArbiterLivenessLarge.lean) | [`rtl-link`](../papers/rtl-link/) | 12 | 0 | `main (SilicaMine/Spec/ArbiterLivenessLarge.lean)` |
| `VERIFIED` | Spec | Abstract liveness wrappers and RTL-to-protocol transfer for prim_arbiter_ppc | [`SilicaMine/Spec/ArbiterLivenessAbstract.lean`](../SilicaMine/Spec/ArbiterLivenessAbstract.lean) | [`rtl-link`](../papers/rtl-link/) | 3 | 0 | `main (SilicaMine/Spec/ArbiterLivenessAbstract.lean)` |
| `VERIFIED` | Spec | Generic forall-N prim_arbiter_ppc kernel API (top-closed mask step, disjunctive rank, bounded response, liveness transfer) | [`SilicaMine/Spec/PpcArbiterGeneric.lean`](../SilicaMine/Spec/PpcArbiterGeneric.lean) | [`rtl-link`](../papers/rtl-link/) | 59 | 0 | `main (SilicaMine/Spec/PpcArbiterGeneric.lean)` |
| `VERIFIED` | Spec | Stateful X-taint detector (multi-cycle hold, reset boundary, mux optimism) | [`SilicaMine/Spec/StatefulXDetector.lean`](../SilicaMine/Spec/StatefulXDetector.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 10 | 0 | `main (SilicaMine/Spec/StatefulXDetector.lean)` |
| `VERIFIED` | Spec | Width-generalised stateful X-taint detector (component hold, mux verdict, aggregate taint count) | [`SilicaMine/Spec/StatefulXDetectorWidth.lean`](../SilicaMine/Spec/StatefulXDetectorWidth.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 10 | 0 | `main (SilicaMine/Spec/StatefulXDetectorWidth.lean)` |
| `VERIFIED` | Spec | Generated adapted OpenTitan prim_fifo_async netlist model (Depth=4, Width=8, 59 cells) | [`SilicaMine/Spec/Gen/PrimFifoAsyncD4W8.lean`](../SilicaMine/Spec/Gen/PrimFifoAsyncD4W8.lean) | [`rtl-link`](../papers/rtl-link/) | 0 | 0 | `main (SilicaMine/Spec/Gen/PrimFifoAsyncD4W8.lean)` |
| `VERIFIED` | Spec | Two-clock nondeterministic resolve model and stale-pointer invariant for prim_fifo_async | [`SilicaMine/Spec/PrimFifoAsyncModel.lean`](../SilicaMine/Spec/PrimFifoAsyncModel.lean) | [`rtl-link`](../papers/rtl-link/) | 2 | 0 | `main (SilicaMine/Spec/PrimFifoAsyncModel.lean)` |
| `VERIFIED` | Spec | Kernel-checked CDC safety headline theorems for adapted prim_fifo_async | [`SilicaMine/Spec/CdcFifoAsync.lean`](../SilicaMine/Spec/CdcFifoAsync.lean) | [`rtl-link`](../papers/rtl-link/) | 11 | 0 | `main (SilicaMine/Spec/CdcFifoAsync.lean)` |
| `VERIFIED` | Spec | Stateful X vs timing: sticky-X latency blind spot and unsatisfiable default-repair premise | [`SilicaMine/Spec/XStickyLatency.lean`](../SilicaMine/Spec/XStickyLatency.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 9 | 0 | `main (SilicaMine/Spec/XStickyLatency.lean)` |
| `VERIFIED` | Spec | Async-reset release X: flag/reg separation and forall-input persistence | [`SilicaMine/Spec/XResetSticky.lean`](../SilicaMine/Spec/XResetSticky.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 7 | 0 | `main (SilicaMine/Spec/XResetSticky.lean)` |
| `VERIFIED` | Spec | SRAM/array R-W collision X: sparse target-only taint and persistence | [`SilicaMine/Spec/XSramCollision.lean`](../SilicaMine/Spec/XSramCollision.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 7 | 0 | `main (SilicaMine/Spec/XSramCollision.lean)` |
| `VERIFIED` | Spec | Uninitialised SRAM/array X: per-cell flag, sparse write init, monotone persistence | [`SilicaMine/Spec/XSramUninit.lean`](../SilicaMine/Spec/XSramUninit.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 9 | 0 | `main (SilicaMine/Spec/XSramUninit.lean)` |
| `VERIFIED` | Spec | Power-domain retention X: multi-phase save-off-restore FSM and persistence | [`SilicaMine/Spec/XPowerRetention.lean`](../SilicaMine/Spec/XPowerRetention.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 15 | 0 | `main (SilicaMine/Spec/XPowerRetention.lean)` |
| `VERIFIED` | Spec | Bus arbitration/backpressure X: pending-request and in-flight-grant separation | [`SilicaMine/Spec/XBusArbiter.lean`](../SilicaMine/Spec/XBusArbiter.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 30 | 0 | `main (SilicaMine/Spec/XBusArbiter.lean)` |
| `VERIFIED` | Spec | DFT scan-boundary X: registered scan-enable mode and scan-chain bleed/persistence | [`SilicaMine/Spec/XDftScan.lean`](../SilicaMine/Spec/XDftScan.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 12 | 0 | `main (SilicaMine/Spec/XDftScan.lean)` |
| `VERIFIED` | Spec | Clock-gating/glitch boundary X: ICG latch phases, gated-clock merge and persistence | [`SilicaMine/Spec/XClockGate.lean`](../SilicaMine/Spec/XClockGate.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 15 | 0 | `main (SilicaMine/Spec/XClockGate.lean)` |
| `VERIFIED` | Spec | Reset-synchronizer recovery/removal X: pending/released flags, stage chain and live taint | [`SilicaMine/Spec/XResetSync.lean`](../SilicaMine/Spec/XResetSync.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 33 | 0 | `main (SilicaMine/Spec/XResetSync.lean)` |
| `VERIFIED` | Spec | Scoped Recovery interface and reset-synchronizer clean-release recovery with clause necessity | [`SilicaMine/Spec/ScopedLatencyRefines.lean`](../SilicaMine/Spec/ScopedLatencyRefines.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 29 | 0 | `main (SilicaMine/Spec/ScopedLatencyRefines.lean)` |
| `VERIFIED` | Spec | Scoped SRAM R/W-exclusive and known-write-data recovery with both-clause necessity | [`SilicaMine/Spec/ScopedSramExclusive.lean`](../SilicaMine/Spec/ScopedSramExclusive.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 26 | 0 | `main (SilicaMine/Spec/ScopedSramExclusive.lean)` |
| `VERIFIED` | Spec | Scoped power-retention retained-only and known-din recovery with both-clause necessity | [`SilicaMine/Spec/ScopedPowerRetained.lean`](../SilicaMine/Spec/ScopedPowerRetained.lean) | [`silicon-boundary-x`](../papers/silicon-boundary-x/) | 28 | 0 | `main (SilicaMine/Spec/ScopedPowerRetained.lean)` |
| `VERIFIED` | Spec | Cell-level X-shadow of pinned Yosys skid_buffer images and W=2 control-vs-data taint fan-out | [`SilicaMine/Spec/YosysNetlistXShadow.lean`](../SilicaMine/Spec/YosysNetlistXShadow.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 10 | 0 | `main (SilicaMine/Spec/YosysNetlistXShadow.lean)` |
| `VERIFIED` | Spec | Pinned Yosys prim_fifo_sync (Depth=2, Width=8) X-shadow: reset-less $dff storage preservation and known-state compatibility | [`SilicaMine/Spec/PrimFifoXShadow.lean`](../SilicaMine/Spec/PrimFifoXShadow.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 48 | 0 | `main (SilicaMine/Spec/PrimFifoXShadow.lean)` |
| `VERIFIED` | Spec | Pinned Yosys prim_arbiter_ppc (N=4, EnDataPort=0) mask $adff X-shadow: reset clear, backpressure branches and grant fan-out | [`SilicaMine/Spec/PrimArbiterPpcXShadow.lean`](../SilicaMine/Spec/PrimArbiterPpcXShadow.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 36 | 0 | `main (SilicaMine/Spec/PrimArbiterPpcXShadow.lean)` |
| `VERIFIED` | Spec | Pinned OpenTitan prim_fifo_sync X-shadow write-before-read recovery and X-aware bridge | [`SilicaMine/Spec/PrimFifoXBridge.lean`](../SilicaMine/Spec/PrimFifoXBridge.lean) | [`xfree-semantics`](../papers/xfree-semantics/) | 57 | 0 | `main (SilicaMine/Spec/PrimFifoXBridge.lean)` |
| `VERIFIED` | Spec | OpenTitan prim_fifo_sync Secure=1 external RTL link | [`SilicaMine/Spec/PrimFifoSecure.lean`](../SilicaMine/Spec/PrimFifoSecure.lean) | [`rtl-link`](../papers/rtl-link/) | 9 | 0 | `main (SilicaMine/Spec/PrimFifoSecure.lean)` |
| `VERIFIED` | Core | ModelReduce | [`SilicaMine/Core/ModelReduce.lean`](../SilicaMine/Core/ModelReduce.lean) | - | 0 | 0 | `main (SilicaMine/Core/ModelReduce.lean)` |
| `VERIFIED` | Spec | ArbiterN4 | [`SilicaMine/Spec/Gen/ArbiterN4.lean`](../SilicaMine/Spec/Gen/ArbiterN4.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/ArbiterN4.lean)` |
| `VERIFIED` | Spec | FifoD2 | [`SilicaMine/Spec/Gen/FifoD2.lean`](../SilicaMine/Spec/Gen/FifoD2.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/FifoD2.lean)` |
| `VERIFIED` | Spec | FifoD3 | [`SilicaMine/Spec/Gen/FifoD3.lean`](../SilicaMine/Spec/Gen/FifoD3.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/FifoD3.lean)` |
| `VERIFIED` | Spec | FifoD4 | [`SilicaMine/Spec/Gen/FifoD4.lean`](../SilicaMine/Spec/Gen/FifoD4.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/FifoD4.lean)` |
| `VERIFIED` | Spec | PrimArbiterPpcN4 | [`SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean`](../SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean)` |
| `VERIFIED` | Spec | PrimArbiterPpcN4Edp1Dw8 | [`SilicaMine/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean`](../SilicaMine/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean)` |
| `VERIFIED` | Spec | PrimArbiterPpcN8Edp0 | [`SilicaMine/Spec/Gen/PrimArbiterPpcN8Edp0.lean`](../SilicaMine/Spec/Gen/PrimArbiterPpcN8Edp0.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/PrimArbiterPpcN8Edp0.lean)` |
| `VERIFIED` | Spec | PrimFifoD2 | [`SilicaMine/Spec/Gen/PrimFifoD2.lean`](../SilicaMine/Spec/Gen/PrimFifoD2.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/PrimFifoD2.lean)` |
| `VERIFIED` | Spec | SkidDw1 | [`SilicaMine/Spec/Gen/SkidDw1.lean`](../SilicaMine/Spec/Gen/SkidDw1.lean) | - | 0 | 0 | `main (SilicaMine/Spec/Gen/SkidDw1.lean)` |
| `VERIFIED` | Spec | YosysFifoParam | [`SilicaMine/Spec/YosysFifoParam.lean`](../SilicaMine/Spec/YosysFifoParam.lean) | - | 0 | 0 | `main (SilicaMine/Spec/YosysFifoParam.lean)` |
| `VERIFIED` | Spec | YosysSkidParam | [`SilicaMine/Spec/YosysSkidParam.lean`](../SilicaMine/Spec/YosysSkidParam.lean) | - | 0 | 0 | `main (SilicaMine/Spec/YosysSkidParam.lean)` |

### 確認済み定理一覧

- **SilicaMine.Core.Tactics** (`VERIFIED` @ `main (SilicaMine/Core/Tactics.lean)`)
  - `bool_toNat_false` (L9)
  - `bool_toNat_true` (L12)
  - `bool_toNat_le_one` (L14)
- **SilicaMine.Core.BitVecExt** (`VERIFIED` @ `main (SilicaMine/Core/BitVecExt.lean)`)
  - `lsb_toNat` (L18)
  - `lsb_eq_getLsbD` (L23)
  - `tail_toNat` (L29)
  - `snocLsb_toNat` (L39)
  - `lsb_add_two_tail` (L49)
  - `snocLsb_lsb_tail` (L55)
  - `lsb_snocLsb` (L61)
  - `tail_snocLsb` (L68)
- **SilicaMine.Core.Circuit** (`VERIFIED` @ `main (SilicaMine/Core/Circuit.lean)`)
  - `run_zero` (L21)
  - `run_succ` (L25)
  - `invariant_holds` (L29)
- **SilicaMine.Arithmetic.FullAdder** (`VERIFIED` @ `main (SilicaMine/Arithmetic/FullAdder.lean)`)
  - `halfAdder_spec` (L17)
  - `fullAdder_spec` (L21)
  - `fullAdder_eq_fromHA` (L26)
  - `fullAdder_comm` (L30)
- **SilicaMine.Arithmetic.RippleCarryAdder** (`VERIFIED` @ `main (SilicaMine/Arithmetic/RippleCarryAdder.lean)`)
  - `rca_zero` (L16)
  - `rca_toNat` (L21)
  - `rca_eq_add` (L50)
  - `rca_cout_iff` (L63)
  - `rca_comm` (L70)
- **SilicaMine.Arithmetic.PrefixAdder** (`VERIFIED` @ `main (SilicaMine/Arithmetic/PrefixAdder.lean)`)
  - `prefixOp_assoc` (L38)
  - `prefixOp_id_left` (L46)
  - `prefixOp_id_right` (L50)
  - `prefixOp_gpBit_carry` (L56)
  - `prefixOp_carry_gpBit` (L65)
  - `prefixSum_spec` (L94)
  - `gpOf_cout` (L105)
  - `prefixAdder_eq_rca` (L115)
  - `prefixAdder_toNat` (L122)
  - `prefixAdder_eq_add` (L129)
  - `prefixAdder_cout_iff` (L135)
- **SilicaMine.Arithmetic.Multiplier** (`VERIFIED` @ `main (SilicaMine/Arithmetic/Multiplier.lean)`)
  - `mulAcc_eq` (L34)
  - `mulAcc_lt` (L51)
  - `mulNat_eq` (L61)
  - `mul_toNat` (L67)
  - `mul_eq_mul` (L74)
  - `mul_comm` (L86)
  - `mul_zero` (L91)
  - `mul_one` (L96)
- **SilicaMine.Arithmetic.MulRefinement** (`VERIFIED` @ `main (SilicaMine/Arithmetic/MulRefinement.lean)`)
  - `exactMul_eq_mul` (L22)
  - `mulCircuit_eval_zero` (L37)
  - `mulCircuit_eval_succ` (L43)
  - `truncMul_approxRefines_mul` (L51)
  - `mulCircuit_approxRefines_refl` (L67)
- **SilicaMine.Protocol.ValidReady** (`VERIFIED` @ `main (SilicaMine/Protocol/ValidReady.lean)`)
  - `fire_true_iff` (L17)
- **SilicaMine.Protocol.SkidBuffer** (`VERIFIED` @ `main (SilicaMine/Protocol/SkidBuffer.lean)`)
  - `skid_inv_init` (L100)
  - `skid_inv_step` (L104)
  - `skid_inv_holds` (L125)
  - `skid_reset_safe` (L130)
  - `skidStep_output_stable` (L137)
  - `skid_output_stable` (L152)
  - `skid_step_queue_eq` (L164)
  - `skid_data_integrity` (L191)
  - `skid_bounded_occupancy` (L206)
  - `skidStep_skid_none` (L212)
  - `skid_zero_bubble_streaming` (L225)
- **SilicaMine.Protocol.SyncFifo** (`VERIFIED` @ `main (SilicaMine/Protocol/SyncFifo.lean)`)
  - `fifoCircuit_next` (L83)
  - `fifoStep_length_le` (L92)
  - `fifo_inv_init` (L126)
  - `fifo_inv_step` (L130)
  - `fifo_inv_holds` (L136)
  - `fifo_reset_safe` (L143)
  - `fifoStep_output_stable` (L154)
  - `fifo_output_stable` (L167)
  - `fifo_step_queue_eq` (L190)
  - `fifo_data_integrity` (L217)
  - `fifo_bounded_occupancy` (L228)
  - `fifo_outValid_iff` (L233)
- **SilicaMine.Protocol.RoundRobinArbiter** (`VERIFIED` @ `main (SilicaMine/Protocol/RoundRobinArbiter.lean)`)
  - `scanFrom_some_spec` (L54)
  - `scanFrom_first_le` (L73)
  - `scanFrom_eq_none` (L105)
  - `findGrant_some_of_req` (L141)
  - `findGrant_some_at` (L166)
  - `arbiterCircuit_next` (L208)
  - `arbiterCircuit_out` (L211)
  - `arbRun_ptr` (L214)
  - `ptrRunFrom_lt` (L221)
  - `ptrRunFrom_succ_shift` (L236)
  - `arbEval_succ_grant` (L249)
  - `grantShape_init` (L260)
  - `grantShape_step` (L263)
  - `grantShape_holds` (L268)
  - `arbiter_onehot0` (L273)
  - `arbiter_grant_implies_req` (L295)
  - `arbiter_work_conserving` (L310)
  - `mod_add_mod_left` (L326)
  - `step_mod_eq` (L331)
  - `eventual_grant_from` (L344)
  - `arbiter_starvation_free` (L389)
- **SilicaMine.Protocol.Axi4Lite** (`VERIFIED` @ `main (SilicaMine/Protocol/Axi4Lite.lean)`)
  - `writeMem_same` (L276)
  - `writeMem_other` (L282)
  - `writeMem_allOnes` (L288)
  - `axiStep_inv` (L296)
  - `axi_slave_inv_holds` (L321)
  - `axi_slave_reset_safe` (L328)
  - `axiStep_b_stable` (L338)
  - `axi_slave_b_stable` (L349)
  - `axiStep_r_stable` (L368)
  - `axi_slave_r_stable` (L383)
  - `bvalidNext_eq_true_iff` (L405)
  - `rvalidNext_eq_true_iff` (L413)
  - `axi_slave_no_spurious_b` (L422)
  - `axi_slave_no_spurious_r` (L441)
  - `axiStep_commit_bvalid` (L459)
  - `axi_slave_b_liveness` (L466)
  - `axiStep_read_accept_rvalid` (L492)
  - `axi_slave_r_liveness` (L499)
  - `memNext_of_commit` (L534)
  - `axiStep_writeReq` (L542)
  - `axiStep_readReq` (L568)
  - `axi_slave_write_then_read` (L586)
- **SilicaMine.Protocol.TileLinkUL** (`VERIFIED` @ `main (SilicaMine/Protocol/TileLinkUL.lean)`)
  - `tlPutFullData_ne_get` (L45)
  - `tlPutPartialData_ne_get` (L47)
  - `tlAccessAck_ne_accessAckData` (L49)
  - `writeMemMasked_same` (L152)
  - `writeMemMasked_other` (L158)
  - `writeMemMasked_allOnes` (L164)
  - `tlulStep_commit` (L253)
  - `tlulStep_commit_get` (L264)
  - `tlulStep_commit_put` (L274)
  - `tlulStep_commit_put_mem` (L286)
  - `tlulStep_commit_get_mem` (L299)
  - `tlulStep_d_stable` (L309)
  - `tlul_slave_d_stable` (L327)
  - `tlulStep_inv` (L353)
  - `tlul_slave_inv_holds` (L390)
  - `tlul_slave_reset_safe` (L399)
  - `tlul_slave_opcode_match` (L413)
  - `dvalidNext_eq_true_iff` (L458)
  - `tlul_slave_no_spurious_d` (L467)
  - `tlul_slave_d_liveness` (L489)
  - `writeMask_putFullReq` (L535)
  - `tlulStep_putFull_mem` (L541)
  - `tlulStep_idle` (L552)
  - `tlul_slave_put_then_get` (L563)
- **SilicaMine.Protocol.CdcFifo** (`VERIFIED` @ `main (SilicaMine/Protocol/CdcFifo.lean)`)
  - `testBit_gray` (L53)
  - `testBit_two_mul` (L58)
  - `testBit_two_mul_zero` (L64)
  - `testBit_one_succ` (L69)
  - `two_mul_xor` (L72)
  - `two_mul_add_one_eq_xor` (L83)
  - `shiftRight_two_mul` (L97)
  - `shiftRight_two_mul_add_one` (L101)
  - `even_step` (L106)
  - `odd_step` (L112)
  - `xor_cancel_right` (L123)
  - `gray_even` (L129)
  - `xor_succ_eq_mask` (L135)
  - `xor_swap` (L151)
  - `testBit_two_pow_sub_one` (L159)
  - `mask_xor_mask_succ` (L185)
  - `gray_odd` (L205)
  - `gray_step_oneBit` (L220)
  - `sample_bit_agree` (L233)
  - `gray_inj_on` (L243)
  - `eq_zero_or_two_pow_of_testBit` (L271)
  - `sample_old_or_new` (L291)
  - `grayDecode_gray` (L310)
  - `grayDecode_sample` (L320)
  - `sampled_pointer_conservative` (L332)
  - `time_split` (L358)
  - `getElem` (L415)
  - `pushed_ok_step` (L435)
  - `pops_ok_step` (L451)
  - `bounded_step` (L478)
  - `pushed_ok_run` (L501)
  - `pops_ok_run` (L508)
  - `bounded_run` (L517)
  - `no_underflow` (L529)
  - `no_overflow` (L536)
  - `pops_prefix` (L544)
  - `kth_pop` (L559)
  - `stale_pointer_no_overflow` (L576)
  - `stale_pointer_nonempty` (L582)
- **SilicaMine.Protocol.CdcLatency** (`VERIFIED` @ `main (SilicaMine/Protocol/CdcLatency.lean)`)
  - `pops_len_succ_le` (L104)
  - `pops_len_step` (L115)
  - `pushed_len_step` (L126)
  - `pops_len_succ_of_not_reader` (L137)
  - `pops_len_mono` (L148)
  - `pushed_len_mono` (L156)
  - `pops_len_eq_of_no_reader` (L165)
  - `exists_first_reader` (L188)
  - `service_within_window` (L203)
  - `first_pop_within` (L239)
  - `next_reader_of_writer` (L307)
  - `occ_reader_le` (L317)
  - `occ_reader_zero` (L341)
  - `occ_writer_le` (L361)
  - `occ_le_one_of_gap_two` (L376)
  - `min_succ_le` (L408)
  - `pops_ge_min_accepted` (L421)
  - `pops_advance_while_pending` (L481)
  - `cdc_delay_bound` (L510)
  - `cdc_delay_P2` (L549)
  - `cdc_delay_unbounded` (L595)
  - `pops_length_le_rTime` (L629)
  - `cdc_depth_sizing` (L653)
  - `delay_eq_natFind` (L663)
  - `blockSched_gap` (L672)
  - `cdc_delay_attained_d1_p2` (L690)
  - `cdc_delay_attained_d2_p3` (L703)
  - `no_sync_stage` (L722)
- **SilicaMine.Protocol.I2cArbitration** (`VERIFIED` @ `main (SilicaMine/Protocol/I2cArbitration.lean)`)
  - `if_bool_le_one` (L68)
  - `prefixCode_succ` (L71)
  - `prefixLe_succ_of_lt` (L74)
  - `prefixLe_succ_of_left_false` (L85)
  - `prefixLe_of_succ_prefixLe` (L98)
  - `i2c_active_iff_prefix_le` (L113)
  - `i2c_active_monotone` (L182)
  - `i2c_nonempty_active` (L203)
  - `i2c_kept_matches_wire` (L232)
  - `i2c_wire_eq_survivor` (L254)
  - `i2c_wire_iff_all_survivors_high` (L259)
  - `i2c_wire_eq_prefix_min` (L278)
  - `i2c_active_agree` (L290)
  - `i2c_distinct_loses` (L317)
  - `i2c_unique_survivor` (L327)
  - `le_fin_foldr_max` (L336)
  - `sepBound_spec` (L354)
  - `sepBound_le_total` (L373)
  - `i2c_eventual_unique_survivor` (L390)
  - `fin2_cases` (L429)
  - `i2c_arbitration_witness` (L437)
  - `i2c_wire_high_witness` (L461)
  - `i2c_open_drain_prefix_characterization` (L496)
- **SilicaMine.Protocol.AsyncHandshake** (`VERIFIED` @ `main (SilicaMine/Protocol/AsyncHandshake.lean)`)
  - `hs_step_inv` (L124)
  - `hs_trace_inv` (L144)
  - `hs_init_inv` (L155)
  - `hs_trace_ack_captured` (L160)
  - `hs_step_payload_stable` (L165)
  - `hs_active_trace_sound` (L187)
  - `hs_trace_append` (L196)
  - `hs_step_phase` (L206)
  - `hs_step_deterministic` (L227)
  - `hs_stable_trace_data` (L233)
  - `hs_weakened_setData_guard_breaks_capture_safety` (L244)
  - `hs_ack_endpoint_witness` (L266)
  - `hs_complete_transaction_witness` (L288)
  - `hs_rejects_data_change_during_req` (L309)
  - `hs_inv_iff_reachable` (L321)
  - `hs_bad_state_unreachable` (L416)
  - `hs_empty_trace_witness` (L425)
  - `hs_event_trace_safety_and_guard_adequacy` (L435)
- **SilicaMine.Protocol.Axi4LiteCrossbar** (`VERIFIED` @ `main (SilicaMine/Protocol/Axi4LiteCrossbar.lean)`)
  - `xbar_init_inv` (L117)
  - `xbar_step_inv` (L120)
  - `xbar_run_inv` (L157)
  - `xbar_busy_lock_until_resp` (L164)
  - `xbar_resp_is_completed_owner` (L187)
  - `xbar_nonpreempt_response_to_locked_owner` (L212)
  - `xbar_idle_grant_spec` (L241)
  - `xbar_idle_no_req_stays_idle` (L263)
  - `xbar_response_exactly_one` (L287)
  - `xbar_response_routes_to_owner` (L306)
  - `xbar_witness` (L325)
  - `xbar_routing_owner_lock_and_grant_spec` (L343)
- **SilicaMine.Protocol.Axi4LiteCrossbarLiveness** (`VERIFIED` @ `main (SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean)`)
  - `xbar_mod_offset` (L76)
  - `xbar_mod_sub_eq` (L93)
  - `xbar_busy_aux` (L118)
  - `xbar_busy_eventually_response` (L155)
  - `xbar_owner_step_invariant` (L169)
  - `xbar_busy_first_resp_aux` (L190)
  - `xbar_busy_first_resp` (L266)
  - `xbar_busy_owner_eventually_served` (L278)
  - `xbar_eventually_served_idle_aux` (L294)
  - `xbar_persistent_eventually_served` (L388)
  - `xbar_fair_witness_is_fair` (L413)
  - `xbar_fair_witness_serves_both` (L428)
  - `xbar_unfair_not_fair` (L443)
  - `xbar_step_resp_false_of_slaveResp_false` (L451)
  - `xbar_unfair_resp_false` (L461)
  - `xbar_unfair_slave_no_mresp0` (L473)
- **SilicaMine.Approx.UniformQuant** (`VERIFIED` @ `main (SilicaMine/Approx/UniformQuant.lean)`)
  - `roundToInt_error` (L32)
  - `roundToInt_mem` (L43)
  - `uniform_quant_error_bound` (L63)
  - `clampCode_eq_self` (L104)
  - `clampCode_roundToInt_eq_self` (L110)
  - `dequantize_quantizeCode` (L131)
  - `quantizeSigned_error_bound` (L154)
  - `int4_quant_error_bound` (L162)
  - `int8_quant_error_bound` (L172)
  - `quant_dot_product_error_bound` (L191)
- **SilicaMine.Approx.FP8** (`VERIFIED` @ `main (SilicaMine/Approx/FP8.lean)`)
  - `fp8Neg_toNat` (L63)
  - `fp8Neg_mod128` (L71)
  - `fp8Exp_neg` (L87)
  - `fp8Mant_neg` (L91)
  - `fp8Mag_neg` (L99)
  - `fp8Sign_neg` (L103)
  - `fp8_neg_real` (L123)
  - `fp8ToReal_ofExpMant` (L130)
  - `fp8_e4m3_round_error_bound` (L166)
- **SilicaMine.Approx.FP8Bridge** (`VERIFIED` @ `main (SilicaMine/Approx/FP8Bridge.lean)`)
  - `fp8IsNaN_iff` (L80)
  - `fp8IsNaN_eq_model_isNaN` (L88)
  - `expWidth_e4m3` (L96)
  - `fracWidth_e4m3` (L98)
  - `exponentBias_e4m3` (L100)
  - `pow2_fracWidth_e4m3` (L102)
  - `model_ofNatBits_eq` (L106)
  - `model_expField_eq` (L115)
  - `model_fracField_eq` (L122)
  - `model_signBit_eq` (L129)
  - `ofFields_eq_ofNatBits` (L137)
  - `fp8Exp_lt_sixteen` (L145)
  - `fp8Mant_lt_eight` (L150)
  - `model_isFinite_of_nonNan` (L156)
  - `sign_ite_eq` (L167)
  - `minSubnormal_eq` (L176)
  - `fp8Mag_of_ne` (L178)
  - `fp8Mag_of_eq_zero` (L183)
  - `normal_arith` (L190)
  - `normal_arith'` (L201)
  - `toReal_ofFields_zero` (L215)
  - `fp8ToReal_eq_toReal_of_nonNan` (L227)
  - `fp8Mant_le_six_of_nonNan` (L257)
  - `abs_fp8ToReal_eq_mag` (L270)
  - `abs_fp8ToReal_le_448` (L287)
  - `fp8ToReal_nanCode_pos` (L323)
  - `fp8ToReal_nanCode_neg` (L330)
  - `fp8ToReal_maxFinite` (L335)
  - `abs_fp8ToReal_le_448_sharp` (L342)
  - `model_toReal_nanCode_pos` (L349)
  - `model_toReal_nanCode_neg` (L356)
  - `bridge_fails_on_nanCode` (L364)
- **SilicaMine.Approx.ApproxMul** (`VERIFIED` @ `main (SilicaMine/Approx/ApproxMul.lean)`)
  - `approxMulNat_error` (L39)
  - `approxMulNat_le` (L113)
  - `exactMul_toNat` (L126)
  - `approxMul_toNat` (L138)
  - `approxMul_error_bound` (L158)
- **SilicaMine.Approx.MXFP8** (`VERIFIED` @ `main (SilicaMine/Approx/MXFP8.lean)`)
  - `e8m0ToReal_pos` (L45)
  - `e8m0ToReal_mul` (L51)
  - `e8m0ToReal_div` (L59)
  - `mxBlockDot_eq_factored` (L100)
  - `mx_block_quant_error_bound` (L122)
  - `mx_block_dot_error_bound` (L165)
  - `mx_multi_block_dot_error_bound` (L256)
  - `mxStep_mono` (L298)
  - `mx_outlier_scale_coupling` (L316)
  - `mx_outlier_scale_coupling_exp` (L325)
- **SilicaMine.Approx.SystolicArray** (`VERIFIED` @ `main (SilicaMine/Approx/SystolicArray.lean)`)
  - `beatFire_mk` (L53)
  - `quantizeBeat_valid` (L62)
  - `quantizeBeat_ready` (L66)
  - `quantizeBeat_x` (L70)
  - `quantizeBeat_fire` (L74)
  - `pe_approx_step_error` (L110)
  - `pe_approx_step_zero_error` (L119)
  - `pe_stall_invariance` (L127)
  - `exact_pe_run_state` (L137)
  - `exact_pe_run_acc` (L151)
  - `approx_pe_run_state` (L159)
  - `approx_pe_run_acc` (L182)
  - `approx_pe_run_error_bound` (L194)
  - `exact_chain_run_component` (L283)
  - `quantized_chain_run_component` (L295)
  - `approx_chain_run_component` (L313)
  - `exact_chain_run_acc` (L332)
  - `quantized_chain_run_acc` (L341)
  - `approx_chain_run_acc` (L355)
  - `systolic_stall_invariance` (L376)
  - `abs_activeSum_le` (L397)
  - `chain_component_error_decomposition` (L456)
  - `systolic_chain_error_decomposition` (L481)
  - `systolic_chain_error_bound` (L590)
  - `systolic_array_error_tight` (L672)
- **SilicaMine.Approx.MXFP8Systolic** (`VERIFIED` @ `main (SilicaMine/Approx/MXFP8Systolic.lean)`)
  - `mxFire_mk` (L103)
  - `peStepErr_nonneg` (L146)
  - `stepErr_nonneg` (L162)
  - `mxfp8_beat_dot_error` (L243)
  - `mxfp8_pe_beat_error` (L263)
  - `mxfp8_pe_beat_error_uniform` (L303)
  - `mxfp8_systolic_stall_invariance` (L342)
  - `mxfp8_systolic_step_error` (L359)
  - `mxBeatError_abs_le` (L393)
  - `mx_component_error_succ` (L420)
  - `mx_component_error_eq_sum` (L437)
  - `mxActiveCount_spec` (L451)
  - `mxfp8_systolic_accum_error` (L465)
  - `mx_stage_component_error_bound` (L526)
  - `mxfp8_systolic_stage_error` (L555)
  - `mxfp8_systolic_stage_approxRefines` (L588)
  - `mxfp8_systolic_leaky_approxRefines` (L610)
  - `mxfp8_systolic_outlier_impact` (L641)
  - `mxfp8_systolic_outlier_impact_mono` (L661)
- **SilicaMine.Approx.SaturatingAccum** (`VERIFIED` @ `main (SilicaMine/Approx/SaturatingAccum.lean)`)
  - `satClamp_bounded` (L78)
  - `satClamp_eq_self` (L85)
  - `satClamp_lipschitz_aux` (L91)
  - `satClamp_lipschitz` (L97)
  - `satClamp_overflow_penalty` (L107)
  - `satBeatFire_mk` (L162)
  - `satAccRun_zero` (L229)
  - `exactAccRun_zero` (L232)
  - `rawAccRun_zero` (L235)
  - `satAccRun_succ` (L237)
  - `exactAccRun_succ` (L245)
  - `rawAccRun_succ` (L252)
  - `activeFires_zero` (L260)
  - `overflowPenalty_zero` (L264)
  - `activeFires_succ` (L269)
  - `overflowPenalty_succ` (L276)
  - `satAcc_stall_invariance` (L287)
  - `satAcc_run_stall` (L294)
  - `rawAccRun_abs_le` (L305)
  - `activeFires_nonneg` (L338)
  - `activeFires_mono` (L345)
  - `rawAccRun_abs_le_fires` (L354)
  - `satAcc_no_overflow` (L384)
  - `satAcc_error_step` (L426)
  - `satAcc_error_bound` (L443)
  - `satAcc_error_tight` (L469)
  - `frac_nonneg` (L502)
  - `frac_lt_one` (L507)
  - `stochastic_round_unbiased` (L527)
  - `stochastic_round_variance_eq` (L536)
  - `stochastic_round_variance_bound` (L547)
  - `piExpect_congr` (L565)
  - `piExpect_shift` (L576)
  - `piExpect_head` (L587)
  - `piExpect_sum_eval` (L606)
  - `stochastic_round_sum_unbiased` (L628)
- **SilicaMine.Approx.MXScale** (`VERIFIED` @ `main (SilicaMine/Approx/MXScale.lean)`)
  - `ceilScale_spec` (L74)
  - `ceilScale_no_saturation` (L109)
  - `ceilScale_step_lt_two` (L137)
  - `subnormalQuantize_error` (L157)
  - `scale_policy_separation` (L180)
  - `ceilScale_dot_budget_lt_two` (L207)
- **SilicaMine.Approx.MXScaleGap** (`VERIFIED` @ `main (SilicaMine/Approx/MXScaleGap.lean)`)
  - `roundToInt_eq_zero_of_mem` (L35)
  - `roundToInt_eq_one_of_mem` (L43)
  - `error_ratio_unbounded` (L66)
  - `error_ratio_exceeds_two` (L179)
- **SilicaMine.Approx.SparseMask** (`VERIFIED` @ `main (SilicaMine/Approx/SparseMask.lean)`)
  - `top2_mask_optimal` (L64)
  - `top2_attained` (L76)
  - `top2_kept_le` (L84)
  - `exchange_strict` (L98)
  - `top2_mask_optimal_iff` (L111)
  - `top2_error_le_two_thirdsq` (L153)
  - `argmin_not_unique` (L161)
  - `roundToInt_asym` (L168)
  - `tiebreak_matters` (L178)
- **SilicaMine.Approx.SatTree** (`VERIFIED` @ `main (SilicaMine/Approx/SatTree.lean)`)
  - `abs_clamp_le_abs_of_mem` (L81)
  - `evalSat_mem` (L117)
  - `satTree_error_le_penalty` (L125)
  - `final_clamp_optimal` (L152)
  - `distributed_strictly_worse` (L159)
  - `evalExact_fullTree` (L166)
  - `evalSat_fullTree_one` (L175)
  - `penalty_fullTree_one` (L184)
  - `penalty_tight_fullTree` (L194)
- **SilicaMine.Core.ApproxRefinement** (`VERIFIED` @ `main (SilicaMine/Core/ApproxRefinement.lean)`)
  - `par_run` (L70)
  - `par_eval` (L81)
  - `seq_run` (L89)
  - `seq_eval` (L101)
  - `mapOut_run` (L109)
  - `mapOut_eval` (L119)
  - `approxRefines_refl` (L141)
  - `approxRefines_symm` (L147)
  - `approxRefines_trans` (L156)
  - `approxRefines_mono` (L176)
  - `approxRefines_par_max` (L186)
  - `approxRefines_par_add` (L208)
  - `approxRefines_seq_lipschitz` (L238)
  - `accumCircuit_run` (L280)
  - `accumCircuit_eval_eq` (L289)
  - `accumCircuit_error` (L294)
  - `approxRefines_accum_linear` (L312)
  - `leakyFeedback_run_geometric` (L333)
  - `leakyFeedback_run_uniform` (L381)
  - `approxRefines_feedback_contraction` (L399)
  - `truncMul_pointwise_error` (L437)
  - `truncMulCircuit_eval_zero` (L462)
  - `truncMulCircuit_eval_succ` (L468)
  - `exactMulCircuit_eval_zero` (L476)
  - `exactMulCircuit_eval_succ` (L482)
  - `truncMul_approxRefines` (L491)
- **SilicaMine.Core.LatencyRefinement** (`VERIFIED` @ `main (SilicaMine/Core/LatencyRefinement.lean)`)
  - `latencyRefines_mono` (L60)
  - `latencyRefines_weaken` (L70)
  - `register_eval_zero` (L96)
  - `register_eval_succ` (L100)
  - `latencyRefines_register` (L105)
  - `latencyRefines_seq` (L122)
  - `mapApprox_latency` (L163)
  - `pipeApprox_latency` (L194)
- **SilicaMine.Spec.BVDecideBridge** (`VERIFIED` @ `main (SilicaMine/Spec/BVDecideBridge.lean)`)
  - `tail_eq_extractLsb'` (L63)
  - `snocLsb_eq_append` (L77)
  - `bv_decide_add_comm_16` (L90)
  - `bv_decide_add_assoc_16` (L94)
  - `bv_decide_add_comm_32` (L99)
  - `bv_decide_add_assoc_32` (L103)
  - `bv_decide_mul_double_16` (L108)
  - `bv_decide_mul_double_32` (L112)
  - `bv_decide_trunc_mask_8` (L117)
  - `rca_bv_decide_4` (L134)
  - `rca_bv_decide_8` (L140)
  - `rca_bv_decide_16` (L148)
  - `rca_bv_decide_32` (L154)
  - `prefixAdder_bv_decide_4` (L166)
  - `prefixAdder_bv_decide_8` (L173)
  - `prefixAdder_bv_decide_16` (L180)
  - `prefixAdder_bv_decide_32` (L187)
  - `rca_at_16_via_induction` (L204)
  - `prefixAdder_eq_rca_at_16_via_induction` (L209)
  - `prefixAdder_at_16_via_induction` (L214)
- **SilicaMine.Spec.ClosureSoundness** (`VERIFIED` @ `main (SilicaMine/Spec/ClosureSoundness.lean)`)
  - `costRefines_reveals_mutant` (L85)
  - `bugClass_revealed_not_refines` (L105)
  - `survivor_iff_no_witness` (L118)
  - `closureClass` (L148)
  - `latencyRefines_reveals_mutant` (L164)
  - `constOneCircuit_run` (L195)
  - `constOneCircuit_eval` (L204)
  - `stepToOneCircuit_eval` (L215)
  - `closureSound_revealed_nonvacuous` (L235)
  - `closureSound_window_ambiguous_counterexample` (L258)
- **SilicaMine.Spec.OnfiTiming** (`VERIFIED` @ `main (SilicaMine/Spec/OnfiTiming.lean)`)
  - `readSequence_codes` (L79)
  - `programSequence_codes` (L81)
  - `eraseSequence_codes` (L83)
  - `pollWait_ge` (L128)
  - `pollWait_lt` (L138)
  - `pollWait_le` (L145)
  - `pollWait_dvd` (L151)
  - `pollWait_zero` (L155)
  - `pollWait_mono` (L163)
  - `pollWait_least` (L173)
  - `timer_covers` (L194)
  - `not_premature_iff` (L201)
  - `timeout_safe` (L214)
  - `timeout_bounded` (L220)
  - `read_poll_wcet` (L233)
  - `read_timer_wcet` (L242)
  - `erase_poll_wcet` (L248)
  - `program_poll_wcet` (L257)
  - `programLoop_eq` (L278)
  - `program_retry_wcet` (L288)
  - `readBound_mono_tR` (L301)
  - `programBound_mono_tPROG` (L311)
- **SilicaMine.Approx.AnytimeRefinement** (`VERIFIED` @ `main (SilicaMine/Approx/AnytimeRefinement.lean)`)
  - `deadlineRefines_mono` (L57)
  - `deadlineRefines_weaken` (L66)
  - `deadlineRefines_seq` (L81)
  - `iterate_error` (L118)
  - `residual_error` (L137)
  - `runResidual_snd_le` (L180)
  - `runResidual_error` (L193)
  - `earlyExit_deadline` (L231)
  - `affine_contraction` (L247)
  - `affine_fixedPoint` (L255)
- **SilicaMine.Approx.StochasticDeadline** (`VERIFIED` @ `main (SilicaMine/Approx/StochasticDeadline.lean)`)
  - `latency_le` (L71)
  - `sr_deadline_latency` (L80)
  - `abs_tail` (L88)
  - `mean_subgaussian` (L134)
  - `sr_deadline_mean_tail` (L166)
  - `sr_deadline_contract` (L184)
  - `srRadius_antitone` (L201)
  - `srRadius_le_of` (L222)
  - `sr_deadline_epsilon` (L233)
  - `sr_deadline_of_tail` (L252)
- **SilicaMine.Approx.DeadlinePolicy** (`VERIFIED` @ `main (SilicaMine/Approx/DeadlinePolicy.lean)`)
  - `maskConst_eq` (L74)
  - `maskConst_pos` (L80)
  - `two_coord` (L90)
  - `mask_score_le` (L119)
  - `mask_score_sharp` (L144)
  - `e2e_l1_le` (L165)
  - `log_bridge` (L180)
  - `crossover` (L189)
  - `crossover_lt` (L245)
  - `policy_crossover_iff` (L308)
  - `policy_crossover_lt` (L336)
  - `rounds24_latency` (L366)
  - `deadline_policy_iff` (L381)
  - `roundsByDeadline_witness` (L389)
  - `log_witness` (L396)
  - `eta_lt_one` (L403)
  - `scoreRadius_witness` (L415)
  - `sparse_witness` (L426)
  - `dense_witness` (L438)
- **SilicaMine.Spec.RtlSkid** (`VERIFIED` @ `main (SilicaMine/Spec/RtlSkid.lean)`)
  - `rtlSkid_one_step` (L87)
  - `rtlSkid_out_eq` (L94)
  - `rtlSkidAbs_init` (L106)
  - `rtlSkid_trace` (L112)
  - `rtlSkid_inv` (L122)
  - `skid_latency_one` (L129)
  - `rtlSkid_output` (L143)
  - `rtlSkid_latency_one` (L151)
  - `rtlInStepList_eq` (L171)
  - `rtlOutStepList_eq` (L176)
  - `rtlAcceptedTrace_eq` (L192)
  - `rtlEmittedTrace_eq` (L200)
  - `rtlSkid_output_stable` (L210)
  - `rtlSkid_data_integrity` (L224)
  - `rtlSkid_bounded_occupancy` (L232)
- **SilicaMine.Spec.YosysSkid** (`VERIFIED` @ `main (SilicaMine/Spec/YosysSkid.lean)`)
  - `yosysSkid_step` (L69)
  - `yosysSkid_reset` (L79)
  - `yosysSkid_init` (L87)
  - `yosysSkid_out` (L91)
  - `yosysSkid_one_step` (L98)
  - `yosysSkid_run` (L105)
  - `yosysSkid_trace` (L116)
  - `yosysSkid_inv` (L124)
  - `yosysSkid_output` (L131)
  - `yosysSkid_inStepList_eq` (L138)
  - `yosysSkid_outStepList_eq` (L146)
  - `yosysSkid_output_stable` (L164)
  - `yosysSkid_data_integrity` (L177)
  - `yosysSkid_bounded_occupancy` (L197)
- **SilicaMine.Spec.YosysSkidParamLink** (`VERIFIED` @ `main (SilicaMine/Spec/YosysSkidParamLink.lean)`)
  - `yosysSkidParam_step` (L80)
  - `yosysSkidParam_reset` (L91)
  - `yosysSkidParam_init` (L103)
  - `yosysSkidParam_out` (L110)
  - `yosysSkidParam_one_step` (L117)
  - `yosysSkidParam_run` (L126)
  - `yosysSkidParam_trace` (L136)
  - `yosysSkidParam_inv` (L145)
  - `yosysSkidParam_output` (L152)
  - `yosysSkidParam_inStepList_eq` (L159)
  - `yosysSkidParam_outStepList_eq` (L167)
  - `yosysSkidParam_output_stable` (L188)
  - `yosysSkidParam_data_integrity` (L202)
  - `yosysSkidParam_bounded_occupancy` (L223)
- **SilicaMine.Spec.YosysFifoParamLink** (`VERIFIED` @ `main (SilicaMine/Spec/YosysFifoParamLink.lean)`)
  - `yosysFifoParam_step` (L90)
  - `yosysFifoParam_reset` (L105)
  - `yosysFifoParam_init` (L114)
  - `yosysFifoParam_out` (L121)
  - `yosysFifoParam_run` (L130)
  - `yosysFifoParam_trace` (L143)
  - `yosysFifoParam_one_step` (L152)
  - `yosysFifoParam_inv` (L159)
  - `yosysFifoParam_output` (L166)
  - `yosysFifoParam_inStep_eq` (L172)
  - `yosysFifoParam_outStep_eq` (L178)
  - `yosysFifoParam_step_queue_eq` (L186)
  - `yosysFifoParam_output_stable` (L195)
  - `yosysFifoParam_data_integrity` (L216)
  - `yosysFifoParam_bounded_occupancy` (L225)
- **SilicaMine.Spec.YosysPrimFifo** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimFifo.lean)`)
  - `primFifo_one_step` (L109)
  - `Inv_toRtlInv` (L123)
  - `primFifo_abs_step` (L144)
  - `primFifoInv_post` (L152)
  - `primFifoInv_step` (L156)
  - `primFifoInv_run` (L168)
  - `primFifo_reset` (L176)
  - `primFifo_warmup` (L182)
  - `primFifo_init` (L188)
  - `primFifo_out` (L192)
  - `primFifo_run` (L203)
  - `primFifo_trace` (L214)
  - `primFifo_inv` (L222)
  - `primFifo_output` (L229)
  - `primFifo_inStep_eq` (L235)
  - `primFifo_outStep_eq` (L241)
  - `primFifo_step_queue_eq` (L247)
  - `primFifo_data_integrity` (L256)
  - `primFifo_bounded_occupancy` (L264)
  - `primFifo_output_stable` (L270)
- **SilicaMine.Spec.PrimFifoObservables** (`VERIFIED` @ `main (SilicaMine/Spec/PrimFifoObservables.lean)`)
  - `primFifo_full_o_iff_count_eq_two` (L35)
  - `primFifo_depth_o_eq_count` (L53)
  - `primFifo_full_o_iff_abstract_full` (L58)
- **SilicaMine.Spec.YosysArbiter** (`VERIFIED` @ `main (SilicaMine/Spec/YosysArbiter.lean)`)
  - `shiftx_in_range` (L115)
  - `reqWord_getLsbD` (L119)
  - `rtlArbiterStep_req_congr` (L125)
  - `gStep_state` (L147)
  - `genArb_step` (L154)
  - `genArb_reset` (L165)
  - `genArb_init` (L170)
  - `genArb_out` (L174)
  - `genArb_trace` (L188)
  - `genArb_onehot0` (L203)
  - `genArb_grant_implies_req` (L212)
  - `genArb_work_conserving` (L220)
  - `genArb_starvation_free` (L230)
- **SilicaMine.Spec.YosysPrimArbiterPpc** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpc.lean)`)
  - `primArbiterPpc_first` (L99)
  - `primArbiterPpc_mask_top_step` (L109)
  - `primArbiterPpc_gnt_onehot0` (L115)
  - `primArbiterPpc_backpressure_lock` (L121)
  - `primArbiterPpc_idx_gnt_agree` (L127)
  - `primArbiterPpc_reset` (L132)
  - `primArbiterPpc_mask_wrap_killed` (L139)
- **SilicaMine.Spec.FifoDepthLink** (`VERIFIED` @ `main (SilicaMine/Spec/FifoDepthLink.lean)`)
  - `fifoD2_step_aux` (L132)
  - `fifoD2_out_aux` (L139)
  - `fifoD2_step` (L146)
  - `fifoD2_init` (L153)
  - `fifoD2_reset` (L157)
  - `fifoD2_out` (L165)
  - `fifoD3_step_aux` (L172)
  - `fifoD3_out_aux` (L180)
  - `fifoD3_step` (L189)
  - `fifoD3_init` (L197)
  - `fifoD3_reset` (L201)
  - `fifoD3_out` (L208)
  - `fifoD4_step_aux` (L215)
  - `fifoD4_out_aux` (L222)
  - `fifoD4_step` (L231)
  - `fifoD4_init` (L238)
  - `fifoD4_reset` (L242)
  - `fifoD4_out` (L250)
- **SilicaMine.Spec.FifoDepthSchema** (`VERIFIED` @ `main (SilicaMine/Spec/FifoDepthSchema.lean)`)
  - `clog_two_pow` (L98)
  - `ptrW_eq_of_pow2` (L102)
  - `cntW_pos` (L109)
  - `toNat_one_of_pos` (L122)
  - `ptrWrap_toNat` (L131)
  - `count_add_toNat` (L158)
  - `count_sub_toNat` (L168)
  - `ptr_ite_toNat` (L182)
  - `count_ite_toNat` (L190)
  - `fifoSchema_step_pow2` (L212)
  - `fifoSchema_step_fails_d3` (L250)
- **SilicaMine.Spec.RtlSyncFifo** (`VERIFIED` @ `main (SilicaMine/Spec/RtlSyncFifo.lean)`)
  - `fifoDepth_pos` (L54)
  - `rtlFifo_wrap_eq` (L152)
  - `rtlFifo_wrap_lt` (L161)
  - `rtlFifo_ptrW_spec` (L168)
  - `rtlFifo_countW_spec` (L177)
  - `rtlFifo_inv_init` (L185)
  - `rtlFifoAbs_init` (L189)
  - `rtlFifoAbs_length` (L195)
  - `rtlFifoAbs_get` (L199)
  - `rtlFifoWrap_eq_of_lt` (L205)
  - `rtlFifoWrap_lt_of_lt` (L210)
  - `rtlFifoAbs_inj` (L215)
  - `rtlFifoCell_ne_tail` (L224)
  - `rtlFifoMem_update_ne` (L234)
  - `rtlFifoAbs_tail` (L252)
  - `rtlFifoAbs_snoc` (L271)
  - `rtlFifoAbs_both` (L315)
  - `rtlFifo_push_eq` (L377)
  - `rtlFifo_pop_eq` (L381)
  - `rtlFifo_inv_step` (L387)
  - `rtlFifo_one_step` (L439)
  - `rtlFifo_inv_holds` (L490)
  - `rtlFifo_trace` (L495)
  - `rtlFifoAbs_head` (L507)
  - `rtlFifo_out_eq` (L518)
  - `rtlFifo_obs_eq` (L525)
  - `rtlFifo_reset_safe` (L534)
  - `rtlFifo_outValid_iff` (L541)
  - `rtlFifo_bounded_occupancy` (L546)
  - `rtlFifoInStep_eq` (L563)
  - `rtlFifoOutStep_eq` (L567)
  - `rtlFifo_step_queue_eq` (L571)
  - `rtlFifoAcceptedTrace_eq` (L592)
  - `rtlFifoEmittedTrace_eq` (L603)
  - `rtlFifoStep_output_stable` (L616)
  - `rtlFifo_output_stable` (L645)
  - `rtlFifo_data_integrity` (L656)
- **SilicaMine.Spec.RtlArbiter** (`VERIFIED` @ `main (SilicaMine/Spec/RtlArbiter.lean)`)
  - `rtlArbiterScan_eq` (L119)
  - `findGrant_lt` (L123)
  - `rtlArbiterGrant_none` (L131)
  - `rtlArbiterGrant_onehot` (L137)
  - `grantFun_abs_eq` (L152)
  - `rtlArbiterAbs_init` (L164)
  - `rtlArbiter_one_step` (L179)
  - `rtlArbiter_trace` (L194)
  - `rtlArbiter_out_eq` (L205)
  - `rtlArbiter_output` (L210)
  - `rtlArbiterInv_init` (L218)
  - `rtlArbiterInv_step` (L222)
  - `rtlArbiterInv_holds` (L236)
  - `rtlArbiterInv_iff_grantShape` (L243)
  - `rtlArbiter_inv` (L296)
  - `rtlArbiter_onehot0` (L306)
  - `rtlArbiter_grant_implies_req` (L316)
  - `rtlArbiter_work_conserving` (L324)
  - `rtlArbiter_starvation_free` (L334)
- **SilicaMine.Spec.XFreeRefinement** (`VERIFIED` @ `main (SilicaMine/Spec/XFreeRefinement.lean)`)
  - `alpha_eq_some_iff` (L137)
  - `eq_of_alpha_eq_some` (L142)
  - `alpha_eval4` (L149)
  - `rtlSkidAbs4_eq_some` (L279)
  - `SkidInput4.to2_eq_some` (L294)
  - `rtlSkidAbs4_init` (L305)
  - `rtlSkid_xfree_step` (L314)
  - `rtlSkid_xfree_trace` (L345)
  - `rtlSkid_xfree_necessary` (L380)
- **SilicaMine.Spec.XOptimismCheck** (`VERIFIED` @ `main (SilicaMine/Spec/XOptimismCheck.lean)`)
  - `sound` (L71)
  - `join_left` (L86)
  - `join_right` (L106)
  - `andA_sound` (L177)
  - `orA_sound` (L210)
  - `notA_sound` (L243)
  - `muxTop_left` (L254)
  - `muxTop_right` (L270)
  - `muxTop_same` (L286)
  - `muxTop_eq_top` (L303)
  - `mux4_same` (L322)
  - `muxA_sound` (L325)
  - `eq_iff` (L378)
  - `absE_sound` (L419)
  - `taint_sound` (L437)
  - `taint_conservative` (L457)
  - `allExprs_length` (L549)
  - `acceptedExprs_length` (L552)
  - `conservativeExprs_length` (L555)
  - `unsoundExprs_length` (L558)
  - `rejectedExprs_length` (L561)
  - `rejectedUnsafeExprs_length` (L564)
  - `classification_counts` (L570)
- **SilicaMine.Approx.SoftmaxSensitivity** (`VERIFIED` @ `main (SilicaMine/Approx/SoftmaxSensitivity.lean)`)
  - `softmax_pos` (L58)
  - `softmax_nonneg` (L63)
  - `softmax_sum_one` (L65)
  - `linfNorm_nonneg` (L73)
  - `abs_le_linfNorm` (L79)
  - `linfNorm_le` (L84)
  - `sum_exp_pos` (L89)
  - `lseOn_lipschitz` (L95)
  - `sigmoid_lipschitz` (L132)
  - `subset_sum_softmax_eq_sigmoid` (L156)
  - `l1_eq_two_mul_posPart` (L183)
  - `subset_mass_diff_le` (L227)
  - `softmax_l1_lipschitz` (L279)
  - `softmax_l1_lipschitz_ball` (L302)
  - `attention_weights_l1_le_mxfp8` (L306)
  - `linfNorm_dOf` (L328)
  - `softmax_pair_zero` (L336)
  - `softmax_pair_one` (L346)
  - `softmax_xOf_zero` (L357)
  - `softmax_xOf_one` (L362)
  - `softmax_xOfd_zero` (L367)
  - `softmax_xOfd_one` (L375)
  - `softmax_l1_pair` (L384)
  - `softmax_l1_ratio_tendsto` (L401)
  - `softmax_l1_bound_is_sharp` (L423)
- **SilicaMine.Approx.WidthDivider** (`VERIFIED` @ `main (SilicaMine/Approx/WidthDivider.lean)`)
  - `width_div_error_eq` (L51)
  - `width_div_feasible` (L85)
  - `width_div_sharp` (L106)
  - `width_div_error_le_ratio` (L143)
  - `width_div_error_le_one` (L168)
  - `width_div_worst_eq_zero` (L180)
  - `width_div_worst` (L188)
  - `width_div_rel` (L195)
- **SilicaMine.Core.CostRefinement** (`VERIFIED` @ `main (SilicaMine/Core/CostRefinement.lean)`)
  - `costRefines_mono` (L45)
  - `costRefines_of_latencyRefines` (L57)
- **SilicaMine.Spec.RtlCost** (`VERIFIED` @ `main (SilicaMine/Spec/RtlCost.lean)`)
  - `bObs_eq_one_iff` (L53)
  - `bObs_eq_zero_iff` (L58)
  - `awFirstStream_aw_valid` (L86)
  - `awFirstStream_w_valid` (L90)
  - `awFirstStream_bready` (L94)
  - `awFirstStream_ar_valid` (L98)
  - `awFirstStream_rready` (L102)
  - `decide_true_of` (L113)
  - `decide_false_of` (L116)
  - `awv_true` (L120)
  - `awv_false` (L126)
  - `wv_true` (L132)
  - `wv_false` (L138)
  - `step_quiet` (L150)
  - `step_aw_only` (L169)
  - `commit_of_both` (L188)
  - `commit_of_captured` (L198)
  - `step_commit` (L206)
  - `step_drain` (L219)
  - `flags` (L244)
  - `axi_write_cost_eq` (L416)
  - `axi_write_wcet` (L429)
  - `axi_write_cost_two_attained` (L439)
  - `axi_write_costRefines` (L455)
  - `axi_write_no_const_latency` (L475)
- **SilicaMine.Spec.Rtl** (`VERIFIED` @ `main (SilicaMine/Spec/Rtl.lean)`)
  - `run_zero` (L49)
  - `run_succ` (L51)
  - `inv_holds` (L60)
- **SilicaMine.Spec.YosysPrimArbiterPpcEdp1Link** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcEdp1Link.lean)`)
  - `maskTopInv4_iff_bv` (L72)
  - `onehot0_4_iff_bv` (L76)
  - `primArbiterPpcData_eq` (L81)
  - `primArbiterPpcMaskTopStepEdp1` (L90)
  - `primArbiterPpcGntOnehot0Edp1` (L99)
  - `primArbiterPpcIdxGntAgreeEdp1` (L109)
  - `primArbiterPpcBackpressureLockEdp1` (L118)
- **SilicaMine.Spec.YosysPrimArbiterPpcN8Base** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcN8Base.lean)`)
  - `maskTopInv8_iff_bv` (L59)
  - `onehot0_8_iff_bv` (L63)
- **SilicaMine.Spec.YosysPrimArbiterPpcN8MaskLink** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcN8MaskLink.lean)`)
  - `primArbiterPpcN8MaskTopStep` (L14)
- **SilicaMine.Spec.YosysPrimArbiterPpcN8GntLink** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcN8GntLink.lean)`)
  - `primArbiterPpcN8GntOnehot0` (L20)
- **SilicaMine.Spec.YosysPrimArbiterPpcN8IdxGntLink** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcN8IdxGntLink.lean)`)
  - `primArbiterPpcN8IdxGntAgree` (L19)
- **SilicaMine.Spec.YosysPrimArbiterPpcN8BackpressureLink** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcN8BackpressureLink.lean)`)
  - `primArbiterPpcN8BackpressureLock` (L14)
- **SilicaMine.Spec.YosysPrimArbiterPpcN8Helpers** (`VERIFIED` @ `main (SilicaMine/Spec/YosysPrimArbiterPpcN8Helpers.lean)`)
  - `n8_arb_winner_onehot0` (L23)
  - `n8_arb_winner_idx_gnt` (L27)
- **SilicaMine.Spec.ArbiterLiveness** (`VERIFIED` @ `main (SilicaMine/Spec/ArbiterLiveness.lean)`)
  - `ppc_rank_step4` (L39)
  - `ppc_bounded_response4` (L49)
  - `ppcRun4_top` (L72)
  - `ppc_grant_abs4` (L81)
  - `ppc_findGrant_beta4` (L92)
  - `ppc_alpha_step4_proj` (L99)
  - `ppc_ptr_run4_eq_alpha` (L107)
- **SilicaMine.Spec.ArbiterLivenessLarge** (`VERIFIED` @ `main (SilicaMine/Spec/ArbiterLivenessLarge.lean)`)
  - `maskTopInv8_cases` (L36)
  - `ppc_rank_step8_cases` (L42)
  - `ppc_rank_step8` (L53)
  - `ppc_bounded_response8_cases` (L61)
  - `ppc_bounded_response8` (L72)
  - `ppcRun8_top` (L93)
  - `ppc_grant_abs8_cases` (L101)
  - `ppc_grant_abs8` (L113)
  - `ppc_findGrant_beta8` (L122)
  - `ppc_alpha_step8_proj_cases` (L127)
  - `ppc_alpha_step8_proj` (L136)
  - `ppc_ptr_run8_eq_alpha` (L142)
- **SilicaMine.Spec.ArbiterLivenessAbstract** (`VERIFIED` @ `main (SilicaMine/Spec/ArbiterLivenessAbstract.lean)`)
  - `eventually_granted` (L22)
  - `no_starvation` (L29)
  - `ppc_liveness_transfer` (L43)
- **SilicaMine.Spec.PpcArbiterGeneric** (`VERIFIED` @ `main (SilicaMine/Spec/PpcArbiterGeneric.lean)`)
  - `ppcPrefix_getLsbD` (L101)
  - `ppcPrefix_top` (L109)
  - `ppcPrefix_shift_top` (L121)
  - `ppcMaskTop_step` (L140)
  - `onesFrom_get` (L155)
  - `onesFrom_cons` (L159)
  - `onesFrom_concat_false` (L171)
  - `onesFrom_allOnes_zero` (L189)
  - `cpopNatRec_of_all_false` (L195)
  - `cpopNatRec_onesFrom` (L207)
  - `cpop_onesFrom` (L230)
  - `toNat_cpop_concat` (L235)
  - `topClosed_zero_true_allOnes` (L241)
  - `decomp_concat` (L256)
  - `topClosed_eq_onesFrom` (L269)
  - `exists_getLsbD_of_ne_zero` (L331)
  - `decide_eq_decide_of_iff` (L341)
  - `ppcPrefix_eq_onesFrom_of_min` (L349)
  - `onesFrom_shiftLeft_one` (L366)
  - `onesFrom_xor_shift_bit` (L382)
  - `ppcWinner_get_eq` (L402)
  - `mod_add_sub_ge` (L421)
  - `mod_add_sub_lt` (L427)
  - `ppcRank_step` (L433)
  - `ppcRun_succ_eq` (L569)
  - `ppc_bounded_by_rank` (L578)
  - `ppc_bounded_response` (L602)
  - `ppcMaskTop_iff_n4` (L615)
  - `ppcPrefix_eq_n4` (L618)
  - `n4_shift1` (L623)
  - `ppcStep_bridge4_mask` (L627)
  - `ppcOut_bridge4_gnt` (L636)
  - `ppcMaskTop_step_bridge4` (L644)
  - `ppcMaskTop_iff_n8` (L653)
  - `ppcPrefix_eq_list8` (L656)
  - `n8_shifts_or_eq_list8` (L667)
  - `ppcPrefix_eq_n8` (L679)
  - `ppcStep_bridge8_mask` (L687)
  - `ppcOut_bridge8_gnt` (L695)
  - `ppcMaskTop_step_bridge8` (L703)
  - `onesFrom_N_self` (L739)
  - `alpha_onesFrom` (L745)
  - `alpha_allOnes` (L763)
  - `beta_alpha` (L776)
  - `ppcInit_top` (L794)
  - `ppcRun_top` (L798)
  - `ppcPrefix_zero` (L807)
  - `mod_add_eq_of_lt` (L815)
  - `mod_add_eq_of_ge` (L829)
  - `scanFrom_add_n` (L842)
  - `scanFrom_eq_of_last_false` (L861)
  - `findGrant_idle_eq_zero` (L884)
  - `findGrant_eq_of_min_dist` (L899)
  - `ppc_findGrant_eq_some` (L923)
  - `ppc_findGrant_beta` (L1057)
  - `ppc_grant_abs` (L1070)
  - `ppc_alpha_step_proj` (L1129)
  - `ppc_ptr_run_eq_alpha` (L1192)
  - `ppc_liveness_transfer` (L1215)
- **SilicaMine.Spec.StatefulXDetector** (`VERIFIED` @ `main (SilicaMine/Spec/StatefulXDetector.lean)`)
  - `xHold_step` (L96)
  - `xRun_hold` (L104)
  - `xSticky_until_clear` (L111)
  - `xReset_reg_is_x` (L123)
  - `xStep_clear` (L128)
  - `xRst_x_optimism` (L135)
  - `xDet_sound` (L143)
  - `xMux_sound` (L155)
  - `xMuxA_sound` (L164)
  - `xMux_false_positive` (L175)
- **SilicaMine.Spec.StatefulXDetectorWidth** (`VERIFIED` @ `main (SilicaMine/Spec/StatefulXDetectorWidth.lean)`)
  - `xHold_step_width` (L41)
  - `xHold_step_width_w2_nonvacuous` (L50)
  - `xRun_hold_width` (L63)
  - `xSticky_until_clear_width` (L68)
  - `xRst_x_optimism_width` (L78)
  - `xMux_sound_width` (L81)
  - `xMux_false_positive_width` (L84)
  - `xTaintCountW_le_width` (L101)
  - `xTaintCountW_pos_of_x` (L110)
  - `rtlSkid_xfree_trace_width` (L121)
- **SilicaMine.Spec.PrimFifoAsyncModel** (`VERIFIED` @ `main (SilicaMine/Spec/PrimFifoAsyncModel.lean)`)
  - `asyncStep_inv_preserve` (L141)
  - `asyncInit_inv` (L155)
- **SilicaMine.Spec.CdcFifoAsync** (`VERIFIED` @ `main (SilicaMine/Spec/CdcFifoAsync.lean)`)
  - `primFifoAsync_bin2gray_roundtrip` (L35)
  - `primFifoAsync_gray_hamming_le_one` (L40)
  - `primFifoAsync_conversion_matches_protocol` (L46)
  - `primFifoAsync_resolve_holds_old_or_new` (L54)
  - `primFifoAsync_no_ghost_pointer` (L60)
  - `asyncStep_stale` (L68)
  - `primFifoAsync_stale_invariant` (L81)
  - `primFifoAsync_full_conservative` (L96)
  - `primFifoAsync_empty_conservative` (L104)
  - `async_pops_ok` (L119)
  - `primFifoAsync_kth_pop` (L143)
- **SilicaMine.Spec.XStickyLatency** (`VERIFIED` @ `main (SilicaMine/Spec/XStickyLatency.lean)`)
  - `xShadow_eval_eq_xRunW` (L84)
  - `xTopObs_top_eq_one` (L96)
  - `xTopObs_reg_x_eq_one` (L102)
  - `xInjectStream_reg_x_at_eval` (L116)
  - `xInjectStream_spec_zero` (L127)
  - `xSticky_latency_nonvacuous` (L133)
  - `xSticky_blocks_latencyRefines` (L147)
  - `xDefault_recovers_latency_premise_unsat_l0` (L167)
  - `xDefault_recovers_latency_premise_unsat_l2` (L175)
- **SilicaMine.Spec.XResetSticky** (`VERIFIED` @ `main (SilicaMine/Spec/XResetSticky.lean)`)
  - `xResetRelease_sticky_after_step` (L49)
  - `xResetRelease_flag_clears_reg_stays_x` (L55)
  - `xResetInit_eval_one` (L64)
  - `xResetInit_eval_reg_x_all` (L81)
  - `xResetRelease_unbounded_persistence` (L100)
  - `xResetSticky_nonvacuous` (L112)
  - `xResetRelease_blocks_latencyRefines` (L128)
- **SilicaMine.Spec.XSramCollision** (`VERIFIED` @ `main (SilicaMine/Spec/XSramCollision.lean)`)
  - `memCollision_taints_only_target` (L103)
  - `memStep_preserves_x` (L123)
  - `memCollisionStream_reg_x_at_eval` (L163)
  - `memCollisionStream_spec_zero` (L183)
  - `memFreeStreamSpec_apply` (L191)
  - `memCollision_nonvacuous` (L203)
  - `memCollision_blocks_latencyRefines` (L225)
- **SilicaMine.Spec.XSramUninit** (`VERIFIED` @ `main (SilicaMine/Spec/XSramUninit.lean)`)
  - `memUninit_write_initializes_only_target` (L75)
  - `memUninit_step_preserves_other_cell` (L90)
  - `memUninit_unwritten_persists` (L105)
  - `memUninit_step_preserves_initialized` (L136)
  - `memUninit_initialized_monotone` (L150)
  - `memUninitStream_uninit_at_eval` (L171)
  - `memUninitStream_spec_zero` (L187)
  - `memUninit_nonvacuous` (L199)
  - `memUninit_blocks_latencyRefines` (L227)
- **SilicaMine.Spec.XPowerRetention** (`VERIFIED` @ `main (SilicaMine/Spec/XPowerRetention.lean)`)
  - `powerOff_taints_known_to_x` (L161)
  - `powerOff_preserves_retained_neighbour` (L168)
  - `powerSave_sets_retention_and_shadow` (L174)
  - `powerRestore_retained_only` (L183)
  - `powerStickyInv_init` (L205)
  - `powerStickyInv_step` (L208)
  - `powerStickyInv_run` (L269)
  - `powerStep_preserves_live_x` (L278)
  - `power_x_sticky_persistence` (L313)
  - `powerLostStream_base` (L328)
  - `powerLostStream_x_at_eval` (L333)
  - `power_x_unbounded_persistence` (L338)
  - `powerLostStream_spec_zero` (L344)
  - `powerRetention_nonvacuous` (L349)
  - `powerRetention_blocks_latencyRefines` (L369)
- **SilicaMine.Spec.XBusArbiter** (`VERIFIED` @ `main (SilicaMine/Spec/XBusArbiter.lean)`)
  - `bus_backpressure_holds_grant` (L181)
  - `bus_request_withdrawal_taints_inflight` (L211)
  - `stickyInv_init` (L227)
  - `stickyInv_step` (L231)
  - `stickyInv_step_x` (L249)
  - `busCircuit_inv` (L261)
  - `busCircuit_step_x` (L267)
  - `bus_x_sticky_persistence` (L282)
  - `busStep_inflight` (L294)
  - `scanReq_eq_none` (L302)
  - `scanReq_some_spec` (L337)
  - `busFindGrant_abort` (L364)
  - `busAbortStream_step0_inFlight` (L395)
  - `busAbortStream_step0_grant` (L400)
  - `busAbortStream_step0_grant_other` (L405)
  - `busAbortStream_eval_one` (L411)
  - `busAbortStream_eval_one_other` (L416)
  - `busAbortStream_step1_retire_false` (L424)
  - `busAbortStream_step1_eq` (L431)
  - `busAbortStream_eval_two_eq` (L442)
  - `busAbortStream_eval_two` (L448)
  - `busAbortStream_eval_two_other` (L455)
  - `busAbortStream_run_two_inFlight` (L463)
  - `busAbortStream_run_two_reqLatch` (L469)
  - `busAbortStream_x_at_eval` (L478)
  - `bus_x_unbounded_persistence` (L486)
  - `busAbortStream_spec_zero` (L494)
  - `busFreeStreamSpec_apply` (L500)
  - `bus_x_nonvacuous` (L508)
  - `busArbiter_blocks_latencyRefines` (L530)
- **SilicaMine.Spec.XDftScan** (`VERIFIED` @ `main (SilicaMine/Spec/XDftScan.lean)`)
  - `dft_x_scan_enable_taint` (L148)
  - `dft_x_shift_bleeds_next_cell` (L159)
  - `dft_x_mode_separation` (L176)
  - `dft_functional_mode_samples_din` (L187)
  - `dftCircuit_hold_step` (L197)
  - `dft_x_sticky_persistence` (L209)
  - `dftXSelectStream_x_at_eval` (L225)
  - `dft_x_unbounded_persistence` (L234)
  - `dftXSelectStream_spec_zero` (L242)
  - `dftFreeStreamSpec_apply` (L249)
  - `dft_x_nonvacuous` (L261)
  - `dftScan_blocks_latencyRefines` (L289)
- **SilicaMine.Spec.XClockGate** (`VERIFIED` @ `main (SilicaMine/Spec/XClockGate.lean)`)
  - `clock_x_icg_unknown_enable_taint` (L202)
  - `clock_x_icg_unknown_phase_taint` (L211)
  - `clock_x_unknown_gclk_taints_data` (L223)
  - `clock_x_glitch_taints_known_data` (L234)
  - `clock_x_merge_taints_only_differing_lane` (L246)
  - `clock_x_low_phase_masks_unknown_enable` (L262)
  - `clock_x_latch_holds_high_phase` (L283)
  - `clock_x_latch_clears_data_stays_x` (L298)
  - `clock_x_sticky_persistence` (L323)
  - `clock_x_unbounded_persistence` (L350)
  - `clockXStream_x_at_eval` (L366)
  - `clockXStream_spec_zero` (L376)
  - `clockFreeStreamSpec_apply` (L383)
  - `clock_x_nonvacuous` (L395)
  - `clockGate_blocks_latencyRefines` (L423)
- **SilicaMine.Spec.XResetSync** (`VERIFIED` @ `main (SilicaMine/Spec/XResetSync.lean)`)
  - `resetSync_liveFromRel_known` (L218)
  - `resetSync_liveFromRel_x_hold` (L233)
  - `resetSync_step_live_x_hold` (L239)
  - `resetSync_clean_step_known` (L251)
  - `resetSync_clean_release_run_sync` (L299)
  - `resetSyncWindowStream_run1` (L363)
  - `resetSyncWindowStream_run2` (L384)
  - `resetSyncWindowStream_run3` (L405)
  - `resetSyncWindowStream_clean_of_ne` (L430)
  - `resetSync_trace_step` (L436)
  - `resetSyncWindowStream_special` (L485)
  - `resetSyncWindowStream_shift_trace` (L496)
  - `resetSyncWindowStream_run_S2` (L562)
  - `resetSync_special_step` (L590)
  - `resetSyncWindowStream_run_S3_taint` (L617)
  - `resetSyncLiveFromRel_flags` (L648)
  - `resetSync_step_live_flags` (L658)
  - `resetSync_run_live_flags` (L665)
  - `resetSync_window_taints_sync0` (L680)
  - `resetSync_window_requires_pending` (L691)
  - `resetSync_unknown_release_taints_live` (L705)
  - `resetSync_unknown_release_clean_neighbour` (L716)
  - `resetSync_pending_separation` (L734)
  - `resetSync_clean_release_known` (L747)
  - `resetSync_release_pipeline_latency` (L781)
  - `reset_x_sticky_persistence` (L810)
  - `resetSyncWindowStream_x_at_eval_aux` (L829)
  - `resetSync_x_unbounded_persistence` (L844)
  - `resetSyncWindowStream_x_at_eval` (L858)
  - `resetSyncWindowStream_spec_zero` (L866)
  - `resetSyncFreeStreamSpec_apply` (L880)
  - `resetSync_nonvacuous` (L893)
  - `resetSync_blocks_latencyRefines` (L934)
- **SilicaMine.Spec.ScopedLatencyRefines** (`VERIFIED` @ `main (SilicaMine/Spec/ScopedLatencyRefines.lean)`)
  - `xFreeStreamSpec_xTopObs_zero_general` (L166)
  - `xTopObs_zero_of_known` (L173)
  - `resetSyncFreeStreamSpec_xTopObs_zero` (L181)
  - `resetSyncLiveFromRel_flags_local` (L188)
  - `resetSyncStep_live_flags_local` (L199)
  - `resetSync_eval_flags` (L206)
  - `resetSync_released_true_of_arst_one` (L220)
  - `scopedLatencyRefines_unrestricted_iff` (L244)
  - `latencyRefines_to_scopedLatencyRefines` (L255)
  - `scopedLatencyRefines_mono_protocol` (L264)
  - `scopedLatencyRefines_mono_error` (L274)
  - `resetSync_scoped_clean_release_latencyRefines` (L290)
  - `resetSyncCleanProtocol_rejects_window` (L306)
  - `resetSync_scoped_blocks_if_admits_window` (L315)
  - `resetSyncNearEdgeOnlyStream_clauses` (L339)
  - `resetSyncNearEdgeOnlyStream_input_shift` (L364)
  - `resetSyncNearEdgeOnlyStream_run_shift` (L388)
  - `resetSync_scoped_blocks_if_admits_nearEdge_only` (L430)
  - `resetSync_drops_nearEdge_counterexample` (L472)
  - `resetSyncArstOnlyStream_clauses` (L488)
  - `resetSync_scoped_blocks_if_admits_arst_only` (L512)
  - `resetSync_drops_arst_counterexample` (L550)
  - `resetSyncDinOnlyStream_clauses` (L567)
  - `resetSyncDinOnlyStream_run_agree` (L587)
  - `resetSync_scoped_blocks_if_admits_din_only` (L612)
  - `resetSync_drops_din_counterexample` (L678)
  - `resetSyncCleanProtocol_witness` (L696)
  - `resetSync_scoped_nonvacuous` (L705)
  - `resetSync_scoped_clean_release_and_nearEdge_sharpness` (L736)
- **SilicaMine.Spec.ScopedSramExclusive** (`VERIFIED` @ `main (SilicaMine/Spec/ScopedSramExclusive.lean)`)
  - `sramScoped_obs_zero_of_known` (L110)
  - `sramScoped_freeObs_zero` (L119)
  - `sramScoped_unrestricted_iff` (L136)
  - `sramScoped_of_latencyRefines` (L147)
  - `sramScoped_mono_protocol_contravariant` (L160)
  - `sramScoped_mono_error` (L170)
  - `mem_scoped_exclusive_run_invariant` (L185)
  - `mem_scoped_exclusive_latencyRefines` (L250)
  - `mem_scoped_blocks_if_admits_collision` (L269)
  - `memUnknownDinStream_reg_x_at_eval` (L288)
  - `memUnknownDinStream_spec_zero` (L309)
  - `mem_scoped_blocks_if_admits_unknown_din` (L315)
  - `mem_scoped_blocks_mono_wider_protocol` (L335)
  - `mem_scoped_blocks_mono_wider_protocol_unknown_din` (L346)
  - `memCollisionStream_clauses` (L358)
  - `memUnknownDinStream_clauses` (L376)
  - `mem_scoped_drops_exclusivity_counterexample` (L390)
  - `mem_scoped_drops_known_din_counterexample` (L401)
  - `mem_scoped_reversed_protocol_orientation_counterexample` (L414)
  - `sramExclusiveKnownProtocol_witness` (L436)
  - `sramExclusiveKnownProtocol_rejects_collision` (L447)
  - `sramExclusiveKnownProtocol_rejects_unknown_din` (L455)
  - `mem_scoped_nonvacuous` (L466)
  - `mem_scoped_observer_value_mismatch` (L501)
  - `mem_scoped_uninit_circuit_not_recovered` (L536)
  - `mem_scoped_exclusive_recovery_and_clause_necessity` (L568)
- **SilicaMine.Spec.ScopedPowerRetained** (`VERIFIED` @ `main (SilicaMine/Spec/ScopedPowerRetained.lean)`)
  - `powerScoped_obs_zero_of_known` (L151)
  - `powerFreeStreamSpec_xTopObs_zero` (L160)
  - `powerScoped_unrestricted_iff` (L183)
  - `powerScoped_of_latencyRefines` (L194)
  - `powerScoped_mono_protocol_contravariant` (L207)
  - `powerScoped_mono_error` (L217)
  - `powerTargetInv_init` (L228)
  - `powerTargetInv_step` (L232)
  - `powerScoped_retained_run_invariant` (L367)
  - `power_scoped_retained_latencyRefines` (L384)
  - `power_scoped_blocks_if_admits_lost` (L403)
  - `powerUnknownDinStream_reg_x_at_eval` (L422)
  - `powerUnknownDinStream_spec_zero` (L432)
  - `power_scoped_blocks_if_admits_unknown_din` (L438)
  - `power_scoped_blocks_mono_wider_protocol` (L459)
  - `power_scoped_blocks_mono_wider_protocol_unknown_din` (L470)
  - `powerLostStream_clauses` (L482)
  - `powerUnknownDinStream_clauses` (L499)
  - `power_scoped_drops_keep_counterexample` (L513)
  - `power_scoped_drops_known_din_counterexample` (L525)
  - `power_scoped_reversed_protocol_orientation_counterexample` (L538)
  - `powerRetainedReadProtocol_witness` (L556)
  - `powerRetainedReadProtocol_rejects_lost` (L567)
  - `powerRetainedReadProtocol_rejects_unknown_din` (L574)
  - `power_scoped_nonvacuous` (L585)
  - `power_scoped_observer_value_mismatch` (L638)
  - `power_scoped_reset_sticky_separation` (L681)
  - `power_scoped_retained_recovery_and_clause_necessity` (L701)
- **SilicaMine.Spec.YosysNetlistXShadow** (`VERIFIED` @ `main (SilicaMine/Spec/YosysNetlistXShadow.lean)`)
  - `cellShadowedX_dw1_mainValid` (L150)
  - `netlistPinW2_control_select` (L157)
  - `fin2_eq_zero_or_one` (L162)
  - `xTaintCountW_fin2_one` (L173)
  - `xTaintCountW_fin2_two` (L183)
  - `netlistXShadow_adff_hold` (L198)
  - `xControlFanoutW_w2` (L212)
  - `xControlFanoutW_w2_data_single` (L225)
  - `netlistXShadow_det_sound_w2` (L242)
  - `netlistXShadow_w2_nonvacuous` (L250)
- **SilicaMine.Spec.PrimFifoXShadow** (`VERIFIED` @ `main (SilicaMine/Spec/PrimFifoXShadow.lean)`)
  - `fin2_cases` (L248)
  - `fin8_cases` (L254)
  - `bitvec2_cases` (L269)
  - `shadowState_eq` (L279)
  - `not4_bool4` (L288)
  - `and4_bool4` (L292)
  - `or4_bool4` (L296)
  - `xor4_bool4` (L300)
  - `eq4_bool4` (L305)
  - `mux4_bool4` (L310)
  - `mux4_zero_left` (L315)
  - `mux4_one_left` (L316)
  - `mux4_eq_self_left` (L317)
  - `and4_zero_left` (L320)
  - `not4_zero` (L321)
  - `eq2Vec_emb2` (L326)
  - `inc2Vec_emb2` (L335)
  - `plusTwoVec_emb2` (L345)
  - `ofG_wptr_eq` (L355)
  - `ofG_rptr_eq` (L358)
  - `ofG_underRst_eq` (L361)
  - `ofG_mem` (L364)
  - `eq4_wptr0_lane` (L368)
  - `push_ofG` (L375)
  - `pop_ofG` (L389)
  - `getLsbD_ite` (L403)
  - `bitNat_le_one` (L411)
  - `bitNat_bool4` (L415)
  - `bool_toNat_decide_mod_two` (L419)
  - `bool4_bitNat_eq` (L423)
  - `bool4_underRst_decode` (L428)
  - `vec2ToBitVec2_emb2` (L433)
  - `bool_toNat_getLsbD` (L437)
  - `wordToBitVec8_embWord` (L445)
  - `ofG_dec_wptr_known` (L483)
  - `ofG_dec_word_known` (L491)
  - `toG_ofG` (L531)
  - `ofG_toG_known` (L543)
  - `primFifoD2_pin_binding` (L560)
  - `primFifoXShadow_reset_keeps_storage_x` (L588)
  - `primFifoXShadow_unknown_reset_all_x` (L606)
  - `primFifoXShadow_deasserted_underRstX_taints_wptr` (L625)
  - `primFifoXShadow_deasserted_no_push_holds_mem` (L637)
  - `primFifoXShadow_deasserted_push_writes_lane0` (L647)
  - `primFifoXShadow_reset_step_compatible` (L662)
  - `primFifoXShadow_deasserted_step_compatible` (L683)
  - `primFifoXShadow_known_step_compatible` (L721)
  - `primFifoXShadow_nonvacuous` (L744)
- **SilicaMine.Spec.PrimArbiterPpcXShadow** (`VERIFIED` @ `main (SilicaMine/Spec/PrimArbiterPpcXShadow.lean)`)
  - `ppcNot4_bool4` (L288)
  - `ppcAnd4_bool4` (L292)
  - `ppcOr4_bool4` (L296)
  - `ppcXor4_bool4` (L300)
  - `ppcMux4_bool4` (L304)
  - `ppcBool4_eq_one_decide` (L309)
  - `ppcXVec4ToBitVec4_emb4` (L319)
  - `ppcXVec2ToBitVec2_emb2` (L323)
  - `ppcXVec4ToBitVec4_arst` (L327)
  - `ppcXVec32ToBitVec32_ones` (L331)
  - `ppcOfG_dec4_known` (L340)
  - `ppcReqEqEmb` (L348)
  - `ppcReadyEqBool` (L353)
  - `ppcToG_ofG` (L357)
  - `ppcOfG_toG_known` (L364)
  - `ppcGState_eq` (L373)
  - `ppcGOut_eq` (L377)
  - `ppcMaskNextX_ofG` (L382)
  - `ppcGntX_ofG` (L389)
  - `ppcIndexX_ofG` (L396)
  - `ppcOrAllEmb4` (L403)
  - `ppcOutXToGOut_ofG` (L407)
  - `ppcN4_pin_binding` (L426)
  - `primArbPpcXShadow_reset_clears_mask_x` (L456)
  - `primArbPpcXShadow_unknown_reset_all_x` (L470)
  - `primArbPpcXShadow_maskNext_backpressure_branch` (L483)
  - `primArbPpcXShadow_maskNext_accept_branch` (L493)
  - `primArbPpcXShadow_maskNext_idle_branch` (L503)
  - `primArbPpcXShadow_reset_witness` (L513)
  - `primArbPpcXShadow_backpressure_counterexample` (L529)
  - `primArbPpcXShadow_known_maskNext_compatible` (L547)
  - `primArbPpcXShadow_known_out_compatible` (L567)
  - `primArbPpcXShadow_backpressure_gnt_zero` (L587)
  - `primArbPpcXShadow_fanout_x_witness` (L594)
  - `primArbPpcXShadow_known_step_compatible` (L605)
  - `primArbPpcXShadow_nonvacuous` (L637)
- **SilicaMine.Spec.PrimFifoXBridge** (`VERIFIED` @ `main (SilicaMine/Spec/PrimFifoXBridge.lean)`)
  - `fin2_cases` (L123)
  - `bitvec2_cases` (L129)
  - `not4_known` (L139)
  - `and4_known` (L146)
  - `or4_known` (L152)
  - `xor4_known` (L158)
  - `eq4_known` (L165)
  - `bool4_known` (L171)
  - `fin2Bit4_known` (L175)
  - `inc2Vec_known` (L181)
  - `plusTwoVec_known` (L190)
  - `mux4_known_cond` (L199)
  - `not4_bool4` (L211)
  - `and4_bool4` (L215)
  - `or4_bool4` (L219)
  - `xor4_bool4` (L223)
  - `eq4_bool4` (L228)
  - `mux4_bool4` (L233)
  - `vec2_decode_known` (L238)
  - `vec2_eq_emb` (L246)
  - `vec2ToBitVec2_emb2` (L252)
  - `eq2Vec_emb2` (L256)
  - `plusTwoVec_emb2` (L265)
  - `inc2Vec_emb2` (L275)
  - `toBitVec2_plusTwoVec_known` (L285)
  - `toBitVec2_inc2Vec_known` (L292)
  - `eq2Vec_known_eq` (L299)
  - `eq2Vec_known` (L308)
  - `underRst_decode` (L315)
  - `bitBool_bool4` (L320)
  - `underRst_bool4` (L324)
  - `push_decode` (L329)
  - `pop_decode` (L348)
  - `vec2_mux4_bool` (L366)
  - `step_pointers_eq` (L375)
  - `eq4_wptr0_lane` (L465)
  - `eq4_wptr0_lane_known` (L472)
  - `readBit_eq_mem_lane` (L480)
  - `occupied_rptr_lane` (L490)
  - `outValid_decode` (L503)
  - `inReady_decode` (L516)
  - `output_known_of_clean_inv` (L531)
  - `output_compatible_of_clean_inv` (L557)
  - `validPtrs_step_true` (L606)
  - `occ_step_subset` (L624)
  - `shadow_step_one_eq` (L659)
  - `step_mem_decode` (L682)
  - `step_mem_written` (L699)
  - `step_mem_unchanged` (L720)
  - `reset_step_clean_inv` (L746)
  - `primFifoXBridge_clean_inv_after_reset` (L771)
  - `primFifoXBridge_clean_inv_step` (L780)
  - `clean_inv_run` (L835)
  - `primFifoXBridge_clean_reset_output_known` (L862)
  - `primFifoXBridge_clean_out_compatible` (L871)
  - `primFifoXBridge_clean_recovery` (L882)
  - `primFifoXBridge_unknown_reset_obs_failure` (L896)
- **SilicaMine.Spec.PrimFifoSecure** (`VERIFIED` @ `main (SilicaMine/Spec/PrimFifoSecure.lean)`)
  - `secureFifoBitVec2_cases` (L155)
  - `secureFifoNextCount_primary` (L168)
  - `secureFifoNextCount_sum` (L175)
  - `secureFifoFull_eq` (L185)
  - `secureFifoEmpty_eq` (L191)
  - `primFifoSecure_pin_binding` (L198)
  - `secureFifo_err_zero_of_reachable` (L208)
  - `secureFifo_one_step_projection` (L237)
  - `secureFifo_secure_bridge` (L246)
