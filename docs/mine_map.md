# SilicaMine 採掘状況マップ (Mining Map)

> Generated at `2026-11-28T15:35:03+09:00` by `scripts/mine_map.py render`

## 1. 全体サマリー

- **Main 検証済み**: `15 / 20` 坑道
- **Worktree 採掘完了（未マージ）**: `0` 坑道
- **現在採掘中**: `0` 坑道
- **未踏（未着手）**: `5` 坑道
- **観測された定理総数**: `125` 件

## 2. 鉱脈マップ (Mermaid)

```mermaid
flowchart LR
    Root["SilicaMine (真理鉱山)"]
    Root --> V_Core["Core (3/4)"]
    Root --> V_Arithmetic["Arithmetic (3/4)"]
    Root --> V_Protocol["Protocol (5/6)"]
    Root --> V_Approx["Approx (3/5)"]
    Root --> V_Spec["Spec (1/1)"]

    V_Core --> T_core_tactics["Hardware Simp & Bool/Nat Tactics<br/>[VERIFIED] 3 thm / 0 sorry"]
    class T_core_tactics verified
    V_Core --> T_core_bitvec_ext["Arbitrary-Width BitVec Decomposition<br/>[VERIFIED] 8 thm / 0 sorry"]
    class T_core_bitvec_ext verified
    V_Core --> T_core_circuit["Synchronous Sequential Circuit Model<br/>[VERIFIED] 3 thm / 0 sorry"]
    class T_core_circuit verified
    V_Arithmetic --> T_arith_full_adder["1-bit Half & Full Adder<br/>[VERIFIED] 4 thm / 0 sorry"]
    class T_arith_full_adder verified
    V_Arithmetic --> T_arith_rca["Arbitrary-Width Ripple-Carry Adder<br/>[VERIFIED] 5 thm / 0 sorry"]
    class T_arith_rca verified
    V_Arithmetic --> T_arith_prefix_adder["Parallel-Prefix Adder (Kogge-Stone / Brent-Kung)<br/>[VERIFIED] 11 thm / 0 sorry"]
    class T_arith_prefix_adder verified
    V_Arithmetic --> T_arith_multiplier["Parameterized Exact Multiplier<br/>[TODO] 0 thm / 0 sorry"]
    class T_arith_multiplier todo
    V_Protocol --> T_proto_valid_ready["Valid/Ready Handshake Specification<br/>[VERIFIED] 1 thm / 0 sorry"]
    class T_proto_valid_ready verified
    V_Protocol --> T_proto_skid_buffer["Registered 2-Entry Skid Buffer<br/>[VERIFIED] 11 thm / 0 sorry"]
    class T_proto_skid_buffer verified
    V_Protocol --> T_proto_sync_fifo["Arbitrary-Depth Synchronous FIFO<br/>[VERIFIED] 12 thm / 0 sorry"]
    class T_proto_sync_fifo verified
    V_Protocol --> T_proto_rr_arbiter["N-Port Round-Robin Arbiter<br/>[VERIFIED] 21 thm / 0 sorry"]
    class T_proto_rr_arbiter verified
    V_Protocol --> T_proto_axi4_lite["AXI4-Lite 5-Channel Slave<br/>[VERIFIED] 22 thm / 0 sorry"]
    class T_proto_axi4_lite verified
    V_Protocol --> T_proto_tilelink_ul["TileLink-UL Bus Protocol<br/>[TODO] 0 thm / 0 sorry"]
    class T_proto_tilelink_ul todo
    V_Approx --> T_approx_uniform_quant["Uniform INT4/INT8 Quantization Error Bounds<br/>[VERIFIED] 10 thm / 0 sorry"]
    class T_approx_uniform_quant verified
    V_Approx --> T_approx_fp8["FP8 E4M3 Representation & Rounding Bound<br/>[VERIFIED] 9 thm / 0 sorry"]
    class T_approx_fp8 verified
    V_Approx --> T_approx_mul["Truncated Approximate Multiplier<br/>[VERIFIED] 5 thm / 0 sorry"]
    class T_approx_mul verified
    V_Approx --> T_approx_mxfp8["MXFP8 Block-Scale Error Theory (E8M0 + E4M3)<br/>[TODO] 0 thm / 0 sorry"]
    class T_approx_mxfp8 todo
    V_Approx --> T_approx_systolic["Approximate Systolic Array End-to-End Error Bounds<br/>[TODO] 0 thm / 0 sorry"]
    class T_approx_systolic todo
    V_Core --> T_core_approx_refinement["Compositional Approximate Refinement (ApproxRefines)<br/>[TODO] 0 thm / 0 sorry"]
    class T_core_approx_refinement todo
    V_Spec --> T_spec_rtl_correspondence["SystemVerilog RTL Correspondence Map<br/>[VERIFIED] 0 thm / 0 sorry"]
    class T_spec_rtl_correspondence verified

    classDef verified fill:#14532d,stroke:#22c55e,color:#f0fdf4
    classDef ready fill:#1e3a8a,stroke:#3b82f6,color:#eff6ff
    classDef mining fill:#78350f,stroke:#f59e0b,color:#fffbeb
    classDef todo fill:#1f2937,stroke:#6b7280,color:#d1d5db
```

## 3. 鉱脈別進捗

| 鉱脈 | テーマ | Main 検証済 | 採掘中 / 未マージ | 定理数 | `sorry` |
| --- | --- | :---: | :---: | :---: | :---: |
| **Core** | Foundation | 3 / 4 | 0 | 14 | 0 |
| **Arithmetic** | Theme 1 | 3 / 4 | 0 | 20 | 0 |
| **Protocol** | Theme 2 & 4 | 5 / 6 | 0 | 67 | 0 |
| **Approx** | Theme 3 | 3 / 5 | 0 | 24 | 0 |
| **Spec** | Theme 2 | 1 / 1 | 0 | 0 | 0 |

## 4. 稼働中マイナー & Worktree

_現在アクティブな worktree はありません。_

## 5. 坑道・定理インデックス（既掘チェック用）

| Status | Vein | Target | Module / Path | Theorems | `sorry` | Location |
| --- | --- | --- | --- | :---: | :---: | --- |
| `VERIFIED` | Core | Hardware Simp & Bool/Nat Tactics | [`SilicaMine/Core/Tactics.lean`](../SilicaMine/Core/Tactics.lean) | 3 | 0 | `main (SilicaMine/Core/Tactics.lean)` |
| `VERIFIED` | Core | Arbitrary-Width BitVec Decomposition | [`SilicaMine/Core/BitVecExt.lean`](../SilicaMine/Core/BitVecExt.lean) | 8 | 0 | `main (SilicaMine/Core/BitVecExt.lean)` |
| `VERIFIED` | Core | Synchronous Sequential Circuit Model | [`SilicaMine/Core/Circuit.lean`](../SilicaMine/Core/Circuit.lean) | 3 | 0 | `main (SilicaMine/Core/Circuit.lean)` |
| `VERIFIED` | Arithmetic | 1-bit Half & Full Adder | [`SilicaMine/Arithmetic/FullAdder.lean`](../SilicaMine/Arithmetic/FullAdder.lean) | 4 | 0 | `main (SilicaMine/Arithmetic/FullAdder.lean)` |
| `VERIFIED` | Arithmetic | Arbitrary-Width Ripple-Carry Adder | [`SilicaMine/Arithmetic/RippleCarryAdder.lean`](../SilicaMine/Arithmetic/RippleCarryAdder.lean) | 5 | 0 | `main (SilicaMine/Arithmetic/RippleCarryAdder.lean)` |
| `VERIFIED` | Arithmetic | Parallel-Prefix Adder (Kogge-Stone / Brent-Kung) | [`SilicaMine/Arithmetic/PrefixAdder.lean`](../SilicaMine/Arithmetic/PrefixAdder.lean) | 11 | 0 | `main (SilicaMine/Arithmetic/PrefixAdder.lean)` |
| `UNEXPLORED` | Arithmetic | Parameterized Exact Multiplier | `SilicaMine/Arithmetic/Multiplier.lean` | 0 | 0 | `-` |
| `VERIFIED` | Protocol | Valid/Ready Handshake Specification | [`SilicaMine/Protocol/ValidReady.lean`](../SilicaMine/Protocol/ValidReady.lean) | 1 | 0 | `main (SilicaMine/Protocol/ValidReady.lean)` |
| `VERIFIED` | Protocol | Registered 2-Entry Skid Buffer | [`SilicaMine/Protocol/SkidBuffer.lean`](../SilicaMine/Protocol/SkidBuffer.lean) | 11 | 0 | `main (SilicaMine/Protocol/SkidBuffer.lean)` |
| `VERIFIED` | Protocol | Arbitrary-Depth Synchronous FIFO | [`SilicaMine/Protocol/SyncFifo.lean`](../SilicaMine/Protocol/SyncFifo.lean) | 12 | 0 | `main (SilicaMine/Protocol/SyncFifo.lean)` |
| `VERIFIED` | Protocol | N-Port Round-Robin Arbiter | [`SilicaMine/Protocol/RoundRobinArbiter.lean`](../SilicaMine/Protocol/RoundRobinArbiter.lean) | 21 | 0 | `main (SilicaMine/Protocol/RoundRobinArbiter.lean)` |
| `VERIFIED` | Protocol | AXI4-Lite 5-Channel Slave | [`SilicaMine/Protocol/Axi4Lite.lean`](../SilicaMine/Protocol/Axi4Lite.lean) | 22 | 0 | `main (SilicaMine/Protocol/Axi4Lite.lean)` |
| `UNEXPLORED` | Protocol | TileLink-UL Bus Protocol | `SilicaMine/Protocol/TileLinkUL.lean` | 0 | 0 | `-` |
| `VERIFIED` | Approx | Uniform INT4/INT8 Quantization Error Bounds | [`SilicaMine/Approx/UniformQuant.lean`](../SilicaMine/Approx/UniformQuant.lean) | 10 | 0 | `main (SilicaMine/Approx/UniformQuant.lean)` |
| `VERIFIED` | Approx | FP8 E4M3 Representation & Rounding Bound | [`SilicaMine/Approx/FP8.lean`](../SilicaMine/Approx/FP8.lean) | 9 | 0 | `main (SilicaMine/Approx/FP8.lean)` |
| `VERIFIED` | Approx | Truncated Approximate Multiplier | [`SilicaMine/Approx/ApproxMul.lean`](../SilicaMine/Approx/ApproxMul.lean) | 5 | 0 | `main (SilicaMine/Approx/ApproxMul.lean)` |
| `UNEXPLORED` | Approx | MXFP8 Block-Scale Error Theory (E8M0 + E4M3) | `SilicaMine/Approx/MXFP8.lean` | 0 | 0 | `-` |
| `UNEXPLORED` | Approx | Approximate Systolic Array End-to-End Error Bounds | `SilicaMine/Approx/SystolicArray.lean` | 0 | 0 | `-` |
| `UNEXPLORED` | Core | Compositional Approximate Refinement (ApproxRefines) | `SilicaMine/Core/ApproxRefinement.lean` | 0 | 0 | `-` |
| `VERIFIED` | Spec | SystemVerilog RTL Correspondence Map | [`docs/rtl_correspondence.md`](../docs/rtl_correspondence.md) | 0 | 0 | `main (docs/rtl_correspondence.md)` |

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
- **SilicaMine.Approx.ApproxMul** (`VERIFIED` @ `main (SilicaMine/Approx/ApproxMul.lean)`)
  - `approxMulNat_error` (L39)
  - `approxMulNat_le` (L113)
  - `exactMul_toNat` (L126)
  - `approxMul_toNat` (L138)
  - `approxMul_error_bound` (L158)
