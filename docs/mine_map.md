# SilicaMine 採掘状況マップ (Mining Map)

> Generated at `2026-11-28T14:21:31+09:00` by `scripts/mine_map.py render`

## 1. 全体サマリー

- **Main 検証済み**: `7 / 17` 坑道
- **Worktree 採掘完了（未マージ）**: `2` 坑道
- **現在採掘中**: `2` 坑道
- **未踏（未着手）**: `6` 坑道
- **観測された定理総数**: `80` 件

## 2. 鉱脈マップ (Mermaid)

```mermaid
flowchart LR
    Root["SilicaMine (真理鉱山)"]
    Root --> V_Core["Core (3/3)"]
    Root --> V_Arithmetic["Arithmetic (2/4)"]
    Root --> V_Protocol["Protocol (2/6)"]
    Root --> V_Approx["Approx (0/3)"]
    Root --> V_Spec["Spec (0/1)"]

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
    V_Arithmetic --> T_arith_prefix_adder["Parallel-Prefix Adder (Kogge-Stone / Brent-Kung)<br/>[MINING] 11 thm / 0 sorry"]
    class T_arith_prefix_adder mining
    V_Arithmetic --> T_arith_multiplier["Parameterized Exact Multiplier<br/>[TODO] 0 thm / 0 sorry"]
    class T_arith_multiplier todo
    V_Protocol --> T_proto_valid_ready["Valid/Ready Handshake Specification<br/>[VERIFIED] 1 thm / 0 sorry"]
    class T_proto_valid_ready verified
    V_Protocol --> T_proto_skid_buffer["Registered 2-Entry Skid Buffer<br/>[VERIFIED] 11 thm / 0 sorry"]
    class T_proto_skid_buffer verified
    V_Protocol --> T_proto_sync_fifo["Arbitrary-Depth Synchronous FIFO<br/>[MINING] 12 thm / 0 sorry"]
    class T_proto_sync_fifo mining
    V_Protocol --> T_proto_rr_arbiter["N-Port Round-Robin Arbiter<br/>[TODO] 0 thm / 0 sorry"]
    class T_proto_rr_arbiter todo
    V_Protocol --> T_proto_axi4_lite["AXI4-Lite 5-Channel Slave<br/>[READY] 22 thm / 0 sorry"]
    class T_proto_axi4_lite ready
    V_Protocol --> T_proto_tilelink_ul["TileLink-UL Bus Protocol<br/>[TODO] 0 thm / 0 sorry"]
    class T_proto_tilelink_ul todo
    V_Approx --> T_approx_uniform_quant["Uniform INT4/INT8 Quantization Error Bounds<br/>[TODO] 0 thm / 0 sorry"]
    class T_approx_uniform_quant todo
    V_Approx --> T_approx_fp8["FP8 E4M3 Representation & Rounding Bound<br/>[TODO] 0 thm / 0 sorry"]
    class T_approx_fp8 todo
    V_Approx --> T_approx_mul["Truncated Approximate Multiplier<br/>[TODO] 0 thm / 0 sorry"]
    class T_approx_mul todo
    V_Spec --> T_spec_rtl_correspondence["SystemVerilog RTL Correspondence Map<br/>[READY] 0 thm / 0 sorry"]
    class T_spec_rtl_correspondence ready

    classDef verified fill:#14532d,stroke:#22c55e,color:#f0fdf4
    classDef ready fill:#1e3a8a,stroke:#3b82f6,color:#eff6ff
    classDef mining fill:#78350f,stroke:#f59e0b,color:#fffbeb
    classDef todo fill:#1f2937,stroke:#6b7280,color:#d1d5db
```

## 3. 鉱脈別進捗

| 鉱脈 | テーマ | Main 検証済 | 採掘中 / 未マージ | 定理数 | `sorry` |
| --- | --- | :---: | :---: | :---: | :---: |
| **Core** | Foundation | 3 / 3 | 0 | 14 | 0 |
| **Arithmetic** | Theme 1 | 2 / 4 | 1 | 20 | 0 |
| **Protocol** | Theme 2 & 4 | 2 / 6 | 2 | 46 | 0 |
| **Approx** | Theme 3 | 0 / 3 | 0 | 0 | 0 |
| **Spec** | Theme 2 | 0 / 1 | 1 | 0 | 0 |

## 4. 稼働中マイナー & Worktree

| Branch | Worktree | Worker | Status | Lean Files |
| --- | --- | --- | --- | --- |
| `feat/approx-quant` | `SilicaMine-wt-approx` | `sm-approx` (opencode) | working | 3 changed |
| `feat/axi4-lite` | `SilicaMine-wt-axi` | `sm-axi` (opencode) | idle | `Axi4Lite.lean` (22 thm, 0 sorry) |
| `feat/datapath-ips` | `SilicaMine-wt-datapath` | `sm-datapath` (opencode) | working | `PrefixAdder.lean` (11 thm, 0 sorry), `SyncFifo.lean` (12 thm, 0 sorry) |

## 5. 坑道・定理インデックス（既掘チェック用）

| Status | Vein | Target | Module / Path | Theorems | `sorry` | Location |
| --- | --- | --- | --- | :---: | :---: | --- |
| `VERIFIED` | Core | Hardware Simp & Bool/Nat Tactics | [`SilicaMine/Core/Tactics.lean`](../SilicaMine/Core/Tactics.lean) | 3 | 0 | `main (SilicaMine/Core/Tactics.lean)` |
| `VERIFIED` | Core | Arbitrary-Width BitVec Decomposition | [`SilicaMine/Core/BitVecExt.lean`](../SilicaMine/Core/BitVecExt.lean) | 8 | 0 | `main (SilicaMine/Core/BitVecExt.lean)` |
| `VERIFIED` | Core | Synchronous Sequential Circuit Model | [`SilicaMine/Core/Circuit.lean`](../SilicaMine/Core/Circuit.lean) | 3 | 0 | `main (SilicaMine/Core/Circuit.lean)` |
| `VERIFIED` | Arithmetic | 1-bit Half & Full Adder | [`SilicaMine/Arithmetic/FullAdder.lean`](../SilicaMine/Arithmetic/FullAdder.lean) | 4 | 0 | `main (SilicaMine/Arithmetic/FullAdder.lean)` |
| `VERIFIED` | Arithmetic | Arbitrary-Width Ripple-Carry Adder | [`SilicaMine/Arithmetic/RippleCarryAdder.lean`](../SilicaMine/Arithmetic/RippleCarryAdder.lean) | 5 | 0 | `main (SilicaMine/Arithmetic/RippleCarryAdder.lean)` |
| `MINING` | Arithmetic | Parallel-Prefix Adder (Kogge-Stone / Brent-Kung) | `SilicaMine/Arithmetic/PrefixAdder.lean` | 11 | 0 | `feat/datapath-ips (SilicaMine-wt-datapath)` |
| `UNEXPLORED` | Arithmetic | Parameterized Exact Multiplier | `SilicaMine/Arithmetic/Multiplier.lean` | 0 | 0 | `-` |
| `VERIFIED` | Protocol | Valid/Ready Handshake Specification | [`SilicaMine/Protocol/ValidReady.lean`](../SilicaMine/Protocol/ValidReady.lean) | 1 | 0 | `main (SilicaMine/Protocol/ValidReady.lean)` |
| `VERIFIED` | Protocol | Registered 2-Entry Skid Buffer | [`SilicaMine/Protocol/SkidBuffer.lean`](../SilicaMine/Protocol/SkidBuffer.lean) | 11 | 0 | `main (SilicaMine/Protocol/SkidBuffer.lean)` |
| `MINING` | Protocol | Arbitrary-Depth Synchronous FIFO | `SilicaMine/Protocol/SyncFifo.lean` | 12 | 0 | `feat/datapath-ips (SilicaMine-wt-datapath)` |
| `UNEXPLORED` | Protocol | N-Port Round-Robin Arbiter | `SilicaMine/Protocol/RoundRobinArbiter.lean` | 0 | 0 | `-` |
| `UNMERGED_DONE` | Protocol | AXI4-Lite 5-Channel Slave | `SilicaMine/Protocol/Axi4Lite.lean` | 22 | 0 | `feat/axi4-lite (SilicaMine-wt-axi)` |
| `UNEXPLORED` | Protocol | TileLink-UL Bus Protocol | `SilicaMine/Protocol/TileLinkUL.lean` | 0 | 0 | `-` |
| `UNEXPLORED` | Approx | Uniform INT4/INT8 Quantization Error Bounds | `SilicaMine/Approx/UniformQuant.lean` | 0 | 0 | `-` |
| `UNEXPLORED` | Approx | FP8 E4M3 Representation & Rounding Bound | `SilicaMine/Approx/FP8.lean` | 0 | 0 | `-` |
| `UNEXPLORED` | Approx | Truncated Approximate Multiplier | `SilicaMine/Approx/ApproxMul.lean` | 0 | 0 | `-` |
| `UNMERGED_DONE` | Spec | SystemVerilog RTL Correspondence Map | `docs/rtl_correspondence.md` | 0 | 0 | `feat/axi4-lite (SilicaMine-wt-axi)` |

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
- **SilicaMine.Arithmetic.PrefixAdder** (`MINING` @ `feat/datapath-ips (SilicaMine-wt-datapath)`)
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
- **SilicaMine.Protocol.SyncFifo** (`MINING` @ `feat/datapath-ips (SilicaMine-wt-datapath)`)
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
- **SilicaMine.Protocol.Axi4Lite** (`UNMERGED_DONE` @ `feat/axi4-lite (SilicaMine-wt-axi)`)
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
