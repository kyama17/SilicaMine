# G0 可行性メモ: 候補2 — #46 OpenTitan sync FIFO external RTL link の複数モジュール・外部ブロック一般化

- **日付**: 2026-12-26 JST
- **依頼元**: チーム SilicaMine LEADER `@OpenCode`（pve01100/t9v）
- **調査者**: RESEARCH `@Researcher_t5b`（pve01100/t5b）
- **対象候補**: 「#46 OpenTitan sync FIFO external RTL link の複数モジュール・外部ブロック一般化」
- **判定**: **条件付きの技術的可行性あり（ただし REFORMALIZATION / artifact extension 限定、数学的新規性なし）**。一般論としての「複数モジュール・外部ブロックの Lean リンク一般化」は prior-art saturated で **KILL 相当**。具体的に残る未主張の実装スライスは `prim_fifo_sync` の `Secure=1` 構成（`prim_count`×2 + `prim_count_pkg` + `prim_flop` を含む多モジュール）に限られ、追加の上流モジュール pin と文書化 shim が必須。新規マイニングは人間 Gate まで行わない。
- **マイニング**: なし。`contract.json` / `blueprint.md` / `Skeleton.lean` / `SilicaMine/` は作成・変更しない。

---

## 1. すでにカバーされている範囲（ローカル事実）

| 既存タスク | 外部ブロック | 構成・規模 | 主な成果 | 「複数モジュール／複数外部ブロック」観点 |
| --- | --- | --- | --- | --- |
| #46 `research/tasks/opentitan-fifo/` | OpenTitan `prim_fifo_sync`（commit `d1ab82d`, Apache-2.0） | `Depth=2, Width=8, Pass=0, Secure=0, NeverClears=0`。上流トップは子 `prim_fifo_sync_cnt` を含み、Yosys flatten 後 **49 cells**、JSON SHA `7be1fd1f…`。6 項目の文書化 shim（`vbits` stub、storage flatten、`clr_i=0`、`Secure=0`、`NeverClears=0`、他変更なし）。 | `SilicaMine/Spec/Gen/PrimFifoD2.lean` + `YosysPrimFifo.lean`。20 定理、26 declarations。`primFifo_one_step` を核に `Protocol.SyncFifo` へ 5 定理＋2 step-list 対応を移送。G4 3/3 mutants killed。 | **単一トップ内の子モジュール `prim_fifo_sync_cnt` は既にリンク済み**。flatten 後の netlist に対して抽象モデル `RtlSyncFifo` / `fifoCircuit` へ接続する型が確立。 |
| #50/#52/#56/#66/#116 | OpenTitan `prim_arbiter_ppc`（同じ commit） | `N=4/8`, `EnDataPort=0/1`, 18/22/26 cells。子 `prim_leading_one_ppc` を含む。 | `YosysPrimArbiterPpc.lean`、`PpcArbiterGeneric.lean`（`∀ N`）、`ArbiterLiveness*`、`PrimArbiterPpcXShadow.lean`（4-state X shadow）。 | 外部ブロック 2 種目、`∀ N` 一般化、X shadow まで既に存在。 |
| #58 `research/tasks/cdc-fifo-async/` | OpenTitan `prim_fifo_async`（同じ commit） | `Depth=4, Width=8`, **59 cells**、SHA `290a762b…`。9 `$adff`（2 段×2 方向の同期器＋binary/Gray pointer）、`prim_flop_2sync` は最小 2-flop shim。 | `PrimFifoAsyncModel.lean` / `CdcFifoAsync.lean`。Gray round-trip、Hamming ≤ 1、`resolve` 前提、two-clock stale pointer。 | 2 クロック・複数同期段・複数子モジュールを既に扱う。 |
| #70/#115 ほか | `YosysNetlistXShadow` / `PrimFifoXShadow` / `PrimArbiterPpcXShadow` | pinned netlist の 4-state X shadow。 | 既知状態 compatibility、reset-less storage 保存、mask `$adff` reset clear 等。 | 外部 netlist の X shadow も既出。 |

**含意**: 「別の単一 OpenTitan ブロックをもう 1 個リンクする」「flatten 済み netlist に子モジュールがある」はすでに前例があり、それ自体では新しい研究テーマにならない。複数外部ブロックを**別々に**リンクすることも #46/#50/#58 で完了済み。

---

## 2. ローカル重複チェック

```text
python3 scripts/mine_map.py check "OpenTitan external RTL link multi-module multiple external blocks" --external
Verdict: SIMILAR_EXISTS (exit 12)
```

再利用候補: `spec_rtl_skid`, `spec_yosys_skid`, `spec_yosys_skid_param`, `spec_yosys_fifo_param`, `spec_yosys_prim_fifo`, `spec_yosys_arbiter`, `spec_prim_arbiter_ppc`, `spec_fifo_depth_harness`, `spec_rtl_sync_fifo`, `spec_rtl_arbiter`, `spec_rtl_template`, `spec_yosys_prim_arbiter_ppc_n8_*`, `spec_x_power_retention` など。`ALREADY_MINED` / `IN_PROGRESS` ではないが、主題は既存リンク群の近傍に完全に収まる。

---

## 3. Live 先行研究照合（2026-12-26 UTC）

生データ: `/tmp/opencode/candidate2_queries.json`。Crossref の `10.48550/arxiv.*` DOI は DataCite DOI のため 404（arXiv abs + OpenAlex DOI 200 で照合）。DOI 直接 404 の project は表から除外している。

| 先行研究 | 照合 | 既出の内容 | 候補2との差分・意味 |
| --- | --- | --- | --- |
| **Axilicon: Lean 4 Framework for Multi-Level Hardware Verification** — Kayarabettu, 2026-12-11 | arXiv abs 200（`2612.18767`）+ OpenAlex DOI 200 | Yosys 0.33 word-level RTL / sky130 gate / routed netlist を Lean 実行モデル化。cell 固定規則、未定義値 free input、拒否規則。**multi-level / per-event cut generic refinement**。ZipCPU dual-clock FIFO 12 properties、AXI4-Lite crossbar 2,244 FF、2×2 systolic TPU。 | **多階層・複数モジュールの Lean 検証は既出**。固定 parameter instance で、抽象 protocol library への転送や `∀W/∀N` はないが、「複数モジュール一般化」自体は新規性にできない。 |
| **Rtl2lean: Automated RTL-to-Lean Translation with Hierarchical Theorem Generation and Lemma Reuse** — Lyu et al., 2026-07-18 | arXiv abs 200（`2607.16855`）+ OpenAlex DOI 200 | SystemVerilog→Lean 4 実行モデル、**階層定理生成**、lemma reuse、6 設計 / 403 定理 / 再利用 80.2%。 | 階層・複数モジュールの RTL→Lean 変換と再利用ライブラリは既出。 |
| **CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library** — Yang et al., 2026-07-29 | arXiv abs 200（`2607.27259`）+ OpenAlex DOI 200 | parameterized HW→Lean、proof accumulation、再利用 circuit proof library。 | パラメータ化・再利用可能な回路検証基盤は既出。 |
| **LeanHardware: Bringing Formal Assurance to Vibe Hardware Development from Intent to RTL via Lean 4** — Fang et al., 2026-12-03 | arXiv abs 200（`2612.05355`）+ OpenAlex DOI 200 | 生成 RTL から LeanRTL→LeanSpec への unbounded refinement、329 設計。 | 生成モデル側の大規模・多設計検証は既出。外部 RTL の pin/shim とは TCB が違うが、一般の multi-module link は既出。 |
| **QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification** — Cao et al., 2026-11-27 | arXiv abs 200（`2611.36857`）+ OpenAlex DOI 200 | 大規模 RTL の end-to-end functional equivalence を Lean でエージェント証明（PicoRV32/RIDECORE 等）。multi-clock/X は future work。 | 複数モジュールを含む大設計の RTL→Lean 定理証明は既出。 |
| **Granite: A Modular Methodology for Foundational Verification of Hardware-Software Leakage Contracts** — Lau–Erbsen–Chlipala, 2026-07-29 | arXiv abs 200（`2607.27480`）+ OpenAlex DOI 200 | Rocq＋実 RTL の pipelined RISC、leakage-aware refinement、modular methodology。 | モジュラーなハードウェア refinement 方法論は既出。 |
| **K-CIRCT: A Layered, Composable, and Executable Formal Semantics for CIRCT Dialects** — Zhao et al., FAC 2026 | Crossref 200 / OpenAlex 200（`10.1145/3849806`） | CIRCT 方言の層状・合成可能・実行可能な形式意味論。 | 合成可能なハードウェア IR 意味論は既出。 |
| **Making Concurrent Hardware Verification Sequential** (Fjfj) — PACMPL 2025 | Crossref 200 / OpenAlex 200（`10.1145/3729331`） | 並行ハードウェア検証を逐次化する refinement 手法。 | 複数モジュール／並行系の refinement は既出。 |
| **Kami** POPL 2017 / **The essence of Bluespec (Kôika)** PLDI 2020 | Crossref 200 / OpenAlex 200（`10.1145/3110268`, `10.1145/3385412.3385965`） | parametric hardware specification / modular verification、rule-based hardware design のコア言語。 | パラメトリック・モジュラー HW 検証は既出。 |
| **Lutsig** CPP 2021 / **Revamping Verilog Semantics for Foundational Verification** PACMPL 2025 | Crossref 200 / OpenAlex 200（`10.1145/3437992.3439916`, `10.1145/3763084`） | 検証済み Verilog コンパイラ／基礎的検証向け意味論。 | RTL 意味論・翻訳の基盤は既出。 |
| **Compositional Verification using Model Checking and Theorem Proving** — Marmsoler 2020 | Crossref 200 / OpenAlex 200（`10.1007/978-3-030-62136-0_16`） | MC＋TP による compositional verification。 | 複数ブロック合成の一般論は既出。 |
| **Refinement and Theorem Proving** — Manolios 2006 | Crossref 200 / OpenAlex 200（`10.1007/11757283_7`） | refinement と TP の接続。 | 合成 refinement の一般論は既出。 |
| **既存 SilicaMine 資産** | ローカル | `SeqCircuit.seq` / `latencyRefines_seq`（直列合成）、#29 の 2-level hierarchy KILL（`hier_abs_comp` が `rfl`、`hier_one_step` が `Prod.ext`、界面推論 0）、#46/#50/#58 の各 link。 | 自前の多ブロック合成も既に「積＋配線」で定義的になり得る。 |

**所見**: 「複数モジュール」「階層」「合成可能」「外部 RTL リンク基盤」の一般主張は既存研究と矛盾する。残るのは「特定の未主張な外部モジュール構成を、文書化 pin/shim で Lean kernel に接続する artifact」だけである。

---

## 4. 具体的な残存スライスの可行性

### 4.A `prim_fifo_sync` の `Secure=1` 構成（多モジュール・多インスタンス、条件付きで可行）

現在の #46 は `Secure=0` を明示的非主張としており、`prim_count.sv` / `prim_flop` は fetch していない（`external/opentitan/README.md`）。`Secure=1` にすると `prim_fifo_sync_cnt` 内で `prim_count` が 2 個（Write/Read pointer 用）インスタンス化され、`prim_count` はさらに `prim_flop` をインスタンス化する。追加の上流 closure は少なくとも:

- `hw/ip/prim/rtl/prim_count.sv`（SHA `ca250480…`、12,206 B）
- `hw/ip/prim/rtl/prim_count_pkg.sv`（SHA `8e465ed2…`、595 B）
- `prim_flop` に相当する flop モジュール。pinned commit の `hw/ip/prim/rtl/` には `prim_flop.sv` がなく、`hw/ip/prim_generic/rtl/prim_generic_flop.sv`（SHA 未計算、620 B 前後）が generic 実装。既存 `prim_fifo_async` の `prim_flop_2sync` と同様に、技術ラッパとして最小 shim が必要。
- `prim_secded_pkg.sv` 等は `prim_count` の直接 import には現れなかったが、assertion/マクロ展開次第で追加確認が必要。

**read-only Yosys 0.71 probe（`/tmp/opencode/ot_secure_probe`）**:

- 使用 Yosys: `/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/yosys`（0.71+164）。
- 未変更の `prim_count_pkg.sv` を `read_verilog -sv` した時点で `upstream/prim_count_pkg.sv:10: ERROR: syntax error, unexpected TOK_USER_TYPE`（`typedef enum action_mask_t { ... }` を Yosys 0.71 が解釈できない）。
- 検証用に package を `logic [3:0]` + `localparam` へ shim すると、次に `prim_count.sv:29: ERROR: syntax error, unexpected TOK_ID`（module header 内の `import prim_count_pkg::*;`）。
- さらに `prim_flop` は pinned commit に同名ファイルがなく、generic flop からの wrapper/shim が必要。
- 結論: **`Secure=1` は単なる `chparam` 変更ではなく、複数モジュール分の追加 fetch・package/flop shim・Yosys 0.71 互換性確保が必要**。作業量は #46 より大きく、信頼境界（追加 shim と patch）も広がる。ただし技術的には不可能ではなく、probe は「現行 shim のままでは不可、追加 shim 設計が必要」までを確認した。

**候補 headline（Stage 0 で検証する仮案。まだ freeze しない）**:

> pinned commit `d1ab82d` の adapted `prim_fifo_sync`（`Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, Secure=1, NeverClears=0`）について、追加 pinned closure（`prim_count`×2、`prim_count_pkg`、`prim_flop` shim）を文書化したうえで、正規化された冗長カウンタ状態が reset から不変（`err_o = false`）であり、エラーなし射影が既存 `Gen.PrimFifoD2` / `RtlSyncFifo` の non-secure 遷移と一致し、`Protocol.SyncFifo` の既存移送定理がそのまま使える。

- first lemma 候補（仮）: `secureFifo_err_zero_of_reachable`（冗長カウンタ和の不変条件から `err_o = false`）と `secureFifo_one_step_projection`（エラーなし射影で `Gen.PrimFifoD2` の one-step と一致）。
- もっとも、これは「secure counter 付き FIFO の artifact link」であり、**数学的新規性はない**。`Protocol.SyncFifo` の定理群も既存。G0 判定は **REFORMALIZATION / artifact extension** が上限。

### 4.B 既存 pin 済みの複数外部ブロックを連結する構成（推奨しない）

- `prim_arbiter_ppc` と `prim_fifo_sync` を接続するようなトップは、pinned OpenTitan commit に該当する既製トップが確認できない。我々がグルー RTL を書くならトップは「外部」でなくなり、claim は「自作 wrapper と既存外部ブロック 2 個の link」になる。
- 状態は直積、遷移は各ブロックの one-step の結合、界面は信号配線のみ。Lean では `SeqCircuit.seq` / `latencyRefines_seq` の既存合成と、#29 で KILL 済みの 2-level hierarchy 議論（`flatten` は定義上「積＋配線」、`hier_abs_comp` は `rfl`、`hier_one_step` は `Prod.ext`、界面推論 0）にほぼ還元される。
- 実在の外部 OpenTitan トップで非自明な制御（reset/clock domain/X/エラー検出/backpressure の相互作用）を持つものを新たに pin しない限り、**definitional wrapper / re-skin として KILL** が妥当。

### 4.C 外部ブロックのパラメータ族（符号幅など）一般化（可行だが本命ではない）

- #46 は `Depth=2, Width=8` 固定。`YosysSkidParam` / `YosysFifoParamLink` は自前 `skid_buffer` / `sync_fifo` で `∀ W` を既に実証済み。外部 OpenTitan `prim_fifo_sync` の `∀ W` 族へ拡張する余地はあるが、Rtl2lean / CircuitProver / LeanHardware が parameterized/hierarchical RTL を既に主張しており、新規性は artifact に限定。
- 「複数モジュール一般化」の本命としては弱く、`Secure=1` より先に推す理由がない。

---

## 5. Falsifier / Kill criteria（候補2）

- **F1（パラメータ切替だけ）**: `Pass=1` や `NeverClears=1` の切替だけで、新しいモジュール・不変条件・反例がなく、既存 `Gen.PrimFifoD2` の再生成と 1-step `decide` に還元される → engineering note に格下げまたは KILL。
- **F2（合成が定義的）**: 複数ブロック構成の証明が `Prod.ext` / `SeqCircuit.seq` / `latencyRefines_seq` の適用と配線定義だけで閉じ、界面不変条件・clock/X/cost の新内容がない → #29 に従い KILL。
- **F3（新 shim の過大化）**: `Secure=1` が上流の動作変更（例: `prim_count.sv` の論理改変、`prim_count_pkg` の単なる型互換でない変更）を要求する、または Yosys 0.71 で再現可能な JSON pin を作れない → STUCK/KILL（新しい pin/shim 契約が人間 Gate で承認されるまで Stage 3 へ行かない）。
- **F4（prior-art）**: Axilicon / Rtl2lean / CircuitProver 等の既存主張と重なる一般化を新規性として主張した場合 → 撤回。REFORMALIZATION / artifact 以外は不可。
- **F5（scope overclaim）**: 「初の複数モジュール外部 RTL Lean リンク」「汎用 multi-block framework」等の主張 → 既存 #58（多段同期器）、#50（子モジュール）、Axilicon/Rtl2lean と矛盾するため禁止。
- **F6（X/fault claim）**: `Secure=1` の `err_o` を物理 fault injection の完全検出と主張する、または X/Z/TB の形式保証へ拡張する → 過大主張として KILL。`err_o` はあくまで冗長カウンタ不整合の論理検出であり、物理故障注入モデルは別途必要。

---

## 6. 推奨・人間 Gate への論点

1. **新規性を主目的にするなら候補2は採用しない**。複数モジュール／階層／外部ブロック一般化は既存研究と自リポジトリの既存タスクで飽和気味であり、残るのは artifact extension のみ。
2. **artifact extension として進めるなら**、具体的スライスは **4.A の `prim_fifo_sync Secure=1`（多モジュール・冗長カウンタ）** が唯一の未主張ポイント。ただし:
   - 新規の上流ファイル pin（`prim_count.sv`, `prim_count_pkg.sv`, `prim_flop` 相当）と文書化 shim が必要。
   - `prim_count_pkg` の enum typedef と module header `import` を Yosys 0.71 が解釈できないため、package/flop の shim または tool pin 変更を人間 Gate で許容する必要がある。
   - classification は **REFORMALIZATION / artifact extension**、数学的新規性なし。first lemma は Stage 0 probe で実証してから freeze する（本メモでは仮案のみ）。
3. **4.B の既存ブロック連結**を Leader が意図している場合、実在の OpenTitan 外部トップ（pinned commit に存在する multi-block top）を指定しない限り KILL 推奨。既存の `prim_fifo_async`（#58）は既に 2 クロック・多段同期・子モジュール構成を持つため、二番煎じになる。
4. **次アクション**: 人間 Gate で「(i) `Secure=1` の新 pin/shim を許可して Stage 0 probe へ進む」「(ii) 候補2を KILL にして別テーマへ」「(iii) 実在の外部 multi-block top を指定」のいずれかを選択。選択なしで Stage 1/3 へは進まない。

---

## 7. 非主張

- 本メモは新規性を主張しない。`Secure=1` の証明可能性・first lemma をまだ凍結しない（Stage 0 probe 未実施、上流 shim 未確定）。
- Yosys 0.71 の問題は read-only probe（`/tmp/opencode/ot_secure_probe`）の範囲であり、他の Yosys version や patch で解決可能かを網羅したものではない。
- 外部 OpenTitan RTL の上流動作・合成・タイミング・X/Z・物理故障検出は非主張。
- 外部パッケージの vendoring、C コード/pono/ASIClib の利用、frozen 定義編集、論文更新は行わない。
