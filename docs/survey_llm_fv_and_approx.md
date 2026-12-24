# SilicaMine 研究サーベイ
## LLM×形式ハードウェア検証／量子化・低精度・近似演算の形式化（2022–2026）

- 調査日: 2026-11-28
- 対象: SilicaMine（Lean 4 による幅非依存・非有界サイクル形式ハードウェア検証）
- 調査範囲: DAC / CAV / FMCAD / ITP / CPP / ICCAD / DATE / NeurIPS / arXiv を中心に 2022–2026。基礎文献として 2010–2021 の一部を含む。
- 検証済み項目数: **80**（論文 71 件 + GitHub リポジトリ 9 件。内 3 件は 2026-12-06 の日次スキャン、2 件は 2026-12-17 の G0 再確認、2 件は 2026-12-23 の G0 再確認、2 件は 2026-12-24 の G0 再確認で追加、§9–§11.3 参照）。本文中の `[P#]` は論文、`[R#]` はリポジトリを指す。すべて arXiv abs ページ、DOI 解決、OpenAlex、Crossref、GitHub REST API、`git ls-remote` のいずれかでタイトル・著者・年・リンクを実照合した。

---

## 0. エグゼクティブサマリ

1. **LLM×ハードウェア形式検証は「アサーション生成」と「機能等価」に飽和している。** SVA 生成ベンチマーク（AssertLLM 系、AssertionBench、FVEval、HierSVA、AssertLLM2）と、RTL→Lean/Coq の自動形式化（CircuitProver、Rtl2lean、CktFormalizer）が 2024–2026 に集中している。しかし、そのほぼ全てが**機能正しさ（functional correctness）**を対象とし、**定量誤差仕様（quantitative error specification）**を対象としたものは見当たらない。
2. **近似演算の形式検証は「組合せ回路の等価性／SAT・BDD」に飽和している。** FARAD、cecApprox、Correct-and-Verify—CAV、FV-LIDAC、Polynomial FV は、近似加算器・乗算器・除算器の**組合せ回路**を対象とする。一方、**順序回路・アキュムレータ・シストリックアレイ・非有界サイクル**の誤差界を定理証明器で扱う研究は、本調査のクエリ範囲では見つからなかった。
3. **低精度フォーマットの形式化は「表現と演算」まで進んでいる。** FP8（E4M3/E5M2）と MX（Microscaling）の仕様は 2022–2023 に提案され、Lean 4 では FloatLib と FLoPS（P3109）が任意精度・低精度浮動小数点の意味論と演算を形式化している。しかし、**MXFP8 のブロック共有指数（E8M0）に由来する誤差結合**を扱う誤差理論は、本調査では確認できなかった。
4. **SilicaMine の現状の証明は「必要条件」ではあるが、それ自体では新規性にならない。** RCA／プレフィックス加算器の正しさ、スキッドバッファ／FIFO／アービタ／AXI4-Lite のプロトコル性質、`|q(x)-x| ≤ s/2`、FP8 E4M3 の丸め界、切り捨て乗算器の `(a+b)2^K + 2^{2K}` 界は、いずれも既知の定理・既知の解析の再形式化である。**新規性は「近似演算 × 順序回路 × 任意幅/任意サイクル × Lean 4 × LLM 自動化」の交点にしかない。**
5. **推奨する鉱脈の順位**（詳細は §5）:
   1. MXFP8/MXINT8 のブロックスケール誤差理論（DAC/CAV）
   2. 近似シストリックアレイの end-to-end 誤差界（DAC）
   3. 近似 refinement relation（RTL↔Lean、CPP/FMCAD）
   4. LLM による「誤差仕様」自動形式化ベンチマーク（CAV/FMCAD artifact）
   5. 飽和アキュムレータ＋確率的丸めの非有界サイクル誤差界（CAV/FMCAD）

---

## 1. 検証プロトコル（反ハルシネーション監査）

### 1.1 実際に使用したライブ API

| 用途 | エンドポイント | 結果 |
|---|---|---|
| arXiv メタデータ | `https://arxiv.org/abs/<ID>` の `citation_title` / `citation_author` / `citation_date` | 全 arXiv 論文を個別に取得 |
| arXiv 探索 | `https://arxiv.org/search/?query=...&searchtype=all&size=25` | HTML 検索で候補抽出 |
| arXiv API | `https://export.arxiv.org/api/query?...` | **HTTP 429（Rate exceeded）が継続**。そのため abs/search HTML に切替 |
| OpenAlex | `https://api.openalex.org/works?search=...`、`https://api.openalex.org/works/https://doi.org/<DOI>` | 会場・著者・年の照合 |
| Crossref | `https://api.crossref.org/works/<DOI>` | DOI のタイトル・著者・会場の照合（一部 429、リトライ） |
| GitHub | `https://api.github.com/repos/<owner>/<repo>`、`/search/repositories` | リポジトリ存在・説明・star 数の確認 |
| Git | `git ls-remote https://github.com/<owner>/<repo>.git HEAD` | リポジトリの実在確認（API 制限の回避） |
| DBLP | `https://dblp.org/search/publ/api?...&format=json` | **Anubis ボットチェックにより HTML を返却**。DBLP は不使用 |

### 1.2 誤引用の実例（監査の証跡）

- 当初、Gappa の DOI 候補として `10.1145/1644001.1644002` を記憶ベースで挙げたが、Crossref/OpenAlex で解決した結果 **"ScaLAPACK's MRRR algorithm"（Christof Vömel, TOMS 2010）** であった。正しい Gappa の論文は **`10.1145/1644001.1644003`（Daumas & Melquiond, "Certification of bounds on expressions involving rounded operators", ACM TOMS 2010）** である。本稿では後者のみを採用する。
- このように、**記憶ベースの DOI は必ず解決してから採用する**という規則を全項目に適用した。会場名が arXiv の comments から確認できない場合は「arXiv 2026」または「LNCS 2025」とだけ記載し、CAV などと推測しない。

### 1.3 件数内訳

| 区分 | 件数 |
|---|---|
| Topic 1: LLM×形式ハードウェア検証・自動形式化 | 40 |
| Topic 2: 量子化・低精度・近似演算の形式検証 | 31 |
| GitHub リポジトリ | 9 |
| **合計** | **80** |

---

## 2. SilicaMine の現状整理（何が既にあるか）

### 2.1 既存の証明資産

| モジュール | 主な定理 | 性質 |
|---|---|---|
| `SilicaMine/Arithmetic/RippleCarryAdder.lean` | `rca_toNat`, `rca_eq_add`, `rca_cout_iff`, `rca_comm` | `∀ W : Nat` の関数正しさ |
| `SilicaMine/Arithmetic/PrefixAdder.lean` | `prefixOp_assoc`, `prefixAdder_eq_rca`, `prefixAdder_eq_add` | 幅非依存の等価性 |
| `SilicaMine/Protocol/SkidBuffer.lean` | `skid_data_integrity`, `skid_output_stable`, `skid_bounded_occupancy` | `∀ t`, `∀ α` のトレース整合性 |
| `SilicaMine/Protocol/SyncFifo.lean` | `fifo_data_integrity`, `fifo_output_stable`, `fifo_bounded_occupancy` | 任意深さ `N` |
| `SilicaMine/Protocol/RoundRobinArbiter.lean` | `arbiter_onehot0`, `arbiter_work_conserving`, `arbiter_starvation_free` | 公平性・作業保存 |
| `SilicaMine/Protocol/Axi4Lite.lean` | `axi_slave_b_stable`, `axi_slave_r_stable`, `axi_slave_write_then_read`, liveness | 5 チャネル・バックプレッシャ |
| `SilicaMine/Approx/UniformQuant.lean` | `uniform_quant_error_bound`, `int4_quant_error_bound`, `int8_quant_error_bound`, `quant_dot_product_error_bound` | 一様量子化・内積誤差 |
| `SilicaMine/Approx/FP8.lean` | `fp8_neg_real`, `fp8_e4m3_round_error_bound` | E4M3 の符号対称性・1 binade の相対誤差 |
| `SilicaMine/Approx/ApproxMul.lean` | `approxMul_error_bound`, `approxMulNat_error`, `approxMulNat_le` | 切り捨て乗算器の Nat 誤差界 |

- `scripts/verify.sh` により `lake build`、`sorry`/`admit` 不在、`#print axioms` 監査を強制。
- `docs/rtl_correspondence.md` は RTL 信号と Lean 状態の**散文的な対応表**であり、機械検証された refinement ではない。
- Geologist/Foreman（Frontier モデル）＋ DeepSeek Miner のループは運用上の鉱山管理であり、**Lean の定理生成・検証を自動化する研究 artifact としては未整備**。

### 2.2 新規性監査（現状の証明はなぜ単独では不足か）

| 現状の定理 | 最近接の既知結果 | 判定 |
|---|---|---|
| `rca_toNat` / `rca_eq_add` | 加算器の関数正しさは ITP/Coq で多数。Kami [R6] はパラメトリック HW を Coq で検証 | **教科書的**。任意幅の実装は工学的価値はあるが定理自体は新規でない |
| `skid_data_integrity` / FIFO / AXI4-Lite | プロトコル検証は広く研究済み。AXI4-Lite の stability/liveness は標準的性質 | **応用・実装の新規性は限定的** |
| `uniform_quant_error_bound` | `|round(x)-x| ≤ 1/2` は数値解析の教科書。Flocq [P52]、Gappa [P53]、FPTaylor [P54] がより一般 | **既知の不等式の再形式化** |
| `fp8_e4m3_round_error_bound` | FloatLib [P35]、FLoPS [P36] が低精度 FP の意味論・演算を大規模に形式化 | **簡略モデル**（NaN 代理値、ブロックなし、内積なし） |
| `approxMul_error_bound` | 切り捨て乗算器の形式検証 [P60]、FV-LIDAC [P43]、cecApprox [P45] | **緩い Nat 界**。tightness・合成・順序回路なし |
| `rtl_correspondence.md` | Rtl2lean [P2]、CircuitProver [P1]、Kami [R6] | **散文であり証明ではない** |
| Geologist/Miner ループ | CircuitProver [P1]、Rtl2lean [P2]、mini-Lean-agent [P25] | **ベンチマーク・自動形式化 artifact がない** |

> 結論: 現状の SilicaMine は「Lean 4 でよく整備された再形式化ライブラリ」であり、DAC/CAV/FMCAD/CPP の新規性主張には、**未開拓の交点**に対する新しい定理・artifact が必要である。

---

## 3. Topic 1: LLM + 形式ハードウェア検証・自動形式化

### 3.1 SVA / RTL アサーション生成

| ID | 論文（英語タイトル） | 会場・年 | リンク | 本調査での位置づけ |
|---|---|---|---|---|
| P5 | HierSVA: A Data Synthesis Pipeline, Dataset, and Benchmark for LLM-Driven Hierarchical Hardware Formal Verification | NeurIPS 2026 | https://arxiv.org/abs/2606.13706 | 階層的 HW 形式検証のデータ合成・ベンチマーク。NeurIPS 採録済み |
| P6 | AssertLLM2: A Comprehensive LLM Benchmark for Assertion Generation from Design Specifications | arXiv 2026 | https://arxiv.org/abs/2605.27472 | 設計仕様→SVA のベンチマーク |
| P7 | From Language to Logic: Bridging LLMs & Formal Representations for RTL Assertion Generation | arXiv 2026 | https://arxiv.org/abs/2604.23100 | 自然言語→形式表現の橋渡し |
| P8 | Automated SVA Generation with LLMs | ISEDA 2026 | https://arxiv.org/abs/2604.11044 | SVA 自動生成 |
| P9 | Robustness of LLM-Generated SystemVerilog Assertions to Semantics-Preserving RTL Transformations | arXiv 2026 | https://arxiv.org/abs/2609.05658 | 意味保存 RTL 変換に対する SVA の頑健性 |
| P10 | A Survey on LLM-Integrated Hardware Design Verification | arXiv 2026 | https://arxiv.org/abs/2610.10580 | LLM 統合 HW 検証のサーベイ |
| P11 | LLM-enabled Behavior Driven Development Workflow for Formally Verified Hardware Designs | arXiv 2026 | https://arxiv.org/abs/2609.15318 | BDD 風ワークフロー |
| P12 | FVEval: Understanding Language Model Capabilities in Formal Verification of Digital Hardware | arXiv 2024 | https://arxiv.org/abs/2410.23299 | LLM の HW 形式検証能力評価 |
| P13 | AssertLLM: Generating Hardware Verification Assertions from Design Specifications via Multi-LLMs | ASPDAC 2025 | https://arxiv.org/abs/2411.14436 | マルチ LLM によるアサーション生成 |
| P14 | AssertionForge: Enhancing Formal Verification Assertion Generation with Structured Representation of Specifications and RTL | LAD 2025 | https://arxiv.org/abs/2503.19174 | 仕様・RTL の構造表現 |
| P15 | SVACoder: Training Specialized LLMs for Hardware Assertion Generation via RTL-Grounded Bidirectional Data Synthesis | DAC 2026 | https://doi.org/10.1145/3770743.3804326 | RTL 接地の双方向データ合成で専用 LLM を訓練 |
| P16 | Are LLMs Ready for Practical Adoption for Assertion Generation? | DATE 2025 | https://doi.org/10.23919/date64628.2025.10992817 | 実運用可能性の実証評価 |
| P18 | Will AI mess my RTL? A snapshot-based approach to verifying AI-written RTL | arXiv 2026 | https://arxiv.org/abs/2611.12712 | AI 生成 RTL のスナップショット検証 |
| P19 | REFORGE: LLM-Assisted RTL Bug Repair with Structured Context and Verification Feedback | DATE 2027 | https://arxiv.org/abs/2611.33748 | 検証フィードバック付き RTL 修復 |
| P20 | Enhancing Word-Level Property Directed Reachability with LLM-Driven Semantic Guidance | arXiv 2026 | https://arxiv.org/abs/2609.30131 | LLM による PDR の語レベル誘導 |

**所見.** 2024–2026 の主流は「仕様→SVA」「RTL→修復」「LLM→PDR 誘導」であり、評価は **AssertionBench / FVEval / HierSVA / AssertLLM2** に集約されつつある。ここは既に混雑しており、単独の SVA 生成改善では新規性が通りにくい。一方、**アサーション＝ブール性質**を超えた「誤差上界」の生成は空白である。

### 3.2 LLM + Lean 4 定理証明システム／ベンチマーク

| ID | 論文（英語タイトル） | 会場・年 | リンク | 本調査での位置づけ |
|---|---|---|---|---|
| P21 | LeanDojo: Theorem Proving with Retrieval-Augmented Language Models | NeurIPS 2023 (D&B, oral) | https://arxiv.org/abs/2306.15626 | Lean の検索拡張 LLM 証明。基盤 |
| P22 | Autoformalization with Large Language Models | arXiv 2022 | https://arxiv.org/abs/2205.12615 | 自然言語数学→形式仕様の自動化 |
| P23 | Formal Mathematical Reasoning: A New Frontier in AI | arXiv 2024 | https://arxiv.org/abs/2412.16075 | AI4Math の位置づけ |
| P24 | LeanDojo-v2: A Comprehensive Library for AI-Assisted Theorem Proving in Lean | NeurIPS 2026 Math-AI Workshop | https://arxiv.org/abs/2611.09048 | データ抽出・LLM フィードバック・評価の統合 |
| P25 | Do Theorem Provers Need Theorem-Proving Agents? mini-Lean-agent: A Coding-Agent Baseline for Lean | NeurIPS 2026 Workshop | https://arxiv.org/abs/2610.17331 | 汎用 coding agent の Lean ベースライン |
| P26 | claimcheck: Measuring and Improving Specification Faithfulness | arXiv 2026 | https://arxiv.org/abs/2610.17358 | **仕様の忠実性**を測る。誤差仕様にも直結 |
| P27 | ITPEval: Benchmarking Formal Translation Across Interactive Theorem Provers | arXiv 2026 | https://arxiv.org/abs/2607.19407 | ITP 間の形式翻訳ベンチマーク |
| P28 | AutoformBench: A Lean Formalization Benchmark for Advanced Mathematics | arXiv 2026 | https://arxiv.org/abs/2611.33165 | 高度数学の Lean 形式化ベンチマーク |
| P29 | ProofNet: Autoformalizing and Formally Proving Undergraduate-Level Mathematics | arXiv 2023 | https://arxiv.org/abs/2302.12433 | 学部数学の autoformalization |
| P30 | Goedel-Prover: A Frontier Model for Open-Source Automated Theorem Proving | arXiv 2025 | https://arxiv.org/abs/2502.07640 | オープンソース ATP のフロンティア |
| P31 | Kimina-Prover Preview: Towards Large Formal Reasoning Models with Reinforcement Learning | arXiv 2025 | https://arxiv.org/abs/2504.11354 | RL による大規模形式推論 |
| P32 | Goedel-Prover-V2: Scaling Formal Theorem Proving with Scaffolded Data Synthesis and Self-Correction | arXiv 2025 | https://arxiv.org/abs/2508.03613 | データ合成・自己修正による scaling |

**所見.** LLM 証明器の性能向上は急速だが、ベンチマークは **数学（miniF2F/ProofNet/AutoformBench）** に偏っている。**ハードウェア誤差仕様**のベンチマークは存在しない。P26 の「仕様忠実性」は、SilicaMine が「誤差仕様が意図通りか」を検証する上で重要な概念的武器になる。

### 3.3 ハードウェア自動形式化（auto-formalization）

| ID | 論文（英語タイトル） | 会場・年 | リンク | 本調査での位置づけ |
|---|---|---|---|---|
| P1 | CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification | arXiv 2026 | https://arxiv.org/abs/2607.27259 | **最も近い先行研究**。Lean 4 エージェント＋回路証明ライブラリ |
| P2 | Rtl2lean: Automated RTL-to-Lean Translation with Hierarchical Theorem Generation and Lemma Reuse | arXiv 2026 | https://arxiv.org/abs/2607.16855 | RTL→Lean 翻訳＋階層定理生成 |
| P3 | CktFormalizer: Autoformalization of Natural Language into Circuit Representations | arXiv 2026 | https://arxiv.org/abs/2605.07782 | 自然言語→回路表現 |
| P4 | Autoformalizing Memory Specifications with Agents | arXiv 2026 | https://arxiv.org/abs/2605.00058 | メモリ仕様のエージェント自動形式化 |
| P17 | Natural Synthesis: Outperforming Reactive Synthesis Tools with Large Reasoning Models | arXiv 2026 | https://arxiv.org/abs/2605.15131 | 論理仕様→回路の reactive synthesis |

**所見.** CircuitProver [P1] と Rtl2lean [P2] が SilicaMine の直接の競合である。両者は **機能正しさ（functional correctness）** と **有限回路／有限ベンチマーク** に焦点を置く。SilicaMine が勝てる差分は、(a) `∀ W` / `∀ t` の**普遍量化**、(b) **定量誤差界**、(c) **近似演算を含むデータパス**、(d) **仕様忠実性の監査**である。

---

## 4. Topic 2: 量子化・低精度・近似演算の形式検証

### 4.1 近似演算ハードウェアの形式検証（組合せ回路・等価性）

| ID | 論文（英語タイトル） | 会場・年 | リンク | 本調査での位置づけ |
|---|---|---|---|---|
| P43 | FV-LIDAC: Formally Verified Library of Input Data Aware Approximate Arithmetic Circuits | ACM TODAES 2025 | https://doi.org/10.1145/3744710 | 入力データ依存の近似演算回路ライブラリを形式検証 |
| P44 | FARAD: Automated Formal Verification of Approximate Restoring Array Dividers | VLSID 2025 | https://doi.org/10.1109/vlsid64188.2025.00021 | 近似除算器の自動形式検証 |
| P45 | cecApprox: Enabling Automated Combinational Equivalence Checking for Approximate Circuits | IEEE TCAS-I 2024 | https://doi.org/10.1109/tcsi.2024.3388256 | 近似回路の組合せ等価性検査 |
| P46 | Correct and Verify—CAV: Exploiting Binary Decision Diagrams to Enable Formal Verification of Approximate Adders With Correct Carry Bits | IEEE TCAS-I 2024 | https://doi.org/10.1109/tcsi.2024.3509013 | BDD による近似加算器検証 |
| P47 | Polynomial Formal Verification of Approximate Adders | DSD 2022 | https://doi.org/10.1109/dsd57027.2022.00107 | 多項式時間の近似加算器検証 |
| P48 | On Automating Proofs of Multiplier Adder Trees using the RTL Books | ACL2 2025 | https://arxiv.org/abs/2507.19010 | ACL2 RTL books による乗算器加算木の自動証明 |
| P49 | QVIP: An ILP-based Formal Verification Approach for Quantized Neural Networks | ASE 2022 | https://doi.org/10.1145/3551349.3556916 | 量子化 NN の ILP 形式検証 |
| P50 | Formal Verification of Quantized Neural Network | AFROS 2024 | https://doi.org/10.1109/afros62115.2024.11037165 | 量子化 NN の SMT 検証 |
| P60 | Formal Verification of Truncated Multipliers Using Algebraic Approach and Re-Synthesis | ISVLSI 2017 | https://doi.org/10.1109/isvlsi.2017.79 | 切り捨て乗算器の代数的検証（基礎） |
| P61 | VeSCMul: Verified Implementation of S-C-Rewriting for Multiplier Verification | LNCS 2024 | https://doi.org/10.1007/978-3-031-57246-3_19 | 乗算器検証の verified S-C rewriting |
| P62 | On the Systematic Creation of Faithfully Rounded Commutative Truncated Booth Multipliers | ARITH 2024 | https://doi.org/10.1109/arith61463.2024.00027 | 忠実丸め切り捨て Booth 乗算器の系統的生成 |

**所見.** ここは「**回路の等価性／誤差が所与の定数以下**」を SAT/BDD/代数で証明する研究が中心である。**任意幅のパラメトリック証明**、**順序回路の累積誤差**、**量子化との相互作用**は手薄い。P43 はライブラリ化の点で最も近いが、対象は組合せ近似演算回路であり、シストリックアレイやアキュムレータの時系列誤差ではない。

### 4.2 定理証明器による浮動小数点・誤差解析

| ID | 論文（英語タイトル） | 会場・年 | リンク | 本調査での位置づけ |
|---|---|---|---|---|
| P35 | FloatLib: Verified Floating-Point Arithmetic in Lean | arXiv 2026 | https://arxiv.org/abs/2609.19352 | Lean 4 の任意精度・検証済み浮動小数点ライブラリ |
| P36 | FLoPS: Semantics, Operations, and Properties of P3109 Floating-Point Representations in Lean | arXiv 2026 | https://arxiv.org/abs/2602.15965 | 低精度 FP（P3109）の Lean 意味論 |
| P37 | TorchLean: Formalizing Neural Networks in Lean | arXiv 2026 | https://arxiv.org/abs/2602.22631 | NN の Lean 形式化 |
| P38 | Proving LLM-Generated GPU Kernels Correct and Safe: Floating-Point Verification in Lean and VerCors | arXiv 2026 | https://arxiv.org/abs/2610.24548 | LLM 生成 GPU カーネルの FP 検証 |
| P39 | Formally Verified Synthesizable Floating-Point Data Types in ARCH HDL | arXiv 2026 | https://arxiv.org/abs/2607.23715 | FP32/BF16 の合成可能データ型を形式検証 |
| P40 | Automatic Verification of Floating-Point Accumulation Networks | LNCS 2025 | https://doi.org/10.1007/978-3-031-98682-6_12 | 浮動小数点アキュムレーションネットワークの自動検証 |
| P41 | Providing Accuracy Guarantees for the Fixed-Point Emulation of Matrix Multiplication | arXiv 2026 | https://arxiv.org/abs/2611.19008 | 固定小数点 GEMM エミュレーションの精度保証 |
| P42 | Zonotopic Analysis of Quantization Error in Neural Networks | arXiv 2026 | https://arxiv.org/abs/2611.24648 | 量子化誤差のゾノトープ抽象解釈 |
| P51 | A Verified Certificate Checker for Finite-Precision Error Bounds in Coq and HOL4 | FMCAD 2018 | https://doi.org/10.23919/fmcad.2018.8603019 | Coq/HOL4 の有限精度誤差証明チェッカ（基礎） |
| P52 | Flocq: A Unified Library for Proving Floating-Point Algorithms in Coq | ARITH 2011 | https://doi.org/10.1109/arith.2011.40 | Coq 浮動小数点ライブラリ（基礎） |
| P53 | Certification of bounds on expressions involving rounded operators | ACM TOMS 2010 | https://doi.org/10.1145/1644001.1644003 | Gappa の理論的基礎（基礎） |
| P54 | Rigorous Estimation of Floating-Point Round-Off Errors with Symbolic Taylor Expansions | ACM TOPLAS 2018 | https://doi.org/10.1145/3230733 | FPTaylor（基礎） |
| P55 | A Coq Formalization of Digital Filters | LNCS 2018 | https://doi.org/10.1007/978-3-319-96812-4_8 | ディジタルフィルタの Coq 形式化（基礎） |
| P59 | Auto-active Verification of Floating-point Programs via Nonlinear Real Provers | arXiv 2022 | https://arxiv.org/abs/2207.00921 | 非線形実数 prover による FP プログラム検証 |

**所見.** Lean 4 側は FloatLib [P35] と FLoPS [P36] が強力で、「表現・演算・基本的性質」は既に抑えられている。したがって SilicaMine が **FP8 の符号対称性や 1 binade の丸め界**を再証明しても新規性はない。差分は **「ブロック共有指数を含む誤差の合成」** と **「ハードウェア順序回路への持ち込み」** である。P40 はアキュムレーションネットワークの自動検証だが、Lean ではなく、任意幅 HW の refinement でもない。

### 4.3 低精度フォーマット（FP8 / MXFP8 / BF16）

| ID | 論文（英語タイトル） | 会場・年 | リンク | 本調査での位置づけ |
|---|---|---|---|---|
| P33 | FP8 Formats for Deep Learning | arXiv 2022 | https://arxiv.org/abs/2209.05433 | E4M3/E5M2 の産業仕様 |
| P34 | Microscaling Data Formats for Deep Learning | arXiv 2023 | https://arxiv.org/abs/2310.10537 | MXFP8/MXINT8 などのブロックスケール仕様 |
| P56 | ApproxTrain: Fast Simulation of Approximate Multipliers for DNN Training and Inference | arXiv 2022 | https://arxiv.org/abs/2209.04161 | 近似乗算器の高速シミュレーション（形式検証ではない） |
| P57 | Verification of Compiler-to-Accelerator Mappings for Machine Learning Accelerators | arXiv 2026 | https://arxiv.org/abs/2609.30651 | ML アクセラレータのマッピング検証 |
| P58 | SentryWard: Formal Verification of Warp-Specialized GPU Kernels | arXiv 2026 | https://arxiv.org/abs/2611.33817 | warp-specialized GPU カーネルの形式検証 |

**所見.** FP8/MX の**仕様**は P33/P34 で与えられているが、**MX の共有指数に由来する誤差結合**を形式化した論文は、本調査のクエリ範囲では確認できなかった。BF16 は P39 が合成可能データ型として形式化している。ここが最大の空白である。

---

## 5. Research Gap & Novelty Matrix

### 5.1 ランキング表

| Rank | 鉱脈 | 最近接先行研究 | 正確なギャップ | 目標定理・成果物 | なぜ現状の SilicaMine では新規性がないか |
|---|---|---|---|---|---|
| 1 | **MXFP8/MXINT8 ブロックスケール誤差理論** | P33, P34, P35, P36, P42 | 共有 E8M0 指数による誤差結合を扱う形式理論がない。既存は「要素ごと独立スケール」か「表現・演算」まで | `mx_block_scale_error`, `mx_dot_error_bound`, `mx_saturation_tight`; `SilicaMine/Approx/MXFP8.lean` | `FP8.lean` は単一 E4M3 コードのみ。`UniformQuant.lean` は単一実スケール `s` で、ブロック共有指数・max 要素選択・飽和の結合がない |
| 2 | **近似シストリックアレイの end-to-end 誤差界** | P43, P44, P45, P46, P47, P60 | 組合せ回路の等価性は多いが、PE アレイ・累算・飽和・バックプレッシャを跨ぐ時系列誤差界がない | `systolic_mac_error_bound`, `systolic_error_decomposition`, `systolic_tightness`; Lean モデル＋`rtl/systolic_array.sv` | `ApproxMul.lean` はスカラー・組合せ・Nat の不等式。配列・サイクル・アキュムレータ・飽和がない |
| 3 | **近似 refinement relation（RTL↔Lean）** | P1, P2, P3, P4, R6 | 既存の RTL↔Lean は関数等価／有限ベンチマーク。`|impl-spec| ≤ ε` の合成的 refinement がない | `ApproxRefines`, `approxRefines_trans`, `approxRefines_seq`, `approxRefines_feedback`; `SilicaMine/Core/ApproxRefinement.lean` | `rtl_correspondence.md` は散文の対応表。`ApproxMul_error_bound` は回路間関係ではなく値の不等式 |
| 4 | **LLM による「誤差仕様」自動形式化ベンチマーク** | P1, P2, P12, P13, P24, P25, P26 | 既存 LLM HW 形式化は機能性質／SVA。定量誤差仕様の生成・忠実性監査・幅/サイクル汎化を測る benchmark がない | `SilicaMineBench`（30–50 タスク）、`error_spec_mutation_adequate`、Geologist/Foreman/Miner プロトコル | 現状は手書き証明のみ。自動形式化パイプライン、ベンチマーク、仕様忠実性監査、汎化テストがない |
| 5 | **飽和アキュムレータ＋確率的丸めの非有界サイクル誤差界** | P40, P41, P42, P51, P54 | 直線コード／固定順序の解析はあるが、有限幅・飽和・stall を含む順序回路の非有界サイクル誤差界はない | `satAcc_error_bound`, `satAcc_overflow_penalty`, `sr_unbiased`, `stall_invariance`; `SilicaMine/Approx/SaturatingAccum.lean` | `quant_dot_product_error_bound` は単発の Finset 和。アキュムレータ幅・飽和・サイクル・stall がない |

### 5.2 鉱脈 1: MXFP8/MXINT8 ブロックスケール誤差理論（Rank 1）

**概要.** MX（Microscaling）形式は、ブロックごとに共有される E8M0 指数（スケール）と、要素ごとの低精度仮数（FP8 E4M3 など）からなる。共有指数はブロック内の最大絶対値で決まるため、**要素誤差がブロック全体のダイナミックレンジに結合**する。この結合を Lean 4 で厳密に扱い、ブロックサイズ `k`・仮数ビット数・飽和の関数として内積誤差上界を与える。

**最近接先行研究.**
- FP8 の産業仕様 [P33]、MX の産業仕様 [P34]。
- Lean 4 の低精度 FP 意味論 [P36]（P3109）、任意精度 FP ライブラリ [P35]。
- 量子化誤差の抽象解釈 [P42]、固定小数点 GEMM の精度保証 [P41]。

**正確なギャップ.** 既存の量子化誤差界は「各要素に独立なスケール `s`」を仮定する。MX では `s_block = 2^{floor(log2(max_j |x_j|)) - emax}` であり、**max 選択・floor・共有**が誤差を結合する。この結合を明示的に扱う定理は見つからない。さらに、E8M0 の飽和（最大指数超過）と、FP8 要素の飽和・非正規化を含む**同時誤差**は未開拓である。

**目標定理（提案、未実装）.**
```lean
-- ブロック共有指数の選択と量子化
def mxScale (k : Nat) (x : Fin k → ℝ) : ℤ := ...
def mxQuantize (p k : Nat) (x : Fin k → ℝ) : Fin k → BitVec 8 := ...

-- 1) 共有指数誤差: スケールは 2 の冪なので丸め誤差を持たない
theorem mx_scale_pow2 (k : Nat) (x : Fin k → ℝ) :
    ∃ e : ℤ, mxScale k x = e ∧ ...

-- 2) ブロック内要素誤差はブロック最大値に相対的
theorem mx_block_scale_error
    (p k : Nat) (hk : 0 < k) (x : Fin k → ℝ) (hx : ∀ i, x i ≠ 0) :
    ∀ i, |mxDequant p (mxQuantize p k x) i - x i|
      ≤ (2 : ℝ) ^ (-(p : ℤ)) * (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨0, by omega⟩) (fun j => |x j|)) := ...

-- 3) ブロック内積の誤差上界（要素丸め＋共有指数＋飽和）
theorem mx_dot_error_bound
    (p k N : Nat) (hk : 0 < k) (x y : Fin N → Fin k → ℝ) :
    |∑ i, mxDot p k (x i) (y i) - ∑ i, ∑ j, x i j * y i j|
      ≤ mxErrorCoeff p k * (∑ i, ∑ j, |x i j * y i j|) + mxSatPenalty p k := ...

-- 4) 界の tightness（達成入力を構成）
theorem mx_dot_error_tight ... : ∃ x y, ... = ... := ...
```

**成果物.** `SilicaMine/Approx/MXFP8.lean`（E8M0 + E4M3 の全コード意味論、NaN/Inf/非正規化を含む）、`MXFP8Dot.lean`（ブロック内積）、`MXFP8Tight.lean`（tightness）、RTL `rtl/mxfp8_dot.sv` との対応、ベンチマークタスク。

**なぜ現状では新規性がないか.** 現行 `FP8.lean` は 8 bit の E4M3 を単独で解釈し、NaN を有限代理値で置き換え、ブロック共有指数を持たない。`UniformQuant.lean` の `quantize s x` は単一の実数 `s` を前提とし、`max_j |x_j|` に依存するデータ依存スケールを扱えない。したがって、現行の `fp8_e4m3_round_error_bound` と `uniform_quant_error_bound` を組み合わせても MX の誤差は出ない。

**想定 venue.** DAC（設計・産業 impact）、CAV（理論・artifact）、FMCAD（検証）。DAC では「MXFP8 MAC の初の機械検証済み誤差界」、CAV では「ブロック共有指数の誤差代数」を前面に出す。

**リスク.** E8M0 の仕様解釈（floor vs round、最大指数の定義）が実装ごとに異なる。OCP MX 仕様の該当版を固定し、複数解釈をパラメータ化する必要がある。

---

### 5.3 鉱脈 2: 近似シストリックアレイの end-to-end 誤差界（Rank 2）

**概要.** 重み定常型シストリックアレイの各 PE が近似乗算器・近似加算器・有限幅アキュムレータを持ち、`valid/ready` でストールする状況を Lean 4 でモデル化し、**任意の配列サイズ `N`、任意の時刻 `T`、任意の幅 `W`** に対して、出力と厳密内積の差を上界する。誤差を「乗算器項＋加算器項＋飽和項」に分解し、各項が再利用可能な補題になるようにする。

**最近接先行研究.**
- 組合せ近似回路の形式検証 [P43]–[P47]、[P60]。
- 近似乗算器のシミュレーション [P56]。
- 浮動小数点アキュムレーションネットワークの自動検証 [P40]。
- ML アクセラレータのマッピング検証 [P57]、GPU カーネル検証 [P58]。

**正確なギャップ.** 既存研究は (a) 1 個の組合せ回路の等価性、または (b) 直線コードの数値解析、のいずれかである。**PE 間のデータ移動・累算順序・有限幅飽和・バックプレッシャ**を同時に扱い、`∀ N, ∀ T` で誤差を保証する定理は見つからない。特に「ストールが数学的な和を変えない」ことと「飽和が誤差を単調に増やさない」ことの証明は、ハードウェア検証と数値解析の交差領域である。

**目標定理（提案、未実装）.**
```lean
-- 近似 PE とアレイの状態遷移
def peStep (W : Nat) (s : PEState W) (a b : BitVec W) : PEState W := ...
def systolicRun (W N T : Nat) (x w : Fin T → Fin N → BitVec W) : BitVec (2*W) := ...

-- 1) 誤差分解: 乗算・加算・飽和の各項に分ける
theorem systolic_error_decomposition
    (W N T : Nat) (x w : Fin T → Fin N → ℝ) :
    systolicError W N T x w
      = mulErrorTerm W N T x w + addErrorTerm W N T x w + satErrorTerm W N T x w := ...

-- 2) end-to-end 上界
theorem systolic_mac_error_bound
    (W N T : Nat) (hN : 0 < N) (hT : 0 < T)
    (x w : Fin T → Fin N → ℝ) (hx : ∀ i j, |x i j| ≤ Mx) (hw : ∀ i j, |w i j| ≤ Mw) :
    |systolicOutput W N T x w - ∑ i, ∑ j, x i j * w i j|
      ≤ (T : ℝ) * ((T : ℝ) * εmul W + εadd W) + εsat W := ...

-- 3) ストール不変性: valid/ready の stall は数学的和を変えない
theorem systolic_stall_invariance
    (W N T : Nat) (stall : Fin T → Bool) ... :
    systolicOutputWithStall W N T stall x w = systolicOutput W N T x w := ...

-- 4) tightness: 界を達成する入力の存在
theorem systolic_error_tight ... : ∃ x w, |...| = bound := ...
```

**成果物.** `SilicaMine/Approx/SystolicArray.lean`（PE・アレイ・制御）、`SystolicError.lean`（分解・上界・tightness）、`SystolicRefinement.lean`（RTL↔Lean）、`rtl/systolic_array.sv`、DAC artifact（Lean 証明＋RTL＋評価スクリプト）。

**なぜ現状では新規性がないか.** 現行 `ApproxMul.lean` の `approxMul_error_bound` は 1 個のスカラー乗算器の `Nat` 値に対する界であり、配列・累算・サイクル・飽和を含まない。`quant_dot_product_error_bound` は `Fin N → ℝ` の単発内積で、ハードウェア状態も `T` も登場しない。したがって「SilicaMine は既に近似演算を証明している」とは言えても、「シストリックアレイを証明している」とは言えない。

**想定 venue.** DAC（アーキテクチャ＋検証）、ICCAD（設計）、CAV（理論）。DAC では「近似アクセラレータの初の end-to-end 機械検証」、CAV では「誤差分解の合成性」を強調。

**リスク.** アレイのデータフロー（weight-stationary / output-stationary）を固定しないと定理が肥大化する。まず weight-stationary、`N` は 2 の冪、`T` は任意、という制限版から始め、後に一般化するのが現実的。

---

### 5.4 鉱脈 3: 近似 refinement relation（RTL↔Lean）（Rank 3）

**概要.** 通常の refinement は `impl = spec`（観測等価）だが、近似演算では `|impl - spec| ≤ ε` を許す**誤差付き refinement** が必要である。これを `SeqCircuit` 上の関係として定義し、直列・並列・フィードバック合成で `ε` がどのように伝播するかを証明する。これにより、近似 IP の証明をモジュール単位で再利用できる。

**最近接先行研究.**
- Lean 4 の RTL 自動形式化 [P1], [P2], [P3], [P4]。
- Coq のパラメトリック HW 検証 Kami [R6]。
- SilicaMine 自身の `docs/rtl_correspondence.md`（散文）。

**正確なギャップ.** 既存の RTL↔Lean 対応は「関数等価」または「有限ベンチマークでの一致」であり、**誤差を許す関係**ではない。また、誤差付き関係の**合成性**（直列に繋いだときに `ε` が加算されるか、乗算されるか）を機械検証した研究は見つからない。これは CPP/FMCAD 向きの基礎的貢献である。

**目標定理（提案、未実装）.**
```lean
-- 誤差付き refinement: すべての時刻・入力列で観測値の差が ε 以下
def ApproxRefines (ε : ℝ) (impl spec : SeqCircuit) : Prop :=
  ∀ (t : Nat) (inp : Stream), |impl.obs t inp - spec.obs t inp| ≤ ε

-- 1) 推移性（ε の三角不等式）
theorem approxRefines_trans {ε₁ ε₂ : ℝ} {a b c : SeqCircuit}
    (hab : ApproxRefines ε₁ a b) (hbc : ApproxRefines ε₂ b c) :
    ApproxRefines (ε₁ + ε₂) a c := ...

-- 2) 直列合成: 誤差は入力ゲインで増幅される
theorem approxRefines_seq {ε₁ ε₂ L : ℝ} {a b c : SeqCircuit}
    (hab : ApproxRefines ε₁ a b) (hbc : ApproxRefines ε₂ b c)
    (hL : Lipschitz c L) :
    ApproxRefines (ε₁ + L * ε₂) (seq a c) (seq b c) := ...

-- 3) 並列合成: 最大値
theorem approxRefines_par {ε₁ ε₂ : ℝ} {a b c d : SeqCircuit}
    (hab : ApproxRefines ε₁ a b) (hcd : ApproxRefines ε₂ c d) :
    ApproxRefines (max ε₁ ε₂) (par a c) (par b d) := ...

-- 4) フィードバック: 縮小写像条件で誤差が有界
theorem approxRefines_feedback {ε L : ℝ} (hL : L < 1) ... :
    ApproxRefines (ε / (1 - L)) (feedback a) (feedback b) := ...

-- 5) 切り捨て乗算器のインスタンス
theorem truncMul_approxRefines (W K : Nat) :
    ApproxRefines ((2^W : ℝ) * 2^K + 2^(2*K)) (truncMulCircuit W K) (exactMulCircuit W) := ...
```

**成果物.** `SilicaMine/Core/ApproxRefinement.lean`（関係・合成定理）、`SilicaMine/Approx/TruncMulRefinement.lean`（インスタンス）、`docs/rtl_correspondence.md` の機械検証版、CPP/FMCAD artifact。

**なぜ現状では新規性がないか.** `rtl_correspondence.md` は「RTL の `always_ff` と Lean の `next` が対応する」と散文で主張するだけで、機械検証された関係ではない。`ApproxMul_error_bound` は回路間の関係ではなく、`toNat` の値に対する不等式である。したがって「RTL と Lean モデルの近似 refinement」は現状存在しない。

**想定 venue.** CPP（証明付きプログラミング）、FMCAD（形式的検証）、ITP（対話的定理証明）。CPP では「誤差付き refinement の圏論的／合成的性質」、FMCAD では「RTL 検証への応用」を強調。

**リスク.** `SeqCircuit` の観測関数 `obs` の設計が重要。ストリーム全体の `L∞` 誤差にするか、各時刻の誤差にするかで合成定理の形が変わる。まず `L∞`（各時刻）で定義し、フィードバックは縮小写像を仮定するのが安全。

---

### 5.5 鉱脈 4: LLM による「誤差仕様」自動形式化ベンチマーク（Rank 4）

**概要.** Frontier モデルの Geologist が自然言語の設計仕様と RTL から**定量誤差仕様**（例: 「INT8 MAC の出力誤差は `T * (s/2) * ...` 以下」）を生成し、Foreman が Lean の定理文に落とし、DeepSeek Miner が証明を埋める。単に証明が通るかではなく、**仕様が意図通りか（faithfulness）**、**バグを持つ RTL 変異体で定理が反例を持つか（mutation adequacy）**、**`W+1` や `t+1` に汎化するか**を評価する。

**最近接先行研究.**
- CircuitProver [P1]（agentic Lean 4、回路証明ライブラリ）。
- Rtl2lean [P2]（RTL→Lean、階層定理生成）。
- FVEval [P12]、AssertLLM [P13]（LLM の HW 形式検証能力）。
- LeanDojo-v2 [P24]、mini-Lean-agent [P25]（Lean エージェント基盤）。
- claimcheck [P26]（仕様忠実性）。

**正確なギャップ.** 既存の LLM HW 形式化は (a) 機能性質・SVA、(b) 有限ベンチマーク、(c) 証明成功を報酬、に偏る。**定量誤差仕様**の生成、**誤差仕様の忠実性監査**、**任意幅・任意サイクルへの汎化テスト**を組み合わせた benchmark は存在しない。また、Geologist/Foreman/Miner のような**役割分離**と、kernel-checked acceptance を伴うプロトコルの研究は見当たらない。

**目標成果物.**
- `SilicaMineBench`: 30–50 タスク。各タスクは (i) 自然言語仕様、(ii) パラメトリック RTL、(iii) Lean の参照定理文、(iv) 隠れた証明、(v) 変異体（バグ RTL）からなる。カテゴリ: RCA/プレフィックス加算器、切り捨て乗算器、INT4/INT8 MAC、FP8 E4M3 内積、MXFP8 ブロック内積、飽和アキュムレータ、シストリックアレイ。
- 評価指標: compile rate、proof success@k、axiom purity（`#print axioms` で `sorryAx` 不在）、proof reuse rate、faithfulness score（claimcheck 風）、mutation adequacy、`W+1`/`t+1` 汎化率。
- プロトコル: Geologist（仕様読解・誤差分解の提案）→ Foreman（Lean 定理文・補題分割・予算管理）→ Miner（タクティクス探索）。失敗時は Foreman が補題を分割し、Geologist が仕様を改訂する。

**目標定理（提案、未実装）.**
```lean
-- ベンチマークのメタ性質（Lean 外の評価でも可）
-- 1) 変異体 adequacy: 生成定理は、少なくとも 1 つのバグ変異体で偽になる
theorem error_spec_mutation_adequate
    (task : Task) (mutants : List RTL) :
    ∀ m ∈ mutants, ∃ inp, ¬ task.spec (m.eval inp) := ...

-- 2) 汎化: W で証明された定理が W+1 でも閉じる
theorem error_spec_width_generalizes (task : Task) :
    task.proofAt W → task.proofAt (W+1) := ...
```

**なぜ現状では新規性がないか.** SilicaMine には現時点で自動形式化パイプラインもベンチマークもない。Geologist/Foreman/Miner は運用上の役割であり、**研究 artifact としてのインターフェース・評価プロトコル・再現可能なタスクセット**が未定義である。既存の手書き証明は「LLM ができること」の存在証明にはなるが、「LLM が誤差仕様を正しく形式化できるか」の証拠にはならない。

**想定 venue.** CAV（artifact evaluation 付き）、FMCAD（LLM＋検証）、NeurIPS D&B（ベンチマーク）。CAV/FMCAD では「仕様忠実性＋変異体 adequacy」を前面に出すと、単なる性能比較と差別化できる。

**リスク.** LLM の性能評価はモデル更新で陳腐化する。ベンチマークとプロトコルを主貢献にし、特定モデルのスコアは従とする。また、ライセンスの明確な RTL のみを使う。

---

### 5.6 鉱脈 5: 飽和アキュムレータ＋確率的丸めの非有界サイクル誤差界（Rank 5）

**概要.** 有限幅アキュムレータは、加算のたびに丸めと飽和（クリッピング）を起こす。飽和は非線形であり、通常の線形誤差解析では扱いにくい。これを Lean 4 でモデル化し、`∀ W, ∀ T` で「丸め項＋飽和項」の上界を与える。さらに、確率的丸め（stochastic rounding）の不偏性を Mathlib の確率論で証明する。

**最近接先行研究.**
- 浮動小数点アキュムレーションネットワーク [P40]。
- 固定小数点 GEMM の精度保証 [P41]。
- 量子化誤差のゾノトープ解析 [P42]。
- Coq/HOL4 の有限精度誤差チェッカ [P51]、FPTaylor [P54]。
- Coq ディジタルフィルタ [P55]。

**正確なギャップ.** 既存研究は (a) 直線コードの丸め誤差、(b) 固定順序のアキュムレーション、(c) 飽和を無視または緩い上界で処理、のいずれかである。**有限幅・飽和・可変サイクル（stall）を同時に扱い、tightness まで示す**研究は見つからない。特に「飽和が発生しても誤差が有界であるための十分条件」を、入力の動的レンジと `T` の関数として与えることは実用的である。

**目標定理（提案、未実装）.**
```lean
-- 飽和付きアキュムレータ
def satAdd (W : Nat) (a b : BitVec W) : BitVec W := ...
def satAcc (W : Nat) : Nat → (Fin T → ℝ) → ℝ := ...

-- 1) 丸め＋飽和の上界
theorem satAcc_error_bound
    (W T : Nat) (x : Fin T → ℝ) (M : ℝ)
    (hx : ∀ i, |x i| ≤ M) :
    |satAcc W T x - ∑ i, x i|
      ≤ (T : ℝ) * (2 : ℝ) ^ (-(W : ℤ)) + overflowPenalty W T M := ...

-- 2) 飽和が発生しない十分条件
theorem satAcc_no_overflow
    (W T : Nat) (x : Fin T → ℝ) (M : ℝ)
    (hx : ∀ i, |x i| ≤ M) (hT : (T : ℝ) * M ≤ (2 : ℝ) ^ (W - 1)) :
    satAcc W T x = ∑ i, x i := ...

-- 3) tightness: 界を達成する入力
theorem satAcc_error_tight ... : ∃ x, |satAcc W T x - ∑ i, x i| = bound := ...

-- 4) 確率的丸めの不偏性（Mathlib の確率論）
theorem stochastic_round_unbiased (x : ℝ) (hx : ...) :
    ∫ ω, stochasticRound x ω ∂μ = x := ...

-- 5) stall 不変性: valid/ready の stall は和を変えない
theorem satAcc_stall_invariance ... : satAccWithStall W T stall x = satAcc W T x := ...
```

**成果物.** `SilicaMine/Approx/SaturatingAccum.lean`（飽和演算・誤差界・tightness）、`StochasticRounding.lean`（不偏性）、`SaturatingAccumRefinement.lean`（RTL↔Lean）、CAV/FMCAD artifact。

**なぜ現状では新規性がないか.** `quant_dot_product_error_bound` は `Fin N → ℝ` の 1 回の `Finset.sum` に対する界で、アキュムレータのビット幅・飽和・サイクルが存在しない。`ApproxMul.lean` も組合せ値の界である。したがって「飽和アキュムレータの非有界サイクル誤差界」は現状に存在しない。

**想定 venue.** CAV、FMCAD、DATE。CAV では「飽和を含む誤差代数と tightness」、DATE では「AI アクセラレータの精度保証」を強調。

**リスク.** 確率的丸めの不偏性は、確率空間と可測性の形式化コストが高い。まず決定的な round-to-odd / round-to-nearest の誤差界を完成させ、確率的丸めは follow-up にするのが現実的。

---

## 6. 出版戦略と評価計画

### 6.1 Venue fit

| 鉱脈 | 第一候補 | 第二候補 | 主要な主張 |
|---|---|---|---|
| MXFP8 誤差理論 | DAC | CAV | 初の MX ブロックスケール誤差の機械検証 |
| 近似シストリックアレイ | DAC | ICCAD | 初の end-to-end 近似アクセラレータ誤差界 |
| 近似 refinement | CPP | FMCAD | 誤差付き refinement の合成理論 |
| LLM 誤差仕様 benchmark | CAV (artifact) | FMCAD / NeurIPS D&B | 仕様忠実性＋変異体 adequacy 付き benchmark |
| 飽和アキュムレータ | CAV | FMCAD / DATE | 飽和を含む非有界サイクル誤差界 |

### 6.2 評価ベースライン

- **形式検証系**: FV-LIDAC [P43]、cecApprox [P45]、Correct-and-Verify—CAV [P46]、Polynomial FV [P47] との比較。ただしこれらは組合せ回路なので、比較は「表現力（順序回路・任意幅）」「証明の再利用性」「tightness」で行う。
- **誤差解析系**: Gappa [P53]、FPTaylor [P54]、Flocq [P52]、P40、P41 との比較。比較軸は「ハードウェア状態を含むか」「任意幅か」「飽和を含むか」「機械検証か」。
- **LLM 系**: CircuitProver [P1]、Rtl2lean [P2]、FVEval [P12]、AssertLLM [P13]、LeanDojo-v2 [P24]、mini-Lean-agent [P25]。比較軸は「機能性質 vs 誤差仕様」「有限 vs 任意幅/任意サイクル」「仕様忠実性の監査」「axiom purity」。

### 6.3 最小実行可能な最初の一歩

1. **MXFP8 の意味論**を `SilicaMine/Approx/MXFP8.lean` に実装（E8M0 + E4M3、NaN/Inf/非正規化を含む）。まず `mx_scale_pow2` と `mx_block_scale_error` を証明。
2. **1 ブロック内積**の誤差界 `mx_dot_error_bound`（`k=32` 固定）を証明。次に任意 `k` に一般化。
3. **RTL 対応** `rtl/mxfp8_dot.sv` を作り、`docs/rtl_correspondence.md` に機械検証可能な形で追記。
4. **ベンチマーク** `SilicaMineBench` の最初の 5 タスク（RCA、切り捨て乗算器、INT8 MAC、FP8 内積、MXFP8 内積）を作る。
5. Geologist/Foreman/Miner のプロトコルを 5 タスクで回し、proof success と faithfulness を測る。

---

## 7. 検証済み文献・リポジトリ一覧

> すべて 2026-11-28 にライブ照合。arXiv は abs ページの `citation_title` / `citation_author` / `citation_date`、DOI は Crossref/OpenAlex、GitHub は REST API または `git ls-remote` で確認。会場が arXiv comments から確認できない場合は「arXiv 年」と記載。

### 7.1 Topic 1（40 件）

- **[P1]** Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao Xie, Hongce Zhang. *CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification.* arXiv 2026. https://arxiv.org/abs/2607.27259
- **[P2]** Hongqin Lyu, Junxing Dong, Yonghao Wang, Zhiteng Chao, Tiancheng Wang, Huawei Li. *Rtl2lean: Automated RTL-to-Lean Translation with Hierarchical Theorem Generation and Lemma Reuse.* arXiv 2026. https://arxiv.org/abs/2607.16855
- **[P3]** Jing Xiong, Qi Han, Chenchen Ding, He Xiao, Zunhai Su, Chaofan Tao, et al. *CktFormalizer: Autoformalization of Natural Language into Circuit Representations.* arXiv 2026. https://arxiv.org/abs/2605.07782
- **[P4]** Jan Ole Ernst, Dmitri Michelangelo Saberi, Derek Christ, Thomas Zimmermann, Rajath Salegame, Suhaas M. Bhat, et al. *Autoformalizing Memory Specifications with Agents.* arXiv 2026. https://arxiv.org/abs/2605.00058
- **[P5]** Maohua Nie, Jiang Zhu, Jingqun Zhang, Zhichen Zeng, Jiayi Wang, Sibo Zhang, et al. *HierSVA: A Data Synthesis Pipeline, Dataset, and Benchmark for LLM-Driven Hierarchical Hardware Formal Verification.* NeurIPS 2026. https://arxiv.org/abs/2606.13706
- **[P6]** Yuchao Wu, Wenji Fang, Jing Wang, Wenkai Li, Ziyan Guo, Zhiyao Xie. *AssertLLM2: A Comprehensive LLM Benchmark for Assertion Generation from Design Specifications.* arXiv 2026. https://arxiv.org/abs/2605.27472
- **[P7]** Nowfel Mashnoor, Hadi Kamali, Kimia Azar. *From Language to Logic: Bridging LLMs & Formal Representations for RTL Assertion Generation.* arXiv 2026. https://arxiv.org/abs/2604.23100
- **[P8]** Lik Tung Fu, Qihang Wang, Shaokai Ren, Mengli Zhang, Sichao Yang, Jun Liu, et al. *Automated SVA Generation with LLMs.* ISEDA 2026. https://arxiv.org/abs/2604.11044
- **[P9]** FNU Aditi. *Robustness of LLM-Generated SystemVerilog Assertions to Semantics-Preserving RTL Transformations.* arXiv 2026. https://arxiv.org/abs/2609.05658
- **[P10]** Hao Zheng, Jaime Rafael Imperial, Bardia Nadimi, Xiangfei Kong. *A Survey on LLM-Integrated Hardware Design Verification.* arXiv 2026. https://arxiv.org/abs/2610.10580
- **[P11]** Luca Müller, Qian Liu, Rolf Drechsler. *LLM-enabled Behavior Driven Development Workflow for Formally Verified Hardware Designs.* arXiv 2026. https://arxiv.org/abs/2609.15318
- **[P12]** Minwoo Kang, Mingjie Liu, Ghaith Bany Hamad, Syed Suhaib, Haoxing Ren. *FVEval: Understanding Language Model Capabilities in Formal Verification of Digital Hardware.* arXiv 2024. https://arxiv.org/abs/2410.23299
- **[P13]** Zhiyuan Yan, Wenji Fang, Mengming Li, Min Li, Shang Liu, Zhiyao Xie, Hongce Zhang. *AssertLLM: Generating Hardware Verification Assertions from Design Specifications via Multi-LLMs.* ASPDAC 2025. https://arxiv.org/abs/2411.14436
- **[P14]** Yunsheng Bai, Ghaith Bany Hamad, Syed Suhaib, Haoxing Ren. *AssertionForge: Enhancing Formal Verification Assertion Generation with Structured Representation of Specifications and RTL.* LAD 2025. https://arxiv.org/abs/2503.19174
- **[P15]** Yutong Wu, Chenrui Cao, Pengwei Jin, Di Huang, Rui Zhang, et al. *SVACoder: Training Specialized LLMs for Hardware Assertion Generation via RTL-Grounded Bidirectional Data Synthesis.* DAC 2026. https://doi.org/10.1145/3770743.3804326
- **[P16]** Vaishnavi Pulavarthi, Deeksha Nandal, Soham Dan, Debjit Pal. *Are LLMs Ready for Practical Adoption for Assertion Generation?* DATE 2025. https://doi.org/10.23919/date64628.2025.10992817
- **[P17]** Frederik Schmitt, Matthias Cosler, Niklas Metzger, Julian Siber, Vladimir Krsmanovic, Mohamed Ghanem, et al. *Natural Synthesis: Outperforming Reactive Synthesis Tools with Large Reasoning Models.* arXiv 2026. https://arxiv.org/abs/2605.15131
- **[P18]** Bernat Homs, Oscar Palomar, Miquel Moreto, Marcelo Orenes-Vera. *Will AI mess my RTL? A snapshot-based approach to verifying AI-written RTL.* arXiv 2026. https://arxiv.org/abs/2611.12712
- **[P19]** Tanvir Hossain, Sudipta Paria, Aidan Gleason Myers, Swarup Bhunia, Tamzidul Hoque. *REFORGE: LLM-Assisted RTL Bug Repair with Structured Context and Verification Feedback.* DATE 2027. https://arxiv.org/abs/2611.33748
- **[P20]** Guangyu Hu, Mingkai Miao, Zhiyuan Yan, Xiaofeng Zhou, Wei Zhang, Hongce Zhang. *Enhancing Word-Level Property Directed Reachability with LLM-Driven Semantic Guidance.* arXiv 2026. https://arxiv.org/abs/2609.30131
- **[P21]** Kaiyu Yang, Aidan M. Swope, Alex Gu, Rahul Chalamala, Peiyang Song, Shixing Yu, et al. *LeanDojo: Theorem Proving with Retrieval-Augmented Language Models.* NeurIPS 2023 (Datasets and Benchmarks, oral). https://arxiv.org/abs/2306.15626
- **[P22]** Yuhuai Wu, Albert Q. Jiang, Wenda Li, Markus N. Rabe, Charles Staats, Mateja Jamnik, et al. *Autoformalization with Large Language Models.* arXiv 2022. https://arxiv.org/abs/2205.12615
- **[P23]** Kaiyu Yang, Gabriel Poesia, Jingxuan He, Wenda Li, Kristin Lauter, Swarat Chaudhuri, Dawn Song. *Formal Mathematical Reasoning: A New Frontier in AI.* arXiv 2024. https://arxiv.org/abs/2412.16075
- **[P24]** Ryan Hsiang, William Adkisson, Robert Joseph George, Anima Anandkumar. *LeanDojo-v2: A Comprehensive Library for AI-Assisted Theorem Proving in Lean.* NeurIPS 2026 Math-AI Workshop. https://arxiv.org/abs/2611.09048
- **[P25]** Tomas Ortega, Simon Park, Ayush Khaitan, Liam Fowl, Alex Kontorovich, Sanjeev Arora. *Do Theorem Provers Need Theorem-Proving Agents? mini-Lean-agent: A Coding-Agent Baseline for Lean.* NeurIPS 2026 Workshop. https://arxiv.org/abs/2610.17331
- **[P26]** Martin Amster, One An, Holly Baker, Fernanda Graciolli, Simon Henniger, Nada Amin. *claimcheck: Measuring and Improving Specification Faithfulness.* arXiv 2026. https://arxiv.org/abs/2610.17358
- **[P27]** Jiayi Wu, Robert Joseph George, Anima Anandkumar. *ITPEval: Benchmarking Formal Translation Across Interactive Theorem Provers.* arXiv 2026. https://arxiv.org/abs/2607.19407
- **[P28]** Charles Arnal, Ahmad Rammal, Niket Patel, Fabian Gloeckle, Bartosz Piotrowski, Amaury Hayat, et al. *AutoformBench: A Lean Formalization Benchmark for Advanced Mathematics.* arXiv 2026. https://arxiv.org/abs/2611.33165
- **[P29]** Zhangir Azerbayev, Bartosz Piotrowski, Hailey Schoelkopf, Edward W. Ayers, Dragomir Radev, Jeremy Avigad. *ProofNet: Autoformalizing and Formally Proving Undergraduate-Level Mathematics.* arXiv 2023. https://arxiv.org/abs/2302.12433
- **[P30]** Yong Lin, Shange Tang, Bohan Lyu, Jiayun Wu, Hongzhou Lin, Kaiyu Yang, et al. *Goedel-Prover: A Frontier Model for Open-Source Automated Theorem Proving.* arXiv 2025. https://arxiv.org/abs/2502.07640
- **[P31]** Haiming Wang, Mert Unsal, Xiaohan Lin, Mantas Baksys, Junqi Liu, Marco Dos Santos, et al. *Kimina-Prover Preview: Towards Large Formal Reasoning Models with Reinforcement Learning.* arXiv 2025. https://arxiv.org/abs/2504.11354
- **[P32]** Yong Lin, Shange Tang, Bohan Lyu, Ziran Yang, Jui-Hui Chung, Haoyu Zhao, et al. *Goedel-Prover-V2: Scaling Formal Theorem Proving with Scaffolded Data Synthesis and Self-Correction.* arXiv 2025. https://arxiv.org/abs/2508.03613
- **[P63]** Wei Qiang, Ganxiang Yang, Yi Rong, Ronghui Gu. *TensorLean: Formal Verification of Production GPU Kernels.* arXiv 2026. https://arxiv.org/abs/2612.05654
- **[P64]** Daniela Kaufmann, Pedro Saccomani. *Composing SAT and Algebraic Certificates in Lean for End-to-End Circuit Verification.* arXiv 2026. https://arxiv.org/abs/2611.37210
- **[P66]** Zenan Li, Ziran Yang, Mike He, Zhaoyu Li, Aarti Gupta, Kaiyu Yang. *VeriTile: Machine-Checked Verification of Triton Kernels with LLM Agents.* arXiv 2026. https://arxiv.org/abs/2612.23724
- **[P67]** Bhuvanesh S Kayarabettu. *Axilicon: Lean 4 Framework for Multi-Level Hardware Verification.* arXiv 2026. https://arxiv.org/abs/2612.18767
- **[P68]** Yifeng He, Xiaoyun Gong, Yinzhe Zhao, Jicheng Wang, Wenbo Chen, Hao Chen. *Refuto: Testing Formalized Mathematics by Interpretation.* arXiv 2026. https://arxiv.org/abs/2612.29792
- **[P69]** Luca Müller, Rolf Drechsler. *Machine-Checked Polynomial Formal Verification: Tighter Adder Bounds with AI-Written Lean Proofs.* arXiv 2026. https://arxiv.org/abs/2612.30879
- **[P70]** Xinrun Wang, Chang Yang, Shiji Xing, Runsheng Yu, Bo Li. *AFTD: An Open Programme for Auto-Formalizing Theoretical Domains.* arXiv 2026. https://arxiv.org/abs/2612.25922
- **[P71]** Yu Zeng, Todd Swanson. *Compositional RTL Verification with Theorem Proving and Model Checking.* arXiv 2026 (DVCon U.S. 2027). https://arxiv.org/abs/2612.32439

### 7.2 Topic 2（31 件）

- **[P33]** Paulius Micikevicius, Dusan Stosic, Neil Burgess, Marius Cornea, Pradeep Dubey, Richard Grisenthwaite, et al. *FP8 Formats for Deep Learning.* arXiv 2022. https://arxiv.org/abs/2209.05433
- **[P34]** Bita Darvish Rouhani, Ritchie Zhao, Ankit More, Mathew Hall, Alireza Khodamoradi, Summer Deng, et al. *Microscaling Data Formats for Deep Learning.* arXiv 2023. https://arxiv.org/abs/2310.10537
- **[P35]** Robert Joseph George, Will Adkisson, Anima Anandkumar. *FloatLib: Verified Floating-Point Arithmetic in Lean.* arXiv 2026. https://arxiv.org/abs/2609.19352
- **[P36]** Tung-Che Chang, Sehyeok Park, Jay P. Lim, Santosh Nagarakatte. *FLoPS: Semantics, Operations, and Properties of P3109 Floating-Point Representations in Lean.* arXiv 2026. https://arxiv.org/abs/2602.15965
- **[P37]** Robert Joseph George, Jennifer Cruden, Will Adkisson, Xiangru Zhong, Huan Zhang, Anima Anandkumar. *TorchLean: Formalizing Neural Networks in Lean.* arXiv 2026. https://arxiv.org/abs/2602.22631
- **[P38]** Archibald Browne, Eugene Lee, Cristopher Salvi. *Proving LLM-Generated GPU Kernels Correct and Safe: Floating-Point Verification in Lean and VerCors.* arXiv 2026. https://arxiv.org/abs/2610.24548
- **[P39]** Shuqing Zhao. *Formally Verified Synthesizable Floating-Point Data Types in ARCH HDL.* arXiv 2026. https://arxiv.org/abs/2607.23715
- **[P40]** David K. Zhang, Alex Aiken. *Automatic Verification of Floating-Point Accumulation Networks.* LNCS 2025. https://doi.org/10.1007/978-3-031-98682-6_12
- **[P41]** Cole Brower, Peter Caday, John Gunnels. *Providing Accuracy Guarantees for the Fixed-Point Emulation of Matrix Multiplication.* arXiv 2026. https://arxiv.org/abs/2611.19008
- **[P42]** Robert Debbas, Éric Goubault, Sylvie Putot. *Zonotopic Analysis of Quantization Error in Neural Networks.* arXiv 2026. https://arxiv.org/abs/2611.24648
- **[P43]** Sallar Ahmadi-Pour, Sajjad Parvin, Chandan Kumar Jha, Rolf Drechsler. *FV-LIDAC: Formally Verified Library of Input Data Aware Approximate Arithmetic Circuits.* ACM TODAES 2025. https://doi.org/10.1145/3744710
- **[P44]** Chandan Kumar Jha, Khushboo Qayyum, Muhammad Hassan, Rolf Drechsler. *FARAD: Automated Formal Verification of Approximate Restoring Array Dividers.* VLSID 2025. https://doi.org/10.1109/vlsid64188.2025.00021
- **[P45]** Chandan Kumar Jha, Muhammad Hassan, Rolf Drechsler. *cecApprox: Enabling Automated Combinational Equivalence Checking for Approximate Circuits.* IEEE TCAS-I 2024. https://doi.org/10.1109/tcsi.2024.3388256
- **[P46]** Chandan Kumar Jha, Khushboo Qayyum, Muhammad Hassan, Rolf Drechsler. *Correct and Verify—CAV: Exploiting Binary Decision Diagrams to Enable Formal Verification of Approximate Adders With Correct Carry Bits.* IEEE TCAS-I 2024. https://doi.org/10.1109/tcsi.2024.3509013
- **[P47]** Martha Schnieber, Saman Froehlich, Rolf Drechsler. *Polynomial Formal Verification of Approximate Adders.* DSD 2022. https://doi.org/10.1109/dsd57027.2022.00107
- **[P48]** Mayank Manjrekar. *On Automating Proofs of Multiplier Adder Trees using the RTL Books.* ACL2 2025. https://arxiv.org/abs/2507.19010
- **[P49]** Yedi Zhang, Zhe Zhao, Guangke Chen, Fu Song, Min Zhang, et al. *QVIP: An ILP-based Formal Verification Approach for Quantized Neural Networks.* ASE 2022. https://doi.org/10.1145/3551349.3556916
- **[P50]** Wahiba Bachiri, Yassamine Seladji, Pierre-Loïc Garoche. *Formal Verification of Quantized Neural Network.* AFROS 2024. https://doi.org/10.1109/afros62115.2024.11037165
- **[P51]** Heiko Becker, Nikita Zyuzin, Raphaël Monat, Eva Darulová. *A Verified Certificate Checker for Finite-Precision Error Bounds in Coq and HOL4.* FMCAD 2018. https://doi.org/10.23919/fmcad.2018.8603019
- **[P52]** Sylvie Boldo, Guillaume Melquiond. *Flocq: A Unified Library for Proving Floating-Point Algorithms in Coq.* ARITH 2011. https://doi.org/10.1109/arith.2011.40
- **[P53]** Marc Daumas, Guillaume Melquiond. *Certification of bounds on expressions involving rounded operators.* ACM TOMS 2010. https://doi.org/10.1145/1644001.1644003
- **[P54]** Alexey Solovyev, Marek S. Baranowski, Ian Briggs, Charles Jacobsen, Zvonimir Rakamarić, et al. *Rigorous Estimation of Floating-Point Round-Off Errors with Symbolic Taylor Expansions.* ACM TOPLAS 2018. https://doi.org/10.1145/3230733
- **[P55]** Diane Gallois-Wong, Sylvie Boldo, Thibault Hilaire. *A Coq Formalization of Digital Filters.* LNCS 2018. https://doi.org/10.1007/978-3-319-96812-4_8
- **[P56]** Jing Gong, Hassaan Saadat, Hasindu Gamaarachchi, Haris Javaid, Xiaobo Sharon Hu, Sri Parameswaran. *ApproxTrain: Fast Simulation of Approximate Multipliers for DNN Training and Inference.* arXiv 2022. https://arxiv.org/abs/2209.04161
- **[P57]** Akash Gaonkar, Mike He, Yi Li, Bo-Yuan Huang, Andrew Cheung, Vishal Canumalla, et al. *Verification of Compiler-to-Accelerator Mappings for Machine Learning Accelerators.* arXiv 2026. https://arxiv.org/abs/2609.30651
- **[P58]** Mengdi Wu, Sreeram Vennam, Stephen Mell, Ziwei Zhou, Advay Kadam, Xinhao Cheng, et al. *SentryWard: Formal Verification of Warp-Specialized GPU Kernels.* arXiv 2026. https://arxiv.org/abs/2611.33817
- **[P59]** Junaid Rasheed, Michal Konečný. *Auto-active Verification of Floating-point Programs via Nonlinear Real Provers.* arXiv 2022. https://arxiv.org/abs/2207.00921
- **[P60]** Tiankai Su, Cunxi Yu, Atif Yasin, Maciej J. Ciesielski. *Formal Verification of Truncated Multipliers Using Algebraic Approach and Re-Synthesis.* ISVLSI 2017. https://doi.org/10.1109/isvlsi.2017.79
- **[P61]** Mertcan Temel. *VeSCMul: Verified Implementation of S-C-Rewriting for Multiplier Verification.* LNCS 2024. https://doi.org/10.1007/978-3-031-57246-3_19
- **[P62]** Theo Drane, Samuel Coward, Mertcan Temel, Joe Hurd. *On the Systematic Creation of Faithfully Rounded Commutative Truncated Booth Multipliers.* ARITH 2024. https://doi.org/10.1109/arith61463.2024.00027
- **[P65]** Andrea Fasoli, Monodeep Kar, Chi-Chun Liu, Swagath Venkataramani, Viji Srinivasan, Leland Chang, Naigang Wang. *Is Finer Better? The Limits of Microscaling Formats in Large Language Models.* ICLR 2026. https://arxiv.org/abs/2601.19026

### 7.3 GitHub リポジトリ（9 件）

- **[R1]** `leanprover/lean4` — Lean 4 programming language and theorem prover. 10,486 stars（2026-11-28 時点）。https://github.com/leanprover/lean4
- **[R2]** `leanprover-community/mathlib4` — The math library of Lean 4. 4,692 stars。https://github.com/leanprover-community/mathlib4
- **[R3]** `lean-dojo/LeanDojo` — Tool for data extraction and interacting with Lean programmatically. 855 stars。https://github.com/lean-dojo/LeanDojo
- **[R4]** `lean-dojo/LeanDojo-v2` — LeanDojo v2（`git ls-remote` で実在確認）。https://github.com/lean-dojo/LeanDojo-v2
- **[R5]** `lean-dojo/FloatLib` — Arbitrary verified fast precision floating point arithmetic in Lean, with proofs, optimized backends. 89 stars。https://github.com/lean-dojo/FloatLib
- **[R6]** `mit-plv/kami` — A Platform for High-Level Parametric Hardware Specification and its Modular Verification. 176 stars。https://github.com/mit-plv/kami
- **[R7]** `soarlab/FPTaylor` — Tool for Rigorous Estimation of Round-Off Floating-Point Errors. 38 stars。https://github.com/soarlab/FPTaylor
- **[R8]** `NVlabs/verilog-eval` — Verilog evaluation benchmark for large language model. 497 stars。https://github.com/NVlabs/verilog-eval
- **[R9]** `muzafferkal/circuitprover-sv` — CircuitProver-SV: Agentic Lean 4 Verification of Parameterized SystemVerilog with Verilator-Validated Models. 3 stars（独立実装。SilicaMine と最も近い外部実装の一つ）。https://github.com/muzafferkal/circuitprover-sv

---

## 8. 付録: クエリログ（代表例）

実際に実行したクエリの代表例（すべて 2026-11-28）:

```text
# arXiv abs（メタデータ照合）
https://arxiv.org/abs/2607.27259   # CircuitProver
https://arxiv.org/abs/2607.16855   # Rtl2lean
https://arxiv.org/abs/2609.19352   # FloatLib
https://arxiv.org/abs/2602.15965   # FLoPS
https://arxiv.org/abs/2606.13706   # HierSVA

# arXiv 検索（候補抽出）
https://arxiv.org/search/?query=LLM+SystemVerilog+assertion+generation&searchtype=all&size=25
https://arxiv.org/search/?query=formal+verification+approximate+multiplier&searchtype=all&size=25
https://arxiv.org/search/?query=microscaling+data+formats+deep+learning&searchtype=all&size=25

# OpenAlex（会場・著者・年の照合）
https://api.openalex.org/works?search=formal%20verification%20approximate%20multiplier&per-page=8
https://api.openalex.org/works/https://doi.org/10.1145/3744710
https://api.openalex.org/works/https://doi.org/10.1007/978-3-031-98682-6_12

# Crossref（DOI 解決）
https://api.crossref.org/works/10.1109/arith.2011.40
https://api.crossref.org/works/10.1145/1644001.1644003

# GitHub（リポジトリ照合）
https://api.github.com/repos/lean-dojo/FloatLib
https://api.github.com/repos/mit-plv/kami
https://api.github.com/search/repositories?q=CircuitProver
git ls-remote https://github.com/lean-dojo/FloatLib.git HEAD
```

### 8.1 注意事項

- arXiv API（`export.arxiv.org`）は本環境で **HTTP 429** を返し続けたため、arXiv の abs ページと検索 HTML を使用した。abs ページの `citation_*` メタデータは arXiv 公式の書誌情報であり、API と同等の照合に使える。
- DBLP は Anubis のボットチェックで API が HTML を返したため使用していない。会場情報は arXiv comments、OpenAlex、Crossref で補完した。
- OpenAlex は無料枠の日次予算を共有するため、大量クエリは避けた。DOI 解決は Crossref と併用した。
- 会場名が確認できない論文は「arXiv 年」と記載した。**推測で CAV/DAC 等を補わない**方針を徹底した。
- GitHub の star 数は 2026-11-28 時点の値であり、変動する。
- 本稿は SilicaMine の新規性判断を含むが、これは文献調査に基づく**提案**であり、実装・実験による検証は今後必要である。

---

## 9. 日次スキャン追加（2026-12-06, API 実照合）

出典: `docs/paper_radar.md` の初回スキャン（2026-12-06）A 分類のうち、近似・丸め・証明書を担当する 3 件を本サーベイに追記する。タイトル・著者・投稿日・URL はすべて **arXiv abs ページ** と **OpenAlex**（`https://api.openalex.org/works/https://doi.org/10.48550/arXiv.<ID>`）で 2026-12-06 に実照合した。記憶ベースの引用は採用していない。

| ID | 論文（英語タイトル） | 著者 / 投稿日 | 会場・URL（API 照合） | 本サーベイでの位置づけ |
|---|---|---|---|---|
| P63 | TensorLean: Formal Verification of Production GPU Kernels | Wei Qiang, Ganxiang Yang, Yi Rong, Ronghui Gu / 2026-12-03 | arXiv:2612.05654, https://arxiv.org/abs/2612.05654; OpenAlex `W7242647184` | PTX 意味論を Lean 4 で形式化し、symbolic happens-before graph で data-race freedom と終了性を示した後、実浮動小数点 PTX へ **inductive round-off bound inference** で保証を拡張。FlashAttention-2/3/4、DeepGEMM、Liger Kernel の 143 kernel / 2,078 instance を検証し 66 件の新規バグを発見。共有指数や scale policy は扱わない。→ Paper 1/2 の G0 に追加（round-off 界の inductive 推論は既出）。 |
| P64 | Composing SAT and Algebraic Certificates in Lean for End-to-End Circuit Verification | Daniela Kaufmann, Pedro Saccomani / 2026-11-27 | arXiv:2611.37210, https://arxiv.org/abs/2611.37210; OpenAlex `W7241603872` | PAC（代数）と LRAT（SAT）の証明書を **単一の Lean 4 定理**に合成し、PAC の公理を入力 AIGER 回路と SAT ソルバの事実に接続。192 個の 64-bit AOKI 乗算器を各 7 分以内で認証。→ `BVDecideBridge`（Paper 2）の G0 に追加。「証明書の合成」は既出で、SilicaMine の差別化は `∀ W` 構造帰納にある。 |
| P65 | Is Finer Better? The Limits of Microscaling Formats in Large Language Models | Andrea Fasoli, Monodeep Kar, Chi-Chun Liu, Swagath Venkataramani, Viji Srinivasan, Leland Chang, Naigang Wang / 2026-01-26 | ICLR 2026（arXiv comments と OpenAlex で確認）, https://arxiv.org/abs/2601.19026; OpenAlex `W7125964213` | MX のブロックサイズを閾値以下に下げると精度が**逆に悪化**する現象を実験＋理論で解析。原因は狭いテンソル分布と量子化スケールのダイナミックレンジの相互作用。FP4 MX のスケールに UE5M3 を提案。形式化なし。→ Paper 5 `mx-scale-gap` の G0 に追加（未載だった）。 |

### 9.1 新規性リスク評価（Paper 5 `mx-scale-gap`）

- **現在の主張**: "The E8M0 step bound is not an error bound / MX scale selection policy + block-dot composition"。
- **脅威の引用**: P65 は「スケールのダイナミックレンジとデータ分布の相互作用が MX の精度を想定外に悪化させる」ことを実験・理論で既に公表している（ICLR 2026）。したがって Paper 5 が「MX のスケール選択は精度を損ねうる／共有指数の誤差は直感的な界を超える」という**現象そのもの**を新規性として提示すれば、G0 は `DUPLICATE` に近い。`novelty = publicly known and valuable`（Morihata メモ）に照らすと、現象の「既知であること」は P65 で担保される。
- **残る境界**: ただし P65 は (a) ブロックサイズ変更とモデル精度が対象で、固定ブロックの E8M0 ceil/nearest 政策を比較しない、(b) step 界と realized error の分離定理を持たない、(c) subnormal の丸め方向による tight witness を持たない、(d) Lean 4 の機械化された証明・vacuity/mutation 監査を持たない。よって**数学的現象の新規性は失われる**が、**形式的保証**（step bound は error bound ではないという分離定理、任意 $n$ の誤差比、ceil の非飽和定理、budget への factor-two 伝播）と政策設計指針は残る。
- **判定**: 主張は崩壊しないが、分類は **`REFORMALIZATION`（形式化・工学寄り）に格下げ**すべき。P65 を Related Work に明示的に引用し、"first to observe the phenomenon" を "first machine-checked separation for the E8M0 ceil policy" に言い換える（本スキャンで Paper 5 の Related Work と mitigation (iii) に反映済み）。Lean の定理・文・数値・artifact は一切変更していない。
- **controller への推奨**: `docs/novelty_ledger.md` に P63/P64/P65 を追記する際、Paper 5 の行の classification を `REFORMALIZATION` とし、G0 の falsifier を「step 比 < 2 なのに realized error 比 > n となる構成が存在するか」に限定する。Paper 1/2 は追加引用のみで主張変更なし。

---

## 10. 日次スキャン追加（2026-12-17, API / PDF 実照合, issue #108 G0）

出典: `docs/paper_radar.md` の 2026-12-15〜17 A 候補 2 件を、arXiv abs + PDF 全文 + OpenAlex で 2026-12-17 に実照合した（arXiv HTML は両件 404、Crossref は DataCite DOI のため 404）。書誌・主張・スコープの詳細は `research/tasks/paper-radar-axilicon-veritile/G0_novelty.md`。

| ID | 論文（英語タイトル） | 著者 / 投稿日 | 会場・URL（API 照合） | 本サーベイでの位置づけ |
| --- | --- | --- | --- | --- |
| P66 | VeriTile: Machine-Checked Verification of Triton Kernels with LLM Agents | Zenan Li, Ziran Yang, Mike He, Zhaoyu Li, Aarti Gupta, Kaiyu Yang / 2026-12-15 | arXiv:2612.23724, https://arxiv.org/abs/2612.23724; OpenAlex `W7252496021` | Triton DSL の Lean 埋め込み + 形式意味論。FP は **equivalence modulo rewrite rules**（exact は FP32 bit-level Lean 証明、approximate は GPU 統計検証して明示的 assumption）で扱い、kernel 全体の誤差界は非主張。TileProver は reusable lemma library + specialized tactics + LLM agent、Lean Comparator ベースの snapshot 独立 checker（statement/definitions 不変・sorry/余分な axiom なし）。VeriTileBench 518 tasks、417 formalized、real correctness 176/177、FP 391/417。→ **Paper 1 の FP / 数値 kernel と Paper 4 の補題メモリ / 独立 checker の先行研究として記録**。MXFP8 shared exponent / E8M0 / quantization error bound は扱わない。 |
| P67 | Axilicon: Lean 4 Framework for Multi-Level Hardware Verification | Bhuvanesh S Kayarabettu / 2026-12-11 | arXiv:2612.18767, https://arxiv.org/abs/2612.18767; OpenAlex `W7251732894` | Yosys 0.33 word-level RTL / Sky130 gate / routed netlist を Lean 実行モデルへ変換し、cell 固定規則（未定義値 free input、拒否規則）と generic refinement で連結。各 clock/async reset を event 化し、CDC capture を old/new bit mask の任意 mix（any resolve）として全 choice に量化。ZipCPU dual-clock FIFO 12 properties、AXI4-Lite crossbar 2,244 FF、2×2 systolic TPU を固定 parameter setting の instance で検証。1 parameter setting ごとで ∀W/∀N・cycle cost・abstract protocol library transfer・spec mutation なし、settling/MTBF/reset release はモデル外。→ **Paper 7 / 3 の RTL link・refinement・CDC・FIFO/crossbar の広い主張を先行研究として撤回**し、Paper 8/9 は four-state X 境界の差別化を維持。 |

### 10.1 新規性リスク評価（Paper 1 / 4 / 7 / 3 / 8 / 9）

- **Paper 1**: VeriTile は FP32 exact rules と統計検証した approximate assumptions の枠組みで、MXFP8 shared exponent / E8M0 step-vs-error / systolic quantization error / saturation / stochastic rounding の定量誤差理論を持たない。よって Paper 1 の数値誤差理論は維持。ただし「FP kernel の Lean 検証」「rewrite rule を explicit assumption として扱う」は先行研究として引用する。
- **Paper 4**: TileProver の reusable lemma library + tactics + snapshot-based independent checker は、Paper 4 の「補題メモリ」「frozen statement の独立検査」の考え方を先行する。Paper 4 は hardware × quantitative-error 仕様と実行可能 G4 監査（vacuity witness + semantic mutation adequacy + exact cross-check の実測）に限定する（数値は変更しない）。
- **Paper 3 / 7**: Axilicon は Yosys→Lean link、multi-level refinement、cell differential test、CDC any-resolve、固定 instance の FIFO/crossbar properties を既に所有する。残る差別化は (Paper 3) 任意幅・任意 payload・任意深さの importable protocol theorem library + bounded-gap latency、(Paper 7) `∀ W` の生成 netlist 等式、pinned external OpenTitan shim link と抽象 protocol への liveness/starvation transfer、exact cycle cost / WCET / fixed-shift impossibility、spec-blindspot mutation loop。falsifier は `G0_novelty.md` §6。
- **Paper 8 / 9**: Axilicon の free input / any-resolve mask は two-state over-approximation であり、four-state persistent X / X-optimism の抽象定理、stateful X detector、boundary-specific `LatencyRefines` 障害を持たない。settling time / MTBF / reset release はモデル外。Paper 8/9 の four-state X 境界の差別化は維持。
- **判定**: 両件とも **REFORMALIZATION（既知先行研究として記録、新規性主張は追加しない）**、マイニング不要。`docs/novelty_ledger.md` と各論文の Related Work / Non-Claims に反映する。

---

## 11. 日次スキャン追加（2026-12-22, API / HTML 実照合, issue #134 G0）

出典: `docs/paper_radar.md` の 2026-12-22 A 候補 `2612.29792`（Refuto）と保留候補 `2612.30879`（Adder BDD-Lean）を、2026-12-23 JST（2026-12-22 UTC）に arXiv abs + HTML 全文 + PDF + OpenAlex で実照合した。Crossref は両件とも DataCite DOI のため 404（未検証を意味しない）。`2612.30879` は 12/22 時点の OpenAlex 未インデックスが stale で、本日の再照合で **`W7253820267` に index 済み**を確認した。詳細は `research/tasks/paper-radar-refuto-adder/G0_novelty.md`。

| ID | 論文（英語タイトル） | 著者 / 投稿日 | 会場・URL（API 照合） | 本サーベイでの位置づけ |
| --- | --- | --- | --- | --- |
| P68 | Refuto: Testing Formalized Mathematics by Interpretation | Yifeng He, Xiaoyun Gong, Yinzhe Zhao, Jicheng Wang, Wenbo Chen, Hao Chen / 2026-12-17 | arXiv:2612.29792, https://arxiv.org/abs/2612.29792; OpenAlex `W7253787087` | カーネルは形式文が仮定から従うことを検査するが公開主張との一致（formalization's reading）を検査しない、という問題を定式化。interpretation により protection proof（保持定理の全モデルが reference を満たす）と Padoa separation（reference を破る許容 replacement）を検査し、hereditary predicate＋monotone constraints では canonical candidate 1 個で足りる（Theorem 1）。観測ベース mutation の限界（Corollary 6）、矛盾仮定・自明述語の Step 1 検査、host 規則で固定した goal・隔離 LLM agent・fresh kernel 3 標準公理 replay・body-blind reference を導入。Corrigenda 74/144 検出（50 auto + 24 confirmed leads）、ProofNet 偽命題 60/60 反証、Errata instance-falsifying 37/51（control 自動 false alarm 0）、5 公開 repo で 21 defects の kernel-checked evidence。→ **Paper 4 の kernel 受理 ≠ faithful / definition mutation separation / frozen goal・isolated agent・fresh 3-axiom replay の先行研究として記録**（ハードウェア×定量誤差仕様・contract lint・vacuity witness コンパイル・実装 mutant kill 集計・exact-arithmetic crosscheck は持たない）。 |
| P69 | Machine-Checked Polynomial Formal Verification: Tighter Adder Bounds with AI-Written Lean Proofs | Luca Müller, Rolf Drechsler / 2026-12-18 | arXiv:2612.30879, https://arxiv.org/abs/2612.30879; OpenAlex `W7253820267` | reduced ordered BDD の意味モデルと ITE per-call cost `K*||f||*||g||*||h||`（K は仮定、terminal 2 個込み）を Lean 4 / Mathlib で形式化。RCA・CoSA・任意 prefix network 上の CLA（CoSA/Brent–Kung/LF_r は `n=2^k`）の全幅機能的正当性、正確な BDD サイズ、多項式検証コストを証明。Kogge–Stone/LF_r を `O(n^4)`→`O(n^3)`、CoSA leading constant 約 8.5x 改善、XOR operand order 等の暗黙 step を明示。Claude Code (Claude Opus 5.5) が人間 guidance 下で約 5,200 行の Lean proof を書き kernel が sorry・独自公理なしで検査、CUDD n≤1024 実測が bounds と整合。→ **Paper 2 の全幅 RCA/prefix adder Lean 証明と AI-written kernel-checked Lean proof の先行研究として記録**（近似誤差・逐次回路・latency/deadline・SR・softmax・truncated divider・`bv_decide` hybrid bridge なし）。 |

### 11.1 新規性リスク評価（Paper 4 / Paper 2 / Paper 1）

- **Paper 4**: Refuto は「kernel 受理 ≠ faithful」「definition mutation/separation」「矛盾仮定・自明述語検査」「host-fixed goal + isolated LLM agent + fresh 3-axiom kernel replay」「自己選択 goal の false alarm」を先行する。Paper 4 は **hardware × quantitative-error 設定（`∀ W` / `∀ t`, MXFP8 scale/round/saturation）** と **実行可能 G4 監査の実測（60 tasks / 302 logged mutants all killed / 79 reviewer-authored in log / 41 exact-arithmetic crosschecks / 853,317 assertions）** に限定し、数値は変更しない。Refuto は数学形式化・予想（conjecture）ライブラリが対象で、contract lint / vacuity witness 必須コンパイル / 実装 mutant kill / exact crosscheck を持たない。外部 faithfulness は Paper 4 でも未自動化のまま。
- **Paper 2**: Adder は全幅 RCA/prefix adder の関数正しさと BDD 検証コストを Lean 4 で機械証明し、AI-written Lean proof も先行する。Paper 2 は **`ApproxRefines`/`LatencyRefines` の誤差添字計算**（parallel max/add, serial Lipschitz, accumulation `tε`, feedback `ε/(1−α)`, pipeline）、truncated multiplier/divider feasible region、anytime/SR deadline、softmax ℓ∞→ℓ1 sharp sensitivity、**width-generic induction と固定幅 `bv_decide` leaves の regression-pair hybrid bridge 実測**に限定する。Adder は近似誤差・逐次回路・確率・oracle bridge を持たない。
- **Paper 1**: Refuto は数値誤差理論ではなく formalization reading の監査、Adder は正確な加算器の BDD 検証コストであり、MXFP8/E8M0/量子化誤差理論・SystolicArray の定量誤差とは重ならない。既存主張は変更しない。
- **判定**: 両件とも **既知先行研究として記録 / REFORMALIZATION（新規性主張は追加しない）**、マイニング不要。`docs/novelty_ledger.md` と各論文の Related Work / Non-Claims に反映する。

---

## 11.2 日次スキャン追加（2026-12-24, API / HTML・PDF 実照合, issue #141 G0）

出典: `docs/paper_radar.md` の 2026-12-22〜24 A 候補 `2612.25922`（AFTD）と `2612.32439`（AssertALL）を、2026-12-24 JST に arXiv abs + HTML/PDF 全文 + OpenAlex + DataCite で実照合した。AssertALL の arXiv HTML は 404 のため PDF 全文（8 pages）で確認。Crossref は両件とも DataCite DOI のため 404（未検証を意味しない）。AssertALL の radar 保留理由「OpenAlex タイトル一致 0.44」は現在の DOI 直接解決・DOI filter・exact-title filter（count 1）で再現せず、`W7253982760` は now indexed（created 2026-12-23）。詳細は `research/tasks/paper-radar-aftd-assertall/G0_novelty.md`。

| ID | 論文（英語タイトル） | 著者 / 投稿日 | 会場・URL（API 照合） | 本サーベイでの位置づけ |
| --- | --- | --- | --- | --- |
| P70 | AFTD: An Open Programme for Auto-Formalizing Theoretical Domains | Xinrun Wang, Chang Yang, Shiji Xing, Runsheng Yu, Bo Li / 2026-12-16 | arXiv:2612.25922, https://arxiv.org/abs/2612.25922; OpenAlex `W7252632365` | 毎日論文を読み open problem と自問を Lean 4 で述べ証明する継続自律エージェント。**no model's report decides what a proof assistant can decide** を掲げ、Lean が proof/refutation、campaign bottleneck 進捗、prover policy 自己編集（凍結 150 文 bench time-travel replay + held-out split）を裁定。clean offline build（interactive 受理 128 証明を拒否）+ 3 標準公理 axiom check + Lean 報告依存グラフ + provenance/commit pin/memory。blind 双方向 Lean↔English faithfulness round trip + Lean equivalence probe（control 付き）で 1,762 mismatch / 50 vacuous を差し戻し、round trip 10,036 件中 Lean 判定 3,803・残りほぼモデル判定。73 reading days で 10,754 定理受理、2026-12-16 に 24,113 proved declarations（17,052 stated here、11,142 theorems）、open problem 69（論文由来）+48（自問）決着、approved papers 215（81/129/5）、errata 11 件で 7 論文反証。→ **Paper 4 の自律形式化パイプライン / Lean process gate / blind faithfulness round trip / 矛盾・自明・重複検査 / 長期 memory・provenance・DAG / 二層役割分離の先行研究として記録**（数学形式化対象でハードウェア RTL・定量誤差仕様・contract lint・コンパイル必須 vacuity witness・実装 mutant kill・exact-arithmetic crosscheck なし；round trip は source 忠実性ではなく Lean と agent English の一致）。 |
| P71 | Compositional RTL Verification with Theorem Proving and Model Checking | Yu Zeng, Todd Swanson / 2026-12-19 (DVCon U.S. 2027 accepted) | arXiv:2612.32439, https://arxiv.org/abs/2612.32439; OpenAlex `W7253982760` | LLM agent（Claude Code Opus 5.5）が Lean で functional spec・design-faithful model・model refines spec 証明を書き、design-independent generator が per-clock SVA + covers を生成、commercial model checker（VC Formal）が shipping RTL 上で SVA を証明、Lean bridge theorem が「全生成 SVA が成り立てば RTL port behavior は spec に許される」を述べ局所 obligation を block guarantee に合成。14-module production tensor engine data-routing block で hand 482 vs generated 182 assertions、formal core 65% vs 53%、FTA 2,143 faults 91.8% vs 89.3%（radar の 92/89 は四捨五入）、historical bug 23/24、bridge 128 obligations（63 proven / 19 by construction / 46 bounded / 0 failed）。spec 6 箇所は独立 source なし・signal map 人手・generator は 6,000 vectors で validated only・model checker/input assumptions/reset time 0・liveness model 側証明 in progress、公開 artifact URL / Lean 定理文なし。→ **Paper 7 の LLM-written Lean RTL refinement / 生成 SVA + bridge theorem 合成 / mutation・formal-core sign-off、Paper 4 の mutation・coverage による property suite 評価の先行研究として記録**（RTL を Lean に翻訳せず protocol library / ∀W / cost / pinned external RTL / four-state X なし）。 |

### 11.3 新規性リスク評価（Paper 4 / Paper 7 / Paper 3 / Paper 1 / Paper 2）

- **Paper 4**: AFTD は自律形式化、Lean を process の裁定者にする設計、blind 双方向 faithfulness round trip + Lean equivalence probe、矛盾・自明・重複検査、長期 memory / provenance / DAG、二層役割分離を先行する。AssertALL は mutation / fault detection と formal-core coverage による property suite 評価、SVA 網 completeness の bridge 担保を先行する。Paper 4 は **hardware × quantitative-error 設定（`∀ W` / `∀ t`, MXFP8 scale/round/saturation）** と **実行可能 G4 監査の実測（60 tasks / 60/60 vacuity witness / 302 logged mutants all killed / 79 reviewer-authored in log / 41 exact-arithmetic crosschecks / 853,325 assertions）** に限定し、数値は変更しない。一般手法（mutation、coverage、vacuity/triviality、faithfulness round trip、role separation、memory）の新規性は主張しない。外部 faithfulness は Paper 4 でも未自動化のまま（AFTD も Lean と agent English の一致に留まり、Lean 判定は 10,036 件中 3,803 件、blind field 評価なし）。
- **Paper 7**: AssertALL は LLM が書く Lean spec/model/refinement proof、proved model からの per-clock SVA 生成、machine-checked bridge theorem による局所 model-checking の block-level 合成、mutation/formal-core sign-off を先行する。Paper 7 の残る差別化は **Lean-native shallow RTL transition system と transcription / Yosys 生成 / pinned external OpenTitan shim link、∀W/∀N の幅・パラメータ汎用、抽象 protocol library への transfer + liveness/starvation、exact cycle cost / WCET / fixed-shift impossibility、mutation survivor → 新規 kernel-checked protocol theorem の閉ループ**。AssertALL は signal map + validated generator + model checker を信頼し RTL を Lean に翻訳せず、protocol library / width-symbolic / pinned external RTL / cost / WCET / four-state X を持たない。
- **Paper 3**: AssertALL の spec は block ごとの pure function で、柔軟な `∀ N` / `∀ AddrW DataW` protocol library・bounded-gap latency・CDC・four-state X ではない。Paper 3 の主張は変更しない。
- **Paper 1 / Paper 2 / Paper 5**: AFTD は数学形式化、AssertALL は RTL functional SVA/bridge であり、MXFP8/量子化誤差理論・近似回路の誤差界・softmax/divider とは重ならない。既存主張は変更しない。
- **判定**: 両件とも **既知先行研究として記録 / REFORMALIZATION（新規性主張は追加しない）**、マイニング不要。`docs/novelty_ledger.md` と各論文の Related Work / Non-Claims に反映する。
