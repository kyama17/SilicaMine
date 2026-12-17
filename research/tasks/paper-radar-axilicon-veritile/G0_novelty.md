# G0 再確認 — 論文レーダー 2026-12-15〜17 A 候補 (issue #108): Axilicon / VeriTile

- 日付: **2026-12-17**
- 対象: `docs/paper_radar.md` の 2026-12-15〜17 追記 A 候補 `2612.18767` (Axilicon) と `2612.23724` (VeriTile)。
- 作業域: `main` 上の文書・参考文献のみ。**Stage 3 マイニングなし**、`contract.json` / `blueprint.md` / Lean モジュール / 定理数 / registry / claims / artifact リリースは変更しない。#61 / #64 / #72 と同じく、主張境界の確定と台帳・サーベイ・関連論文の更新でクローズする。
- 判定: **両件とも既知先行研究としての記録 / REFORMALIZATION（新規性主張は追加せず、過大な主張を撤回・限定）。DUPLICATE ではない**（SilicaMine の既存定理・契約を同じ定義で再証明したものではなく、既存論文の主張範囲を狭める先行研究）。マイニング不要。

## 1. ライブ API 照合ログ（2026-12-17）

| URL | 目的 | 状態 |
| --- | --- | --- |
| `https://arxiv.org/abs/2612.18767` | Axilicon の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments | **VERIFIED** |
| `https://arxiv.org/pdf/2612.18767` | Axilicon 全 8 ページ・6 figures・3 tables の本文確認 | **VERIFIED**（`arxiv.org/html/2612.18767v1` は HTTP 404 のため PDF 抽出テキストを使用） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.18767` | OpenAlex `W7251732894`、title、publication_date 2026-12-11、 authorship、DOI | **VERIFIED** |
| `https://api.crossref.org/works/10.48550/arXiv.2612.18767` | Crossref 照合 | **UNVERIFIED（DataCite DOI のため HTTP 404 が期待値。未検証扱いではない）** |
| `https://arxiv.org/abs/2612.23724` | VeriTile の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history | **VERIFIED** |
| `https://arxiv.org/pdf/2612.23724` | VeriTile 全 15 ページの本文確認 | **VERIFIED**（`arxiv.org/html/2612.23724v1` は HTTP 404 のため PDF 抽出テキストを使用） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.23724` | OpenAlex `W7252496021`、title、publication_date 2026-12-15、authorships、DOI | **VERIFIED** |
| `https://api.crossref.org/works/10.48550/arXiv.2612.23724` | Crossref 照合 | **UNVERIFIED（DataCite DOI のため HTTP 404 が期待値。未検証扱いではない）** |

照合の整合性: 両件とも arXiv abs の `citation_title` = OpenAlex `title` = PDF タイトル、著者順も一致。会場は確認できず「arXiv 2026」とだけ記載する（推測で会議名を補わない）。

## 2. 書誌ファクト（VERIFIED）

| 項目 | Axilicon | VeriTile |
| --- | --- | --- |
| arXiv | `2612.18767v1` [cs.AR] | `2612.23724v1` [cs.AI] |
| 正式タイトル | *Axilicon: Lean 4 Framework for Multi-Level Hardware Verification* | *VeriTile: Machine-Checked Verification of Triton Kernels with LLM Agents* |
| 著者 | Bhuvanesh S Kayarabettu（abs 表記; OpenAlex は Bhuvanesh Sathish Kayarabettu、University of Wisconsin–Madison） | Zenan Li, Ziran Yang, Mike He, Zhaoyu Li, Aarti Gupta, Kaiyu Yang（6 名） |
| 投稿日・版 | **2026-12-11**（v1, 16:18:17 UTC）、8 pages, 6 figures, 3 tables | **2026-12-15**（v1, 04:51:07 UTC）、15 pages |
| OpenAlex | `W7251732894`（publication_date 2026-12-11, preprint / arXiv） | `W7252496021`（publication_date 2026-12-15, preprint / arXiv） |
| DOI | `10.48550/arXiv.2612.18767` | `10.48550/arXiv.2612.23724` |
| 会場 | 確認できず → **arXiv 2026** | 確認できず → **arXiv 2026** |

## 3. 本文から確認した主張・手法・スコープ

### 3.1 Axilicon（PDF 全文で確認）

- **Lean Chip Engine**: Yosys 0.33 の word-level RTL netlist（`R`）、LibreLane の Yosys 0.62 + ABC による sky130 gate netlist（`G`）、place-and-route 後の routed netlist（`P`）を実行可能な Lean 4 モデルへ変換するコンパイラ。セルごとに固定規則を持ち、Yosys simulation library の undefined value を **free input** にし、正確な規則のないセルは拒否する。Yosys 0.33 の 93 cell 中 60 mapped / 24 refused / 9 dropped、sky130 HD 428 cell 中 379 mapped（LibreLane が synthesis に使う 243 cell は 229 mapped / 6 filler dropped / 8 refused）。モデルはパラメータ設定ごとの **1 instance** であり、幅を量化しない（本文 §III-D: "each proof here is about one instance of a design"）。
- **Trust base / validation**: cell library を Icarus Verilog と Yosys evaluator に対して differential testing し、sample ごとの一致を `decide` で kernel 検証（RTL combinational 48 cells / 9,648 theorems、storage 15 cells / 3,972、sky130 379 cells / 9,498、memory 40 random configurations）。sampling であり元 RTL との完全等価の証明ではない。SAT (`bv_decide`) は Lean compiler を追加で信頼し、Yosys front end（R と G で共有）と engine、specification が trusted base に残る。vacuity/completeness は "no cover goal" と明記。
- **多階層 refinement**: Proof 1 `R` meets spec、Proof 2 `G` refines `R`、Proof 3 `P` refines `G` を、generic な refinement framework（event map、input map + free-x witness、output relation、state relation `ρ`）と per-event/per-output cut で証明し、simulation theorem で全 run へ持ち上げる。`ρ` は LEC 同様に名前 + hint で提案し、wrong pair は cut で落ちる。Proof 2 は FIFO の clock-crossing register で **word shadow と bit shadow の不一致**により閉じず、source clock ごとに shadow を reset する修正を next step としている。
- **Event / CDC model**: clock と async reset の各入力 bit を独立 event とし、1 step = 1 toggle。初期状態は自由。clock を読む register の capture について、crossing source の bit ごとに shadow と mask を持ち、**任意の old/new 混在**（bit ごと独立、divergent synchronizer は別 mask）を許す。logic は混在入力を見る。single source が 2 経路で届く 1-bit glitch は表現しない。**settling time と MTBF、reset release 時の recovery/removal はモデル外**（STA/assumption）と明記。reset deassert は register を変えないため model 上 choice なし。
- **適用例（3 つの外部 open-source design）**:
  - ZipCPU `wb2axip` dual-clock FIFO（R 34 cells / G 474 cells）: `R` 上で documentation 由来 12 properties（順序・loss/duplication なし・flag clear の遅延上限など）を 4 環境仮定・capacity 9・flag lag 4 read / 3 write・582 crossing masks の下で証明。Proof 3（routed が gate を refine、1,543 cuts、385 FFs）は成立、Proof 2 は上記 shadow 制約で未閉。
  - ZipCPU `wb2axip` AXI4-Lite crossbar（4 masters → 8 slaves、R 4,116 cells / G 10,698 cells、G 側 2,244 FFs）: `R` 上で 2 properties（reset 後に全 VALID が low、clock falling edge で output 不変）を証明（Proof 1）。2,264 cuts で scale を確認。Proof 2/3 は "Proved 1" と表記。
  - Tiny Tapeout TPU（2×2 signed int8 systolic capacity、`ECE298A-TPU`; R 168 cells / G 2,396 cells）: datasheet 由来 3 properties（行列積 AB の byte 出力・DONE・bidirectional pin 向き）を Proof 1、Proof 2/3（各 184 cuts）まで全 chain 成立。datasheet の signed 16-bit は (−128)(−128)+(−128)(−128)=32768 が収まらないため mod 2^16 と明記。
- **非主張**: 1 parameter setting ごとの netlist 証明（∀W/∀N なし）。cycle cost / WCET / latency なし。STA/DRC/LVS は別。4-state の persistent X / X-optimism モデルではなく、undefined x を free input、metastability を old/new bit choice として全 choice に量化する two-state over-approximation。analog metastability / settling / MTBF / reset release は model 外。specification の completeness/vacuity は未証明。

### 3.2 VeriTile（PDF 全文で確認）

- **Triton-in-Lean**: Triton-style DSL を Lean に埋め込み、kernel body をほぼ行単位でコピーし、LLM なしの elaborator が型付き AST に変換。詳細な実行意味論（memory / registers / program ID の deterministic interpreter、masked load/store、precision/cast 保持）を持つ。source check（構造比較）と differential testing（kernel ごと 3〜5 入力、出力差 < 2e-2）を faithfulness の evidence とし、proof ではないと明記。
- **適用範囲**: masked load/store、block pointer、reductions、dot、loops、casts（FP32/FP16/BF16/FP8/int）、一部 atomics。concurrent execution（races/barriers）、shared memory、async copies、fixed-width integer overflow はモデル外。program instance を個別に実行し、write footprint が互いに素な場合に grid 全体へ merge。TMA / `dot_scaled` / gather / histogram / topk などは未対応。定量誤差界なし。
- **Floating-point equivalence modulo rewrite rules**: FP operation/cast を precision 付き uninterpreted function とし、reduction は任意の addition tree。rule は guard 付きの小さな scalar expression の局所 rewrite のみ（loop/reduction/memory の性質は rule にできない）。exact rules（FP32 加算交換則、small integer conversion など）は bit-level IEEE-754 FP32 実装に対して Lean で証明。approximate rules（reassociation、division→reciprocal など）は GPU 上で **bias check**（信頼区間が ±0.05 ULP 内）と **error amplification check**（peak error 比 ≤ 10）を通ったものだけを明示的 assumption として採用。54 tested / 36 admitted、FP32 exact rules のみ。approximate rule 使用時は kernel 全体の数値誤差界を与えないと明記。refutation は rules を満たす解釈と反例入力を与える。
- **TileProver**: LLM coding agents（Codex / Claude Code / Pi）向けに、loop/memory/math/FP の **reusable lemma library**、specialized tactics（`split_equiv` / `solve_fp` / `disprove`）、MCP tools を提供。lemma library は完了 proof から補助 lemma を一般化して自動構築。final proof check は Lean Comparator ベースの独立 checker で、**元の theorem と参照 definition の snapshot を取り、statement/definitions が不変であること、sorry なし・標準 axiom 以外なし・sandbox で kernel accepts を確認**。tested rules は元 theorem の assumptions 経由でのみ入る。
- **Benchmark / 数値**: VeriTileBench 518 tasks（TritonBench-G 184 kernels、PyTorch/Triton issues 65 pairs = 35 benign + 30 buggy、pretraining 269 pairs）。417/518 formalized（67.7%–96.2%）。GPT-6 Astra + Codex、8h/goal で real correctness 176/177（99.4%）、FP equivalence 391/417（364 proved + 27 refuted、93.8%）。lemma library + tactics の ablation は 4 LLM/harness 構成すべて・全 subset で成功率を 3.4–31 pt 改善（2h/attempt）。FlashAttention forward の real correctness も証明。
- **非主張**: Triton compiler/runtime/GPU hardware の lowering 正しさは対象外。source check/differential test は proof ではない。stepwise rewrite rules は局所 scalar expression に限定。tested rule は統計証拠であり kernel 全体の numerical error bound ではない。Lean proof は formalized kernel と明示仮定についてのみ保証。

## 4. 先行研究表（API / 本文裏取り済み）

| 先行研究 | 裏取り | 既出の主張 | SilicaMine との重なり |
| --- | --- | --- | --- |
| **Axilicon** `2612.18767` | abs + PDF 全文 + OpenAlex `W7251732894` **VERIFIED** | Yosys RTL / sky130 gate / routed netlist → Lean 実行モデル、cell 単位固定規則 + 未定義値 free input + 拒否、cell library の sampled differential test、多階層 refinement（generic simulation + per-event cuts）、clock/reset event 分離 + crossing mask による **任意 old/new 混在（any resolve）**、dual-clock FIFO 12 properties + AXI4-Lite crossbar 2,244 FFs + TPU 2×2 systolic multiplier | Paper 7 の RTL→Lean link、Yosys モデル生成、階層 refinement、cell 差分検証、CDC any-resolve、FIFO / AXI4-Lite の unbounded-time 性質証明に直撃。Paper 3 の dual-clock FIFO / AXI4-Lite 記述と Paper 1 の systolic datapath、Paper 8/9 の X / metastability 境界にも境界設定として関係 |
| **VeriTile** `2612.23724` | abs + PDF 全文 + OpenAlex `W7252496021` **VERIFIED** | Triton DSL の Lean 埋め込みと形式意味論、FP equivalence modulo explicit rewrite rules（exact は Lean 証明、approximate は GPU 統計検証して明示的 assumption）、**reusable lemma library + specialized tactics (TileProver)** による LLM proof 支援、**snapshot 付き独立 checker**（statement/definitions 不変・sorry/余分な axiom なし）、518 task benchmark | Paper 1 の数値 kernel / FP 検証、Paper 4 の補題メモリ / 独立 checker / LLM 証明エージェント手続きに直撃。MXFP8 scale / 定量誤差界 / ハードウェア RTL は対象外 |
| TensorLean `2612.05654` / Rtl2lean `2607.16855` / CircuitProver `2607.27259` / LeanHardware `2612.05355` / ASIClib | 既存サーベイ・論文 G0 **VERIFIED** | PTX の inductive round-off bound、SV→Lean、agentic circuit proof library、intent→RTL unbounded refinement、Yosys→Lean models | 既に Paper 1 / 3 / 4 / 7 / 8 / 9 の Related Work に反映済み。Axilicon / VeriTile はさらに特定の主張を先行研究化する |
| ProofLoom `2609.34960` / Turing Agent `2611.21299` / Paper2Lean `2611.26272` / LAIF `2612.01141` / SpecBridge `2612.01482` / Diffo `2612.15219` / claimcheck `2610.17358` | 既存 G0 **VERIFIED** | 独立レビュー、adversary、vacuity、frozen contract、独立 Judge、lemma memory、compile≠faithful、transfer problem | Paper 4 の新規性境界は既に「ハードウェア×定量誤差仕様 + 実行可能 G4 監査」に限定済み。VeriTile は lemma memory と独立 checker の先行をさらに補強 |

## 5. Paper 別の影響・撤回すべき主張・残存差別化軸

### 5.1 Paper 1 `mxfp8-accelerator`（および Paper 2 `approx-refinement` の関連項）

- **重なる点**: VeriTile は FP32 exact rewrite rules を Lean で検証し、approximate rewrite を GPU 統計で選別して明示的 assumption として扱う。Triton kernel の Lean 形式化・equivalence proof は GPU kernel 数値検証の先行研究。Axilicon の TPU は 2×2 int8 systolic multiplier の機能的 refinement と mod 2^16 仕様を証明する。
- **撤回・限定**: 「Lean で FP kernel の数値等価を扱う」「FP rewrite を explicit assumption として使う」「LLM に補題・タクティクを供給して証明させる」を新規性として主張しない。
- **残存差別化**: Paper 1 の寄与は **低精度/近似ハードウェアの定量誤差理論** — INT4/INT8/FP8 E4M3 surrogate、E8M0 共有指数 $2^{s-127}$ の代数、MXFP8 block-dot / tiled / outlier coupling、$\forall N,\forall t$ の systolic datapath 誤差分解、飽和 accumulator / reduction tree / stochastic rounding。VeriTile は FP32 exact rules のみで shared exponent / E8M0 / quantization error bound を持たず、approximate rules は kernel 全体の誤差界を与えない。Axilicon は数値誤差 index / MXFP8 / scale policy を持たず、TPU も固定 2×2 int8 の機能的証明。Paper 1 の Related Work に VeriTile（FP equivalence modulo rules / tested assumptions）と Axilicon（fixed-instance systolic functional refinement）を追加。

### 5.2 Paper 3 `protocol-library`

- **重なる点**: Axilicon は外部 dual-clock FIFO の documentation 由来 12 properties を unbounded run で証明し、AXI4-Lite crossbar でも reset/edge の 2 properties を固定 instance 上で証明している。CDC の any-resolve / per-bit old-new 混在モデルも明示的。
- **撤回・限定**: 「Lean 4 で dual-clock FIFO / AXI4-Lite / CDC の unbounded-time 性質を証明する」「clock/reset ごとの event モデルと any-resolve crossing を扱う」ことを新規性として主張しない。
- **残存差別化**: Paper 3 は **importable な任意幅・任意 payload・任意深さ/ポート数・全時刻の再利用可能 protocol theorem library**（`ValidReady` / `SkidBuffer` / `SyncFifo` / `RoundRobinArbiter` / `Axi4Lite` / `TileLinkUL` / `CdcFifo` + bounded-gap latency / ONFI timing）。Axilicon の properties は **固定パラメータ netlist instance（capacity 9, 4→8 crossbar）に対する design-local 証明**で、∀W/∀N の library API でも liveness/starvation や cycle cost の transfer でもない。Paper 3 の Related Work / Comparison table / §CDC scope に Axilicon を追加し、introduction の「none provides reusable unbounded-time protocol statements」を「design-local な unbounded-time 証明は Axilicon にあるが、再利用可能なパラメトリック protocol theorem library はない」と限定。

### 5.3 Paper 4 `agent-audit`

- **重なる点**: VeriTile の TileProver は **reusable lemma library + specialized tactics** を LLM agent に供給し、完了 proof から補助 lemma を一般化して自動構築、4 LLM/harness 構成すべてで成功率を改善する。さらに Lean Comparator ベースの **独立 checker が元 theorem/definition の snapshot に対して statement/definitions の不変性・sorry なし・余分な axiom なしを検査**する。これは SilicaMine の lemma memory / tactics / frozen statement / 独立監査の考え方に直接先行する。
- **撤回・限定**: 「検証済み補題メモリ」「専用タクティク」「LLM 証明エージェント」「元 statement/definitions の不変性を独立 checker で確認」を新規性として主張しない（定理文の snapshot 固定と axiom/sorry 検査は VeriTile が先に明示）。
- **残存差別化**: Paper 4 の残存主張は既存の G0 再確認どおり **(a) ハードウェア × 定量誤差仕様（$\forall W/\forall t$、MXFP8 scale、rounding/saturation）** と **(b) 実行可能な G4 敵対監査**（contract lint + コンパイル必須 vacuity witness + 全 semantic mutant 非零 kill + exact-arithmetic cross-check の実測）。VeriTile は kernel の functional correctness/equivalence と proof-agent 支援が主で、vacuity witness や mutant adequacy は持たない。Paper 4 の Related Work / Non-claims に VeriTile を追加し、数値・Limitations は変更しない。

### 5.4 Paper 7 `rtl-link`

- **重なる点**: Axilicon は Yosys netlist から Lean 実行モデルを生成し、cell 単位固定規則・未定義値 free input・拒否規則、sampled cell differential test、RTL→gate→routed の多階層 refinement、event ごとの clock/async reset と any-resolve CDC を持つ。ZipCPU dual-clock FIFO と AXI4-Lite crossbar、2×2 systolic TPU に適用。RTLリンク・Yosys 生成・refinement・CDC の広い主張は先行研究。
- **撤回・限定**: 「Yosys netlist を Lean モデルへ変換する」「マルチレベルの RTL→gate→routed refinement を行う」「cell library を差分テストする」「CDC metastability を any-resolve として扱う」「dual-clock FIFO や AXI4-Lite の unbounded-time 性質を Lean で証明する」を新規性として主張しない。Axilicon は shared Yosys front end と spec を trusted base に残し、Proof 2 の CDC shadow 制約も明記している点を正直に書く。
- **残存差別化**: Paper 7 の残る主張は (i) **任意幅 `∀ W` の生成 netlist 等式**（Yosys JSON の幅族から法則を検査し、生成 Lean テンプレートへ持ち上げる `yosysSkidParam_trace` / `yosysFifoParam_trace`、depth の $2^k$ 境界と sampled table）、(ii) **commit + shim + Yosys image で pin した外部 OpenTitan ブロック**（`prim_fifo_sync` / `prim_arbiter_ppc` / `prim_fifo_async`）の kernel link と abstract protocol library への性質移送（liveness/starvation 含む）、(iii) **exact AXI4-Lite write cost / sharp WCET / fixed-shift latency 不可能性**、(iv) **mutation-guided spec blindspot 発見ループ**。Axilicon は 1 parameter setting ごとの netlist instance 証明で ∀W/∀N はなく、cycle cost/WCET、抽象 protocol library への transfer、spec mutation audit を持たない。Paper 7 の Related Work / Differentiation / Limitations に正直に追加。

### 5.5 Paper 8 `xfree-semantics`

- **重なる点**: Axilicon は Verilog の undefined x を free input、CDC capture を old/new bit mask の自由選択として扱い、全 choice に対する proof を行う。two-state の over-approximation として X を扱う先行例。
- **撤回・限定**: 「X / unknown を自由入力・非決定選択として two-state で扱う」ことを新規性にしない。
- **残存差別化**: Paper 8 は **four-state value (0/1/X/Z) と式演算の抽象写像、XFree predicate 下の two-state refinement theorem、X-optimism の必要性 witness、状態付き X-taint detector と幅一般化**。Axilicon は two-state の free choice で persistent four-state X や X-optimism の抽象定理・stateful detector を持たない。Related Work の "Two-state foundations" に追記。

### 5.6 Paper 9 `silicon-boundary-x`

- **重なる点**: Axilicon は CDC の metastability を any-resolve としてモデル化するが、settling time / MTBF / reset release の recovery-removal を **明示的にモデル外**とし、4-state の persistent X や `LatencyRefines` の障害定理は持たない。
- **撤回・限定**: 「CDC の old/new 混在を扱う」「reset/clock を独立 event にする」ことを新規性にしない。
- **残存差別化**: Paper 9 は境界ごとの four-state X 持続（timing sticky X、async reset release、SRAM collision、uninitialised SRAM、power retention）と explicit witness stream による sub-unity `LatencyRefines` 盲点。Axilicon のモデル外事項と非重複を Related Work / Non-claims に明記。

## 6. 判定と falsifier（確実な新規性）

### 判定

- **Axilicon: REFORMALIZATION（既知先行研究として記録、新規性主張は追加しない）。マイニング不要。** Paper 3 / 7 の RTL link・refinement・CDC any-resolve・FIFO/AXI4-Lite の wide claims は撤回・限定し、残余主張を「∀W/∀N parametric library / width-symbolic generated link / pinned external shim / cycle cost / spec mutation」に絞る。Paper 8 / 9 は four-state X 境界の差別化を維持。Paper 1 は数値誤差理論の差別化を維持。
- **VeriTile: REFORMALIZATION（既知先行研究として記録、新規性主張は追加しない）。マイニング不要。** Paper 4 の「補題メモリ・専用タクティク・独立 statement snapshot checker」は先行研究として撤回し、Paper 4 は hardware × quantitative-error + executable G4 audit に限定。Paper 1 は MXFP8/低精度 quantitative error theory の差別化を維持（VeriTile は FP32 exact rules と tested assumptions で kernel 全体の誤差界なし）。
- どちらも `DUPLICATE` ではない（SilicaMine の specific target/theorem を同一定義で再証明したものではない）。ただし **SilicaMine の新規性主張として使える広い枠組みは撤回**し、残存主張の falsifier を以下に固定する。

### Falsifier（これを観測したら残存主張を格下げ・撤回する）

1. **Paper 7 width-symbolic / external link**: Axilicon またはその後継が Yosys 由来 netlist に対して `∀ W` / `∀ N` の parametrized 定理、abstract protocol library への liveness/starvation transfer、または kernel-checked cycle cost / WCET / fixed-shift impossibility を示した場合、あるいは `yosysSkidParam_trace` / `yosysFifoParam_trace` が実は有限幅の列挙・定義的 `rfl`・既存 fixed-instance 定理の再包装に還元され独立した幅法則・schema lemma を生まない場合、Paper 7 の差別化は engineering note に格下げ。
2. **Paper 3 reusable protocol library**: Axilicon（または後継）が dual-clock FIFO / AXI4-Lite の性質を任意幅・任意深さ・任意 payload の importable library API として機械検証し、bounded-gap latency や liveness まで含めた場合、Paper 3 の重なりは library packaging に縮小。現時点の全文は固定 parameter setting の design-local 証明であり、この falsifier は未発火。
3. **Paper 1 quantitative error theory**: VeriTile またはその後継が shared E8M0 exponent / MXFP8 block scale policy / quantization error bound を formalize し、approximate rewrite rules から kernel 全体の数値誤差界を導出した場合、Paper 1 の差別化はハードウェア systolic/saturation 側へ縮小。現時点は FP32 exact rules のみ・kernel error bound 非主張で未発火。
4. **Paper 4 G4 audit**: VeriTile または他エージェントが vacuity witness + semantic mutation adequacy + exact-arithmetic cross-check を hardware × quantitative-error 仕様に適用した場合、Paper 4 の差別化は measurement scale のみに縮小。現時点は lemma/tactic/agent と independent checker であり、G4 の mutant/vacuity は非対象で未発火。
5. **Paper 8/9 four-state X boundaries**: Axilicon または後継が four-state persistent X / X-optimism の抽象定理、stateful X detector、または boundary-specific `LatencyRefines` 障害を証明した場合、Paper 8/9 の boundary 差別化は再評価。現時点は two-state free choice / any-resolve で、settling time・reset release はモデル外と明記。

## 7. 編集方針（実行内容）

- `docs/novelty_ledger.md`: issue #108 の G0 再確認行を追加（Axilicon / VeriTile、判定、残存主張、falsifier、参照ファイル）。
- `docs/survey_itp_hardware.md`: Axilicon を §4 / §8.4 に追加（N の扱いを明記）。
- `docs/survey_research_agents.md`: VeriTile / Axilicon を §2.1 / §2.2 / §5.11 に追加（Cumulative 更新）。
- `docs/survey_llm_fv_and_approx.md`: VeriTile / Axilicon を §7 と §9.3（新規性リスク評価）に追加。
- Papers 1 / 3 / 4 / 7 / 8 / 9: Related Work / Non-Claims / scope の該当箇所に Axilicon / VeriTile の引用と境界を追加し、references.bib に VERIFIED な書誌を追加。定理・Lean ソース・数値・artifact メタデータは変更しない。
- **contract.json / blueprint.md は作成しない**: 新規マイニングを行わない G0 境界再確認でクローズする（#61 / #64 / #72 の前例に従う）。

## 8. UNVERIFIED / 注意

- 両論文とも arXiv HTML URL は 404 だったため、本文確認は arXiv PDF 抽出テキストで行った。abs の `citation_*` と OpenAlex で書誌を照合済み。
- Crossref は arXiv DOI（DataCite）を収録せず 404。未検証ではなく abs / OpenAlex で代替照合済み。
- 会場・出版社は確認できないため「arXiv 2026」のみ記載。推測で NeurIPS / CAV / DAC 等を補っていない。
- Axilicon の実装リポジトリ・artifact は本文に URL の明示がなく、本 G0 ではコード監査・再現実験をしていない。数値は論文本文・Table II/III の記載を転記した。
- VeriTile の GitHub URL `https://github.com/VeriInfra-Lab/VeriTile` は本文に記載されているが、本 G0 では clone / 再実行していない。数値は本文 Table 3 / Figure 5 / Table 4 の記載を転記した。
- 論文の `Proved` / benchmark 数値は著者報告のスナップショットであり、独立再実行による検証はしていない。
