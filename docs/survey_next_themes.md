# SilicaMine 次期研究テーマ調査（decision memo）

- **作成日**: 2026-11-28
- **種別**: 研究メモ（論文ではない）。新規性・Lean 4 実装可能性・現行ライブラリとの整合で候補を順位づけする。
- **入力**: `AGENTS.md`, `docs/HANDOFF.md`（24/24 targets, 298 theorems, 23 modules, 526 declarations）,
  `docs/survey_itp_hardware.md` (ITP), `docs/survey_llm_fv_and_approx.md` (LLM), `docs/survey_research_agents.md` (AGT),
  `README.md`, `mine_registry.json`, `papers/README.md`, `research/memory/lemma_index.json`。
- **引用記法**: 3 つのサーベイで `[P#]`/`[R#]`/`[G#]`/`[F#]` の番号が衝突するため、
  `[ITP:P1]` = `survey_itp_hardware.md` の P1、`[LLM:P1]` = `survey_llm_fv_and_approx.md` の P1、
  `[AGT:F7]` = `survey_research_agents.md` の F7 と**必ず接頭辞つき**で書く。これら 3 ファイルに無い文献は引用しない。

---

## 1. エグゼクティブサマリ（上位 3 件）

**1位 C01 — 飽和分散型リダクションツリーの誤差代数**（`SilicaMine/Approx/SatTree.lean`）
（2026-11-28 G0 で再スコープ済み。`research/tasks/sat-tree/G0_novelty.md`）
現行の誤差保証は「1 本の chain（systolic）」と「1 個のアキュムレータ（sat accum）」に閉じており、
実際の MXFP8 MAC が使う **多段リダクションツリー（部分和を各段で飽和・再スケールする）** は未証明である。
既存の `systolic_chain_error_decomposition` / `satClamp_lipschitz` / `mx_multi_block_dot_error_bound` を
「段数 `d` に関する帰納」に組み替えるのが本体で、新しい数学は「飽和の非線形性が段ごとに加算されること」の
monotone penalty 補題にある。DAC/ICCAD の既存論文に 1 節追加できる形で、実装コストは中程度。
**最初の補題**: `pairTree_step_error` — 飽和付き 1 段ペア加算で
`|satAdd (a+b) - (a+b)| ≤ satPenalty a b` かつ誤差上界が段を跨いで加算的であること。

**2位 C07 — ブロックスケール付きフォーマット変換の誤差**（`SilicaMine/Approx/FormatConvert.lean`）
（2026-11-28 G0 で再スコープ済み。`research/tasks/mx-format-convert/G0_novelty.md`）
MXFP8（E8M0 共有指数 + E4M3 要素）から BF16/FP16 への変換は、実際のアクセラレータの出口で必ず起きるが、
「要素丸め」と「共有指数の再選択」が**二重丸め**になるため、既存の `mx_block_dot_error_bound` を
そのまま流用できない。ここは Lean 4 側に前例が無く（確認範囲、§5）、しかも証明は
`bf16Round` の相対誤差 1 本と、指数境界の case split に還元できる。効果対コストが最も良い。
**最初の補題**: `bf16Round_rel_error` — `x ≠ 0 → |bf16Round x - x| ≤ 2^(-8) * |x|`
（`bf16Round` は 8-bit significand の round-to-nearest surrogate。IEEE 準拠は主張しない）。

**C15（2026-11-29 追加・G0–G4 完了）— ONFI 6.0 タイミング契約（`SilicaMine/Spec/OnfiTiming.lean`）**
`docs/survey_timing_verification.md` の調査から派生。NAND コントローラの worst-case 読み出し/書き込み/消去
レイテンシを、データシートの `tR/tPROG/tERS` をパラメータとして証明する。ポーリング量子化は 1 周期未満、
タイマ・タイムアウト・リトライ上限、データシート改訂に対する単調性を含む。分類は REFORMALIZATION（工学）。
**C16（2026-11-29 追加・G0–G4 完了）— 期限付き anytime / early-exit 近似（`SilicaMine/Approx/AnytimeRefinement.lean`）**
`DeadlineRefines` と収縮写像の残差停止則を組み合わせ、データ依存の潜時でも期限と誤差予算を
同時に満たすことを証明。分類は REFORMALIZATION ＋ 新規候補（a posteriori 停止則の合成）。
**3位 C12 — レイテンシ／スループット付き定量 refinement**（`SilicaMine/Core/LatencyRefinement.lean`）
`ApproxRefines ε` は「観測値の差」しか持たず、パイプライン段数・スループット・stall の**時間コスト**を
表現できない。`(ε, latency, period)` の 3 添字に拡張すると、`approxRefines_seq_lipschitz` 系の合成定理が
「誤差は加算、レイテンシも加算、スループットは min」という形で再利用できる。CPP/FMCAD 向きの
基礎貢献で、既存 23 モジュールの `run` 意味論を壊さずに `TimedCircuit` を追加する設計にする。
**最初の補題**: `pipe_refines_latency` — `k` 段レジスタパイプラインは厳密実装の
`LatencyRefines 0 k`（誤差 0、レイテンシ `k`）であること。

> 3 件はいずれも「既存モジュールの上に 1 モジュール足す」形で、G0 の再形式化判定を受けたら
> 主張を「新規定理」から「Lean 4 ライブラリ／artifact」に切り替える（§5）。

---

## 2. 候補表（14 件）

new Lean: S = 〜1 週、M = 2〜4 週、L = 1〜2 か月以上。novelty は §5 のラベルに基づくリスク。

| id | theme | core claim（何を定理にするか） | 再利用する SilicaMine モジュール | new Lean | novelty risk | venue fit | 外部ツール依存 |
|---|---|---|---|---|---|---|---|
| C01 | 多段リダクションツリー + 分散飽和 | 深さ `d` の飽和付き加算木の誤差 ≤ 段ごとの丸め項の和 + 累積飽和 penalty。`∀ d, ∀ N` | `Approx.MXFP8`, `Approx.SystolicArray`, `Approx.SaturatingAccum`, `Core.ApproxRefinement` | M | 中 | DAC / ICCAD | なし |
| C02 | NaN/Inf を扱う FP8 意味論 | 有限 surrogate `fp8ToReal` が FLoPS/FloatLib の意味論と**非 NaN 入力で一致**し、既存誤差界が保存される | `Approx.FP8`, `Approx.MXFP8`, `Approx.UniformQuant` | M | 高（再形式化） | FMCAD / ITP | FloatLib/FLoPS の版固定 |
| C03 | フル AXI4（ID/burst/interleave/outstanding） | ID ごとの ordering、burst 境界、outstanding 数の保存。`∀ AddrW DataW IDW` | `Protocol.Axi4Lite`, `Protocol.SkidBuffer`, `Protocol.SyncFifo` | L | 高（工学） | FMCAD / CAV tool | eXpect 相当の SVA 対応表（手動） |
| C04 | マルチマスタ fabric 合成 | N×M crossbar の deadlock freedom と (master, ID) ごとの response ordering。`∀ N M t` | `Axi4Lite`, `TileLinkUL`, `RoundRobinArbiter`, `SyncFifo` | L | 高（未確認） | FMCAD / ICCAD | なし（RTL は自作） |
| C05 | CDC / 非同期 FIFO（Gray code） | 2 クロックドメインで Gray pointer の 1 bit 変化・occupancy 非破壊・data integrity を任意の相対速度で | `SyncFifo`, `Circuit`, `BitVecExt`, `RoundRobinArbiter` | L | 低（工学） | FMCAD / CAV tool | なし |
| C06 | 近似除算器 / 平方根の誤差界 | `k` 反復後の商の相対誤差 ≤ `2^(-k)` 型の界と、量子化との合成 | `Approx.ApproxMul`, `Approx.SystolicArray`, `Core.Circuit` | S–M | 高（再形式化） | ICCAD / DATE | なし |
| C07 | MXFP8 ↔ BF16/FP16 変換誤差 | 要素丸め + 共有指数再選択の二重丸めで、変換後誤差 ≤ 旧誤差 + `2^-8 * max|x|` | `Approx.MXFP8`, `Approx.FP8`, `Approx.UniformQuant`, `Core.ApproxRefinement` | S–M | 低 | DAC / ICCAD | なし |
| C08 | 確率的丸めの集中不等式 | `T` 回の確率的丸め誤差和について `Pr[|Σ err| ≥ τ] ≤ 2 exp(-c τ²/T)`（有限 `T`、独立 Bernoulli） | `Approx.SaturatingAccum`（`piExpect_*`, `stochastic_round_variance_bound`） | L | 中 | CAV / FMCAD | Mathlib の確率 API のみ |
| C09 | attention/softmax の近似誤差 | logit の sup 誤差 `δ` に対し softmax 出力の `ℓ1` 誤差 ≤ `2δ`（有界域仮定つき）、MXFP8 内積誤差と合成 | `Approx.MXFP8`, `Approx.SystolicArray`, `Approx.UniformQuant` | M–L | 高（未確認） | DAC / ICCAD | なし |
| C10 | structured pruning / 2:4 sparsity | 大きさ上位 2 個を残す mask の誤差が、群内 3〜4 番目の `|w|` で抑えられ、かつ 2:4 mask の中で最適 | `Approx.UniformQuant`, `Approx.MXFP8`, `Approx.ApproxMul` | S | 中（未確認） | DAC / ICCAD | なし |
| C11 | Verilog subset の機械検証意味論 | 合成可能 subset の deep embedding と、RTL step と Lean step の one-step co-simulation | `Core.Circuit`, `Spec.BVDecideBridge`, `rtl/*.sv` | L | 高（工学） | FMCAD / CAV | パーサ / Verilator（任意） |
| C12 | レイテンシ付き定量 refinement | `LatencyRefines ε l C F` の合成則（誤差加算・レイテンシ加算）と k 段パイプラインの instance。throughput は protocol library に委譲 | `Core.ApproxRefinement`, `Core.Circuit`, `Protocol.ValidReady`, `Approx.MXFP8Systolic` | M | 中（未確認） | CPP / FMCAD / ITP | なし |
| C13 | proof-carrying benchmark harness | 各タスクが contract + vacuity + ≥3 killed mutants を同梱し、機械採点できる leaderboard | `research/tasks`, `scripts/audit_runner.py`, `mine_registry.json` | S（Lean 外） | 低（工学） | CAV artifact / NeurIPS D&B | CI のみ |
| C14 | LLM-agent ablation（記憶 vs 無記憶） | lemma-memory の有無と mutant 著者の独立性が、proof round 数・再利用 rate・mutant survival に与える効果 | `research/logs/proof_log.jsonl`, `research/memory/lemma_index.json` | なし（実験） | 低（工学） | CAV / NeurIPS D&B | モデル API（従量） |

---

## 3. 詳細ノート

### C01 飽和分散型リダクションツリー
**新規性**: `systolic_chain_error_bound` は直列 chain、`satAcc_error_bound` は単一アキュムレータで、
両者を「木の各段が飽和する」設定で合成した定理は無い。MXFP8 の部分和を各段で E8M0 に再スケールする
実装は一般的だが、その誤差が段数 `d` に対しどう増えるかは機械検証されていない（§5 の確認範囲）。
**証明する内容**: 葉の丸め誤差 → 各段の `satClamp` 誤差 → 根の出力、の 3 項分解。balanced tree なら
`err ≤ d * (ε_mul + ε_add) + Σ_l satPenalty_l`。非 2 冪 `N` は「最後の段に 1 個だけ繰り上げる」規則を固定して扱う。
**主な障害**: 木の形（任意 `N`, 任意 arity）を dependent な再帰で表すこと。`satPenalty` は
`overflowPenalty_mono` を使うが、clamp が非線形なので「段ごとの penalty の和」が
「最終出力の誤差」を上回ることを示す順序補題が要る。
**kill criterion**: 分解定理が「中間段で飽和しない」仮定を要求し、実質 no-overflow の場合しか覆えないなら、
「分散飽和」の主張は空虚。その時点で C01 を捨て、飽和なし木（C01' として小さい）に縮退させる。

**G0 結果（2026-11-28）**: `research/tasks/sat-tree/G0_novelty.md`。
FPT 2005 が飽和加算の非結合性と prefix-tree 化を既に扱い、ICCAD 2022 と低ビットアキュムレータ研究が
経験的評価を与えている。加法的 penalty 界は三角不等式なので主結果にしない。
代わりに **「最後に一度だけ飽和するのが最適」**（任意の木の誤差 ≥ 最終 clamp の誤差）と、
**exact sum が範囲内でも分散飽和が厳密に悪化する witness** を主結果にする。


### C02 NaN/Inf を扱う FP8 意味論
**新規性**: 現行 `FP8.lean` は 256 パターン全てに有限値を割り当てる surrogate で、NaN を有限値に潰している。
FloatLib `[ITP:R6]`/`[LLM:P35]`、FLoPS `[LLM:P36]` は意味論を持つが、SilicaMine の誤差定理との**橋渡し**は無い。
**証明する内容**: (1) 有限・非 NaN パターンでの一致 `fp8ToReal = flopsToReal`、(2) NaN/Inf の伝播代数
（`NaN ⊕ x = NaN` 等）が monotone であること、(3) 一致域では既存 `fp8_e4m3_round_error_bound` が保存されること。
**主な障害**: 外部ライブラリの版固定と、E4M3 が汎用 format から導出できるかの確認。Lean 4 の FP は
「core はモデルのみ、外部は発展途上」`[ITP:R6][ITP:R7]` なので、依存が壊れるリスクが高い。
**kill criterion**: 橋渡しに必要な補題が外部ライブラリに無く、E4M3 を汎用 format から再導出する必要が生じた
（= 実質 Flocq の再実装）なら中止し、surrogate の限界を Limitations に書く現状維持に戻す。

### C03 フル AXI4
**新規性**: 低〜中。AXI4 の性質自体は SVA VIP `[ITP:P14][ITP:R20]` と商用 VIP で既知。Lean 4 の
定理ライブラリとしての空白が価値。`Axi4Lite.lean` は単一 outstanding・`strb` を per-bit mask に一般化した模型。
**証明する内容**: ID ごとの read/write ordering、burst の `AxLEN/AxSIZE` と 4KB 境界、outstanding 数の保存、
W チャネルの interleaving 禁止（または許可時の整合）。
**主な障害**: 仕様が重く、状態空間が ID 数 × outstanding 数 × burst 位置で爆発する。`∀ IDW` の一般化と
「単一 slave」の単純化をどう両立させるかが設計問題。証明より**モデル設計**に時間がかかる。
**kill criterion**: 4KB 境界の算術を一般幅で扱うために `AxSIZE` を定数に固定せざるを得ず、
「任意 burst 長」の主張が消えるなら、AXI4-Lite の composition（C04 の一部）に限定して C03 を落とす。

### C04 マルチマスタ fabric 合成
**新規性**: 未確認（§5）。deadlock freedom は NoC 検証の古典だが、SilicaMine の `∀ N M t` 形式の
定理ライブラリは無い。`Axi4Lite`/`TileLinkUL` は単一 master/slave 前提。
**証明する内容**: crossbar の routing が total/functional であること、round-robin + FIFO の下で
wait-for graph が acyclic になる十分条件、response が (master, ID) ごとに FIFO 順であること。
**主な障害**: deadlock freedom を「仮定の言い換え」にしないこと。公平性仮定（下流が無限に
backpressure しない）を明示しないと定理が空虚になる。`AGENTS.md` G4 の vacuity 監査が必須。
**kill criterion**: 定理が「全 master が同時に要求しない」等の強い仮定を置かないと通らず、
その仮定が実装で成立しないなら、deadlock freedom の主張を撤回し ordering のみに縮退させる。

### C05 CDC / 非同期 FIFO（Gray code）
（2026-11-29 G0–G5 完了: `SilicaMine/Protocol/CdcFifo.lean`（39 定理、`cdc-fifo`）、
G4 は vacuity 6.22s・mutant 3/3。kill criterion は未発動＝任意 interleaving を模型化。
レポート: `research/tasks/cdc-fifo/G0_novelty.md`。）
**新規性**: 低（工学）。CDC FIFO は教科書的。価値は「Lean 4 で 2 クロックモデルを提供する」点のみ。
**証明する内容**: `gray : Nat → Nat` の単射性と 1 bit 変化、ポインタ比較の wrap-around 安全性、
任意の相対クロック速度（stutter 列）での occupancy 不変条件、data integrity、同期段数 ≤ 2 の遅延界。
**主な障害**: 現行 `SeqCircuit` は単一の `Nat` 時間。2 ドメインの**半順序**を導入すると
`invariant_holds` 系の帰納がそのままでは使えない。metastability を確率でなく「1 サイクル以内の任意遅延」
として決定的に模型化する設計判断が要る。
**kill criterion**: 扱える模型が「両クロック同期」または「固定有理比」に限られ、
任意相対速度の主張が消えるなら CDC の意味が無いので中止（`SyncFifo` のまま）。

### C06 近似除算器 / 平方根
**新規性**: 低（再形式化）。近似除算器は FARAD `[LLM:P44]`、平方根の形式検証も既存（§5）。
**証明する内容**: `k` 段の restoring/truncated divider で `|q_k - a/b| ≤ 2^(-k) * |a/b|`、
平方根で `|s_k - sqrt a| ≤ ...`、および `UniformQuant` との合成。
**主な障害**: 「アルゴリズムの不変条件（remainder < divisor）」を再証明するだけになりやすい。
**kill criterion**: 得られる界が restoring division の正しさの言い換え（質的な `remainder < divisor`）に留まり、
**定量的な**近似誤差（`k` の関数）が出ないなら、新規性ゼロとして中止。

### C07 ブロックスケール付きフォーマット変換
**新規性**: 低リスクの中では最も新しい。要素丸め単体は `[LLM:P39]` 等の近接があるが、
**ブロック共有指数の再選択を含む変換誤差**は確認範囲で形式化が無い（§5）。
**証明する内容**: `bf16Round`/`fp16Round` の相対誤差、変換後の max 要素が binade を跨ぐ場合の
スケール再選択（指数 +1）とその誤差寄与、変換後も `mx_block_dot_error_bound` の形が保たれること。
**主な障害**: 二重丸めの case split。max 要素の丸めが上方向に binade を跨ぐと共有指数が変わり、
全要素の実効スケールが変わる。この分岐を「跨がない」と仮定すると定理の意味が消える。
**kill criterion**: binade 跨ぎの case を仮定で排除しないと通らないなら、要素単位変換のみに縮退し、
「ブロック変換」の主張を撤回する（その場合は C07 を C10 と同じ小粒扱いにする）。

**G0 結果（2026-11-28）**: `research/tasks/mx-format-convert/G0_novelty.md`。
二重丸めの一般定理は arXiv 2610.09005 が **Lean 4 で形式化済み**、BF16 の要素変換は
P39（ARCH HDL）が Lean 4 モデル付きで検証済み。したがって「二重丸めが新しい」という
framing は撤回し、**max-abs 共有指数選択を含む変換パイプラインの誤差**と
**block-dot 誤差との合成**に再スコープする。wide 方向（MXFP8→BF16/FP16）は
有意桁が増えるため丸めではなく **範囲依存の exactness/overflow** として扱う。
Web 検索の追補で `mx-conformance` が **OCP MX の block scale selection は未規定**と文書化し、
16要素 E2M1 ブロックで `MAX_ALIGNED` 0.0000 対 `MAX_POW2` 0.1892 の経験差を報告していることを確認。
形式化の的は「ポリシーごとの誤差界 + 2ポリシーの分離定理 + block-dot 合成」に絞る。
**G3 完了（2026-11-28）**: `SilicaMine/Approx/MXScale.lean`（6 定理, G4 3/3）。G1 の当初案 `MXConvert` は、正規 binade の丸めが scale 非依存であることを踏まえ、E8M0 制約の安全性・コスト・分離・合成に絞った。

### C08 確率的丸めの集中不等式
**新規性**: 中。解析側の近接は存在（`stochastic rounding` の誤差解析、§5）。Lean 4 で
**非有界サイクルのハードウェア状態**に対し裾確率を与えた例は確認できない。
**証明する内容**: 有限 `T` で、丸め方向を独立 Bernoulli としたときの
`Pr[|Σ_{i<T} err_i| ≥ τ] ≤ 2 exp(-2τ² / (T c²))`。まず Hoeffding を `IndepFun` で。
**主な障害**: Mathlib の確率 API（条件付き期待値・独立性・Hoeffding/Azuma）の成熟度が未知。
`SaturatingAccum.lean` に `piExpect_*` があるのは大きな足場だが、測度空間と可測性のコストは高い。
**kill criterion**: 最初の確率論的補題に到達する前に 500 行超の確率基盤が必要と判明したら、
分散ベースの Chebyshev 界（既存 `stochastic_round_variance_bound` の系）に落とす。
それが「既存定理の言い換え」にしかならないなら C08 は exploratory 止まりで中止。

### C09 attention/softmax の近似誤差
**新規性**: 未確認。`[LLM:P37]` TorchLean は NN の形式化、`[LLM:P42]` は量子化誤差の抽象解釈だが、
softmax の Lipschitz 定数と MXFP8 内積誤差の合成は確認できない。arXiv では
"Efficiently Approximating Attention Is Hard" が見つかり、理論側の近接は存在する（§5）。
**証明する内容**: 有界域 `|z_i| ≤ B` で `‖softmax z - softmax z'‖_1 ≤ 2 ‖z - z'‖_∞`、
および logit 誤差 = MXFP8 内積誤差 → 出力誤差の合成。
**主な障害**: `Real.exp` の大域 Lipschitz は偽なので、有界域仮定が必須。その `B` が実用値で
bound を空虚にする（例: `B ≤ 1` を要求）と定理の価値が消える。
**kill criterion**: 実用的な `B`（例: `B = 32`）で数値が既存の経験則より緩く、しかも緩和の原因が
`exp` の粗い評価なら、DAC の主張には使えない → 事例研究に格下げ。

### C10 structured pruning / 2:4 sparsity
**新規性**: 未確認。量子化誤差の形式化 `[LLM:P42][LLM:P49][LLM:P50]` はあるが、
mask 選択規則の最適性を定理化した例は確認できない。
**証明する内容**: 群 `g` について上位 2 個を残す mask `m*` が、全 2:4 mask の中で
`|Σ (m*_i - 1) x_i w_i|` を最小化すること（`mask_optimal`）、およびその値の上界。
**主な障害**: 最適性の証明は有限の場合分け（`C(4,2)=6`）で済むが、`|x_i|` 依存の重み付けがあると
「大きさ上位 2 個」が最適でなくなる。どの規則を固定するかで定理の形が変わる。
**kill criterion**: 証明が「落とした項の絶対値和以下」という定義の言い換えに留まり、
mask 選択規則の内容（最適性・タイト性）を含まないなら、定理ではなく定義なので中止。

### C11 Verilog subset の機械検証意味論
**新規性**: 低（工学）。Rtl2lean `[LLM:P2][ITP:P4]`、CircuitProver `[LLM:P1][ITP:P3]`、
proglib `[ITP:R12]` が同じ層を狙う。SilicaMine の差分は「RTL を Lean の証明資産に接続する」ことだが、
自動化では既に先行。
**証明する内容**: 合成可能 subset（`always_ff`, `always_comb`, 限定的な `generate`）の deep embedding、
`rtlStep` と Lean モデルの one-step co-simulation、初期状態対応。
**主な障害**: SilicaMine 自身の RTL は parameterized `generate` を使っており、
subset から `generate` を外すと自前の RTL が対象外になる。パーサ保守も継続コスト。
**kill criterion**: subset が自前の `rtl/prefix_adder.sv` や `rtl/mxfp8_dot.sv` を表現できないなら、
「RTL 対応」の主張に使えないので中止（手動対応表 `docs/rtl_correspondence.md` のまま）。

### C12 レイテンシ／スループット付き refinement
**新規性**: 中（未確認）。`ApproxRefines` は誤差のみ。時間コストを添字に持つ refinement の
合成則を Lean 4 で機械検証した例は確認できない（§5）。latency-insensitive design の古典は
サーベイ文献に無いため引用しない。
**証明する内容**: `LatencyRefines ε L P impl spec`（誤差 `ε`、レイテンシ `L`、period `P`）を定義し、
(1) 反射・推移、(2) 直列合成 `ε₁+ε₂`, `L₁+L₂`, `max P₁ P₂`、(3) 並列合成 `max ε`,
(4) k 段パイプラインの instance。
**主な障害**: `SeqCircuit.run` には「入力を 1 beat 消費した時刻」の概念が無い。schedule を足すと
既存 23 モジュールの `run` と二重定義になる危険がある。`TimedCircuit` を別型として足し、
`SeqCircuit` への埋め込み補題で橋渡しする設計が安全。
**kill criterion**: schedule の追加が `SeqCircuit.run` のシグネチャ変更を強制し、
既存定理の半分超を再証明する必要が出たら、コストが価値を上回るので中止（または `docs/` の設計メモに留める）。

**G0 結果（2026-11-28）**: `research/tasks/latency-refinement/G0_novelty.md`。
LID（Carloni et al.）は機能的等価のまま遅延を吸収するが ε を持たず、retiming も関数保存のみ。
一方 `SeqCircuit` は Moore 型なので latency 0 の組み合わせ仕様を持てず、`F` をストリーム仕様とする
`LatencyRefines ε l C F` に再スコープする。throughput は `SeqCircuit` が毎サイクル入力を受ける
モデルでは独立添字にできず、stall/backpressure は protocol library の担当とする。
内容は standalone 短編ではなく **`papers/approx-refinement/` の1節**として統合する。
G3/G4 完了: `SilicaMine/Core/LatencyRefinement.lean`（8 定理、vacuity 4.04s、mutant 3/3）を追加し、
paper 2 の Section VI と G4 表に反映した（2026-11-28）。

### C13 proof-carrying benchmark harness
**新規性**: 低（工学）。`[AGT:G6]` PaperBench の rubric、`[AGT:F7]` CircuitProver の 63 タスク、
`[LLM:P12]` FVEval が近接。SilicaMine の差分は「contract + vacuity + mutant を同梱した
proof-carrying 形式」と、`research/tasks/*/audit/` の実ファイル。
**証明する内容**: Lean の定理ではなく、harness の不変条件（全タスクが vacuity witness と
≥3 killed mutants を持ち、`verify.sh` が green）を CI で強制する。
**主な障害**: タスク作成コスト。現状 vacuity と mutant を持つのは 6 タスクのみ（15 mutants）。
**kill criterion**: vacuity と ≥3 killed mutants を備えたタスクが 15 件に満たないなら、
「proof-carrying benchmark」を名乗れないので、内部 CI のままにして論文にはしない。

### C14 LLM-agent ablation（lemma-memory vs no-memory）
**新規性**: 低（工学）。`[AGT:F7]` は proof-accumulation で証明長 -16.3%、検証時間 -23.2% を報告済み。
`[LLM:P26]` claimcheck は仕様忠実性の測定法を提供済み。SilicaMine の差分は
**mutant 著者を証明者から独立させる** 2×2 設計。
**証明する内容**: 20 タスク × 4 条件で、proof round 数、補題再利用率、mutant survival rate、
faithfulness score を比較する（Lean 定理ではなく統計）。
**主な障害**: 効果量が小さく、モデル更新で結果が陳腐化する。コストは従量。
**kill criterion**: n=20 で信頼区間が重なり、「記憶ありが少ない round で解く」という主効果が
検出できないなら、機構の主張をせず負の結果として報告する（または C13 の付録に格下げ）。

---

## 4. 推奨シーケンス（3 waves）

| wave | 候補 | ねらい | 概算工数 | 到達目標ゲート | 撤退ライン |
|---|---|---|---|---|---|
| **Wave 1（next）** | C01, C07（+ C13 を sidecar） | `mxfp8-accelerator` の誤差理論を「木」と「変換」で閉じる。DAC/ICCAD の 1 節追加 | C01 15 人日、C07 10 人日、C13 8 人日 | **G5**（contract → skeleton → build → vacuity/mutant → 統合） | C01 の kill criterion に 5 日で接触したら C01' に縮退 |
| **Wave 2（next+1）** | C12, C05 | コア抽象（時間・クロック）を増やす。`approx-refinement` と `protocol-library` を各 1 本伸ばす | C12 25 人日、C05 30 人日 | **G2**（Skeleton の型検査）を go/no-go とし、通れば G4 まで | G2 で `SeqCircuit` 改変が必要と判明したら設計メモ止まり |
| **Wave 3（exploratory）** | C08, C09, C02, C04、小粒 C06/C10 | 裾確率・NN 誤差・IEEE 橋渡し・fabric へ横拡張 | C08 40 人日、C09 20、C02 15、C04 35、C06 12、C10 8 | **G0/G1 のみ**（novelty report + contract） | G0 で `DUPLICATE` なら即中止。G1 で `nl_spec` が 1 段落未満なら中止 |
| **保留（今回やらない）** | C03, C11, C14 | 仕様が重い／自動化の先行が強い／効果量が読みにくい | C03 50、C11 60、C14 15 | — | 外部 RTL 検証環境（Verilator 等）が入るまで着手しない |

**運用上の注意**
1. Wave 1 は既存 6 タスクの監査資産（`audit/vacuity.lean`, 15/15 mutants）を雛形にできるため、
   G4 の立ち上がりが速い。C07 は C01 の補題（`satPenalty` の評価）を共有するので**同時に走らせない**
   （同一ファイルを触る衝突を避ける。`AGENTS.md` の worktree 分離に従う）。
2. Wave 2 の 2 本はコア型（`TimedCircuit`, `TwoClock`）を共有する。先に C12 の型設計を確定し、
   C05 はその上に載せる。順序を逆にすると C05 の stutter 意味論が C12 の schedule と二重定義になる。
3. Wave 3 は G0 の novelty report を先に書き、`verified-novel-candidate` 以外は
   主張を「library/benchmark/engineering」に切り替える（`AGENTS.md` G0 の規則）。
4. どの wave でも、`SilicaMine/` へ入れる前に `research/tasks/<id>/sketches/Skeleton.lean` で
   `set_option autoImplicit false` の型検査を通す（G2）。`sorry` は `SilicaMine/` の外に隔離する。

---

## 5. Prior-art honesty

### 5.1 ラベルの定義

- `verified-novel-candidate`: 2026-11-28 に実行したライブ検索で、**直接一致する先行研究が見つからなかった**候補。
  「新規である証明」ではなく「新規であり得る候補」の意味。G0 で再確認する。
- `reformalization`: 既知の定理・解析の Lean 4 再形式化。主張は定理の新規性ではなく実装・ライブラリ価値に置く。
- `engineering`: 数学的新規性を主張せず、モデル・API・ベンチマーク・監査機構の価値で勝負する。
- `prior-art-unchecked`: ライブ確認ができなかった、または分野的に先行が濃厚で未確認の候補。**新規性を主張しない**。

### 5.2 候補ごとの判定

| id | label | 根拠（確認できた範囲） |
|---|---|---|
| C01 | `reformalization`（全体）/ `verified-novel-candidate`（final-clamp 最適性と strict separation） | G0 で FPT 2005（非結合性・prefix tree）、CAV 2025（FP accumulation networks）、arXiv 2607.18758（reduction tree MSE）を確認。飽和木の形式的な最適性・分離定理は見つからない。加法的 penalty 界は三角不等式なので主張しない。 |
| C02 | `reformalization` | `[ITP:R6]` FloatLib、`[LLM:P35]`、`[LLM:P36]` FLoPS が意味論を保有。SilicaMine 側の差分は橋渡し定理のみ。 |
| C03 | `engineering` | AXI4 の性質は SVA VIP `[ITP:P14][ITP:R20]` で既知。Lean 4 定理ライブラリとしての空白が価値。 |
| C04 | `prior-art-unchecked` | NoC/fabric の deadlock freedom は古典的に研究が厚いが、今回のクエリは 429 で確認できず。**新規性を主張しない**。 |
| C05 | `engineering` | CDC FIFO・Gray code は教科書的。数学的新規性なし。モデル（2 クロック半順序）の提供が貢献。 |
| C06 | `reformalization` | 近似除算器は `[LLM:P44]` FARAD。Crossref に整数平方根の形式検証（2019）等。 |
| C07 | `reformalization`（全体）/ `verified-novel-candidate`（MX scale-selection 部分） | G0 で arXiv 2610.09005（double rounding を Lean 4 で形式化）と P39 を確認。二重丸め自体は既存。MX の max-abs 共有指数選択を含む変換誤差と block-dot 合成は形式化が見つからない。 |
| C08 | `verified-novel-candidate` | OpenAlex で stochastic rounding の誤差解析（2022–2026）を確認。解析は存在するが、**Lean 4 で非有界サイクルの裾確率**を与えた例は確認できず。主張は artifact に限定。 |
| C09 | `prior-art-unchecked` | arXiv に "Efficiently Approximating Attention Is Hard" があり理論側の近接は確認。softmax 誤差の**形式検証**は未確認（429 のため）。 |
| C10 | `prior-art-unchecked` | 量子化 NN の形式検証 `[LLM:P49][LLM:P50]` はあるが、2:4 mask 最適性の定理は未確認。 |
| C11 | `engineering` | `[LLM:P1][LLM:P2][ITP:P3][ITP:P4][ITP:R12]` が同層の先行。自動化では後発。 |
| C12 | `reformalization`（全体）/ `verified-novel-candidate`（ε付き遅延合成） | G0 で LID（機能的等価）・retiming・stall invariant 検証を確認。ε を伴う遅延付き refinement の合成則は形式化が見つからない。throughput の第三者添字化は C12' として切り離す。 |
| C13 | `engineering` | `[AGT:G6]` PaperBench、`[AGT:F7]` CircuitProver、`[LLM:P12]` FVEval が近接。 |
| C14 | `engineering` | `[AGT:F7]` が proof-accumulation の ablation を報告済み。`[LLM:P26]` claimcheck が忠実性測定を提供済み。 |

### 5.3 実行した確認と、その限界（正直な記録）

- **実行**: OpenAlex `/works?search=`（10 クエリ、うち 2 件成功・8 件 HTTP 429）、
  Crossref `/works?query.bibliographic=`（9 クエリ、うち 3 件成功・6 件 429）、
  Semantic Scholar `/graph/v1/paper/search`（8 クエリ、全件 429）、
  arXiv `arxiv.org/search/?searchtype=all`（11 クエリ、全件成功）。
- **限界 1**: 429 が多く、OpenAlex と Crossref は部分的な確認に留まる。arXiv 検索は
  タイトル・アブストラクトの語彙一致であり、"0 件" は「存在しない」ことの証明ではない。
- **限界 2**: `verified-novel-candidate` は「今回のクエリで直接一致が出なかった」以上の意味を持たない。
  G0 では `scripts/mine_map.py check "<topic>" --external` と、より広いクエリ（類義語・
  ベンダー名・`systolic` / `MX` / `block-scaled` 等）で再確認すること。
- **限界 3**: 本メモは 3 つのサーベイに無い文献を引用していない。したがって C04・C09・C10・C12 の
  近接研究は「引用できない」ため、本文では名前を出さずラベルだけで扱う。
- **ローカル確認**: 14 候補の id・module 名は `mine_registry.json`（23 targets）と
  `research/memory/lemma_index.json`（526 declarations / 23 modules）に存在しないことを目視で確認した。
  既存ターゲットとの重複は無い。ただしこれは**名前ベース**の確認であり、意味的重複の検査ではない。

### 5.4 主張しないこと

- 本メモは「C01/C07/C08 が世界で初めて」とは主張しない。主張できるのは
  「2026-11-28 の限られたライブ検索では直接一致が見つからなかった」までである。
- FP8/BF16 の変換定理は **IEEE 754 準拠を主張しない**。`FP8.lean` の NaN surrogate と同様、
  有限 surrogate モデル上の定理として提示する（`docs/survey_itp_hardware.md` §4.3 の注意を継承）。
- 工数見積は Lean の証明難易度の経験値であり、実測ではない。Wave 2 の G2 が最初の実測点になる。
