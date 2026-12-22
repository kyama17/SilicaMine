# SilicaMine（真理鉱山）セッション引き継ぎドキュメント

- **作成日**: 2026-11-28（最終更新: 2026-11-30）
- **ワークスペース**: `/home/yamamoto/SilicaMine`（ブランチ `main`, リモート `git@github.com:kyama17/SilicaMine.git`）
- **GitHub Pages（英語ダッシュボード）**: https://kyama17.github.io/SilicaMine/
- **ツールチェーン**: Lean `v4.36.0` / Lake `5.0.0` / Mathlib `v4.36.0`（`/home/yamamoto/.elan/bin`）

---

## 1. プロジェクト方針と役割分担（v2 プロトコル）

詳細は [`AGENTS.md`](../AGENTS.md) を参照。

| 役割 | 担当 | 責務 |
| --- | --- | --- |
| **Geologist / Foreman**（地質学者・現場監督） | Antigravity | 問題選定、新規性チェック（G0）、契約・補題 DAG 設計（G1/G2）、難所突破、統合・最終レビュー（G5） |
| **Miner**（採掘作業員） | OpenCode Go (`opencode-go/deepseek-v4.1-flash`) | 分割された補題の証明実装、`lake build` リトライループ、タクティク探索、参照 RTL・監査ファイル作成 |
| **Auditor**（独立監査） | `scripts/audit_runner.py` | Gate G4（契約 lint・Vacuity witness・Mutation testing 全 kill・独立 crosscheck・公理監査） |
| **Scribe**（記録・可視化） | `scripts/mine_map.py`, `scripts/lemma_index.py`, `scripts/claims.py` | `mine_registry.json`, `research/memory/lemma_index.json`, `research/memory/claims.jsonl`, `docs/index.html`, `research/logs/proof_log.jsonl` |

---

## 2. 環境・エージェント運用の重要知見（ハマりポイント回避）

1. **Lean / Lake の PATH**:
   - 各シェルセッションで必ず `export PATH="$HOME/.elan/bin:$PATH"` を先頭に付ける。
2. **OpenCode Go ワーカーの正しい起動方法（`hc` 経由）**:
   ```bash
   hc run --bg --name <worker> --label where="SilicaMine / <worker>" --cwd <worktree> -- \
     env OPENCODE_CONFIG_CONTENT='{"model":"opencode-go/deepseek-v4.1-flash"}' \
     /home/yamamoto/.opencode/bin/opencode --standalone --auto
   ```
   - **重要**: `--standalone` を付けないと共有サービス・`model.json` が優先されモデル指定が効かない。
   - **重要**: `opencode` バイナリは `/home/yamamoto/.opencode/bin/opencode` をフルパス指定する（`herdr-core` の PATH に無いため）。
   - **重要**: OpenCode Go のプライバシーリージョンはユーザー側で `Global` に設定済みのため `opencode-go/deepseek-v4.1-flash` がそのまま動く。
   - **重要**: `hc send` 後に画面に `[Pasted ~1 lines]` が残って `idle` のままになることがある。その場合は `hc keys <worker> enter` を送る。
   - **重要**: `herdr-app` CLI はこの Linux サーバーには未導入のため、GUI タブ自動生成は不可。`--label where="SilicaMine / <worker>"` で識別する。
3. **Git Worktree & Mathlib キャッシュ**:
   - 複数ワーカー並列時は `git worktree add -b feat/<name> /home/yamamoto/SilicaMine-feat-<name> main` で隔離する。
   - Mathlib を使うワーカーは必ず最初に `lake exe cache get` を実行させる（ソースビルド厳禁）。
4. **`scripts/verify.sh` の厳格 grep**:
   - `SilicaMine/` 内の `.lean` ファイルはコメント内であっても `sorry` や `admit` の単語を書くと `[2/4]` で落ちる。コメントにも書かないこと。

---

## 3. 現在の達成状況（2026-11-30 時点）

- **全体進捗**: **38 / 38 ターゲット検証済み（100%）**
- **補題メモリ（`research/memory/lemma_index.json`）**: **799 宣言（490 検証済み定理 / 309 定義）**
- **品質ゲート（`bash scripts/verify.sh`）**: 終了コード `0`、`0 sorry/admit`、`0 custom axioms`
- **Gate G4 敵対的監査（`research/logs/proof_log.jsonl`）**: **20 タスク累計 67/67 mutants killed（100%）**
  - `mxfp8-block-dot` (1/1), `mxfp8-systolic-e2e` (2/2), `bv-decide-bridge` (2/2), `sat-accum-sr` (4/4), `tilelink-ul` (3/3), `arith-multiplier` (3/3), `arith-mul-refinement` (3/3), `mx-scale-policy` (3/3), `mx-scale-gap` (3/3), `sat-tree` (3/3), `latency-refinement` (3/3), `cdc-fifo` (3/3), `nand-onfi` (3/3), `anytime-refinement` (3/3), `rtl-skid-link` (3/3), `softmax-l1` (5/5), `stochastic-deadline` (5/5), `width-div` (5/5), `rtl-cost` (5/5), `top2-mask` (5/5, うちレビュア作 `indep_*` 2 件)
- **Independent Verifier（G4 追加監査）**: `scripts/crosscheck/` の契約由来・厳密算術の再実装で `softmax-l1` 52 / `width-div` 10,433 / `top2-mask` 199 / `rtl-cost` 733 チェック。`indep_*` mutant はレビュアが契約だけを見て書き、`audit_runner.py --require-independent-mutants` で別集計する。`top2-mask` は `indep_separator_no_notmem` / `indep_round_ties_away` の 2/2 を kill 済み（2026-11-30, Stage 4）。
- **SilicaMineBench (`bench/`)**: 3 spec（`arith-multiplier`, `bv-decide-bridge`, `mxfp8-block-dot`）で vacuity 3/3、mutant 6/6 kill。`python3 bench/run_bench.py`。
- **RTL co-simulation (`scripts/rtl_cosim.py`)**: Icarus Verilog 12.0 で 7/7 cases PASS（rca, prefix_adder, multiplier, skid_buffer, sync_fifo, rr_arbiter, axi4_lite）。シミュレーション証拠であり refinement proof ではない。
- **次期テーマ調査 (`docs/survey_next_themes.md`)**: 14 候補。上位 C01 / C07 / C12 と Wave 2 の C05 はすべて G0–G5 完了。次候補は C08（確率的丸めの集中不等式）、C09（softmax 誤差）、C06/C10（小粒）。
- **C12 G0–G4（2026-11-28）**: LID は機能的等価で ε を持たず、retiming も関数保存のみ。`SeqCircuit` は Moore 型なので `LatencyRefines ε l C F`（F はストリーム仕様）に再スコープ。throughput は protocol library に委譲し、standalone ではなく paper 2 の1節にする。実装は `SilicaMine/Core/LatencyRefinement.lean`（8 定理。register 挿入、直列合成 `L·ε₁+ε₂`、k+1 段パイプライン `Σ eᵢ`）。G4 は vacuity 3.81s、mutant 3/3。レポート: `research/tasks/latency-refinement/G0_novelty.md`。
- **C01 G0（2026-11-28）**: 飽和加算の非結合性は FPT 2005 が既存。加法的 penalty 界は三角不等式なので主結果にせず、「最終 clamp が全木の中で最適」「exact sum が範囲内でも分散飽和が strict に悪化」に再スコープし、G3 まで完了（`SilicaMine/Approx/SatTree.lean`, 9 定理、G4 3/3）。レポート: `research/tasks/sat-tree/G0_novelty.md`。
- **rtl-skid-link G0–G4（2026-11-29）**: `rtl/skid_buffer.sv` の浅い 1 クロック意味論と、凍結抽象モデル `Protocol.SkidBuffer` への refinement link。`rtlSkid_one_step`（到達不能な `2'b01` を含む全状態）→ `rtlSkid_trace` → 不変条件・出力・安定性・データ完全性・占有量・1 サイクル潜時の移送。Icarus co-sim 6/6、G4 は vacuity 1.92s・mutant 3/3。SV→model は trusted として Limitations に明記。実装 `SilicaMine/Spec/RtlSkid.lean`（15 定理）。レポート: `research/tasks/rtl-skid-link/`。
- **C08 / stochastic-deadline G0–G5（2026-11-29）**: 期限 `D` が `T(D)=⌊(D−k)/c⌋` を通じて和の個数と指数に入る、正規化平均 `X_T/T` の SR 期限契約。`sr_deadline_mean_tail`（`Pr[|X_T/T| ≥ √(2v log(2/η)/T)] ≤ η`）、`sr_deadline_latency`（`k+cT ≤ D`）、`srRadius_antitone`（期限に対して半径が反単調）、`sr_deadline_epsilon`（`2v log(2/η) ≤ ε²T` の逆算）、FloatLib 互換の `sr_deadline_of_tail`。非正規化の和は半径が `√T` で増える負の結果を明記。実装 `SilicaMine/Approx/StochasticDeadline.lean`（10 定理）。G4 は CI ランナー上で `audit_runner.py` を実行し、vacuity（T=100, k=3, c=2, D=203, v=1/4, η=1/10、tail event と補集合の両方が非空）と mutant 3/3 kill を確認（`research/logs/proof_log.jsonl` に記録）。G3 は PR #16 の `SilicaMine Verify` が成功、G5 は `papers/check_papers.py` が PASS。
- **C16 / anytime-refinement G0–G4（2026-11-29）**: 期限付き anytime 近似。`DeadlineRefines obs F C ε` に加え、収縮写像 `f`（modulus α）の残差停止則 `|f x − x| ≤ (1−α)δ → |f x − x*| ≤ δ` を証明。early-exit ループは燃料 k+1 とデータ依存の停止回数を持ち、`c(k+1) ≤ D` かつ `max(α^{k+1}|x−x*|, δ) ≤ ε D` なら期限と誤差予算の両方を満たす（`earlyExit_deadline`）。実装 `SilicaMine/Approx/AnytimeRefinement.lean`（10 定理）。G4 は vacuity 6.15s、mutant 3/3。レポート: `research/tasks/anytime-refinement/G0_novelty.md`。
- **C15 / nand-onfi G0–G4（2026-11-29）**: ONFI 6.0（2025-12-18, 309 頁）の conventional protocol を基点に、NAND コントローラのタイミング契約を形式化。アナログ時間 `tR/tPROG/tERS` はデータシート上界として仮定し、デジタル側の待ち方（ポーリング量子化・固定タイマ・タイムアウト・リトライ）が観測レイテンシを決める、という分担を定理化。`pollWait` の上界・最小性、`read_poll_wcet`（`issue + tR + (poll-1) + data`）、`program_retry_wcet`、データシート改訂に対する単調性。実装 `SilicaMine/Spec/OnfiTiming.lean`（22 定理）。G4 は vacuity 3.99s、mutant 3/3。レポート: `research/tasks/nand-onfi/G0_novelty.md`、調査: `docs/survey_timing_verification.md`。
- **C05 G0–G4（2026-11-29）**: CDC / 非同期 FIFO。2 クロックドメインを `Nat → Clock` の任意スケジュールで模型化（同期比・固定有理比を仮定しないので survey の kill criterion を満たす）。Gray code の単射性（`[0,2^W)`）、連続コードの 1 bit 変化、メタステーブル標本が旧/新ポインタのいずれかに復号されること、標本が真のポインタを追い越さないことを証明。FIFO は任意スケジュールで occupancy ≤ depth、空 pop なし、出力が受理列の prefix、k 番目の出力 = `inp k`。実装 `SilicaMine/Protocol/CdcFifo.lean`（39 定理）、参照 RTL `rtl/cdc_fifo.sv`（co-sim 未実施）。G4 は vacuity 6.22s、mutant 3/3。レポート: `research/tasks/cdc-fifo/G0_novelty.md`。
- **C07 G0（2026-11-28）**: 二重丸めの一般定理は Lean 4 で形式化済み（arXiv 2610.09005）と判明。C07 は「スケール選択ポリシーごとの誤差界＋ポリシー分離定理＋block-dot 合成」に再スコープし、G3 まで完了。実装は `SilicaMine/Approx/MXScale.lean`（6 定理）と `MXScaleGap.lean`（4 定理、step bound ≠ error bound の非有界族）。Web 追補で `mx-conformance` の Gap C（scale selection 未規定、0.0000 vs 0.1892）を確認。G0 レポート: `research/tasks/mx-format-convert/G0_novelty.md`、契約: `research/tasks/mx-scale-policy/`。
- **rtl-cost G0–G5（2026-11-30）**: AXI4-Lite 書き込みの厳密コスト。RTL 対応済み `axi4LiteSlaveCircuit` 上で、AW@`u` / W@`u+c` の応答がちょうど 1 サイクル `u+c+1` に現れる（`axi_write_cost_eq`、コスト `1+c`）。skew `≤ S` で WCET `S+1`、`c=1` で `D=1` が反例・`D=2` が exact（`axi_write_wcet`, `axi_write_cost_two_attained`）。期限添字 `CostRefines`（`Core/CostRefinement.lean`）は単調・shift 形式の埋め込みを持ち `D=S+1` で成立（`axi_write_costRefines`）。一方、任意の `l` と `ε<1` で `LatencyRefines` は偽（`axi_write_no_const_latency`: AW@3 / W@3+`l` / `t=4` が witness）＝**負の結果**。実装 27 定理（`Core/CostRefinement.lean` 2 + `Spec/RtlCost.lean` 25）、G4 は vacuity 5 義務・mutant 5/5（実装者 3 + レビュア 2）・crosscheck 733 checks。RTL→Lean 転記は trusted、Icarus co-sim は証拠であって証明ではない。レポート: `research/tasks/rtl-cost/`。

### 鉱脈別の検証済みモジュール一覧

| 鉱脈 | 進捗 | モジュール（定理数） / 参照 RTL |
| --- | :---: | --- |
| **Core** | 5/5 (100%) | `Tactics` (3), `BitVecExt` (8), `Circuit` (3), `ApproxRefinement` (26), `LatencyRefinement` (8) |
| **Arithmetic** | 5/5 (100%) | `FullAdder` (4), `RippleCarryAdder` (5, `rtl/rca.sv`), `PrefixAdder` (11, `rtl/prefix_adder.sv`), `Multiplier` (8, `rtl/multiplier.sv`), `MulRefinement` (5) |
| **Protocol** | 7/7 (100%) | `ValidReady` (1), `SkidBuffer` (11, `rtl/skid_buffer.sv`), `SyncFifo` (12, `rtl/sync_fifo.sv`), `RoundRobinArbiter` (21, `rtl/rr_arbiter.sv`), `Axi4Lite` (22, `rtl/axi4_lite_slave.sv`), `TileLinkUL` (24, `rtl/tilelink_ul_slave.sv`), `CdcFifo` (39, `rtl/cdc_fifo.sv`) |
| **Approx** | 13/13 (100%) | `UniformQuant` (10), `FP8` (9), `ApproxMul` (5, `rtl/approx_mul.sv`), `MXFP8` (10, `rtl/mxfp8_dot.sv`), `SystolicArray` (25, `rtl/systolic_pe.sv`), `MXFP8Systolic` (19), `SaturatingAccum` (36, `rtl/sat_accum.sv`), `MXScale` (6), `MXScaleGap` (4), `SatTree` (9), `AnytimeRefinement` (10), `SoftmaxSensitivity` (25), `StochasticDeadline` (10) |
| **Spec** | 4/4 (100%) | `OnfiTiming` (22), `RtlSkid` (15), `docs/rtl_correspondence.md`, `BVDecideBridge` (20) + `docs/benchmark_scaling.md` |

### 実API裏取り済みサーベイ（計 173 文献・リポジトリ）
- [`docs/survey_itp_hardware.md`](survey_itp_hardware.md)（39 件: Lean 4 / Coq / Isabelle / ACL2）
- [`docs/survey_llm_fv_and_approx.md`](survey_llm_fv_and_approx.md)（71 件: 2022–2026 LLM×HW FV & 低精度/近似演算）
- [`docs/survey_research_agents.md`](survey_research_agents.md)（30 件: 自律研究エージェント & 形式証明エージェント）
- [`docs/survey_timing_verification.md`](survey_timing_verification.md)（33 件: WCET 検証・DRAM/NAND コントローラの形式タイミング・LID/HDL フレームワーク。2026-11-29 追加）

### 実測ベンチマーク（`docs/benchmark_scaling.md`）
- `bv_decide` 固定幅スイート純粋証明時間: `W = 4` (`0.2790s`) → `W = 64` (`2.226s`)（**7.98× 増加**）
- 任意幅 `∀ W` 構造帰納法: `RippleCarryAdder.lean` (`2.511s`) / `PrefixAdder.lean` (`2.559s`) で全ビット幅を一括証明

### 論文（`papers/`、8 本）
- `papers/{mxfp8-accelerator,approx-refinement,protocol-library,agent-audit,mx-scale-gap,sat-tree,rtl-link,xfree-semantics}/`（各 `main.tex` / `references.bib` / `Makefile` / `README.md`）
- 旧統合稿 `paper/` はアーカイブ。CI は `.github/workflows/paper.yml` の matrix で 8 PDF を独立 Artifact 出力。

---

## 4. 論文分割（2026-11-28 完了）

ユーザーの希望どおり、論文を 1 本にまとめず、テーマごとに独立した 4 本へ分割した。
`papers/<name>/` に `main.tex` / `references.bib` / `Makefile` / `README.md` を配置し、
それぞれ IEEEtran 2 段組の独立原稿として完結している。旧統合稿 `paper/` はアーカイブとして残した。

| ディレクトリ | 想定投稿先 | 焦点 | 定理数 |
| --- | --- | --- | :---: |
| `papers/mxfp8-accelerator/` | DAC / ICCAD | 低精度アクセラレータの定量誤差保証（INT4/INT8, FP8 E4M3 と NaN 境界, MXFP8, E8M0 スケール選択コスト, systolic, 飽和アキュムレータ, 飽和リダクションツリー, 確率的丸め, 2:4 スパース mask 最適性） | 174 |
| `papers/approx-refinement/` | CPP / FMCAD / ITP | `ApproxRefines` 合成計算、レイテンシ添字付き refinement、期限付き anytime、`bv_decide` ハイブリッド、W ビット切り詰め除算器、softmax の sharp ℓ∞→ℓ1 感度、期限付き SR 契約、期限 policy crossover | 173 |
| `papers/protocol-library/` | FMCAD / CAV (Tool) | 任意幅・無界サイクルの valid/ready, Skid Buffer, FIFO, CDC FIFO と latency 層, ONFI 6.0 timing, RR Arbiter, AXI4-Lite, TileLink-UL | 180 |
| `papers/agent-audit/` | CAV / NeurIPS D&B | SilicaMine v2 の役割分離・G0–G5・補題メモリ・敵対的監査（vacuity + mutation） | — |
| `papers/mx-scale-gap/` | DAC / ICCAD (short) | E8M0 ステップ上界は誤差上界ではない（非有界族＋240k評価） | 10（再利用） |
| `papers/sat-tree/` | DAC / ICCAD (short) | 飽和リダクションツリーで最終 clamp が最適（strict witness＋80k評価） | 9（再利用） |
| `papers/rtl-link/` | FMCAD (tool) / DATE | SystemVerilog → Lean の性質移送（手転記 4 ブロック＋Yosys 生成 3 ブロック＋外部 OpenTitan prim_fifo_sync、任意幅）と厳密サイクルコスト | 206 |
| `papers/xfree-semantics/` | CPP / CAV | 4-state → 2-state refinement、X-optimism witness、構文的 X-optimism 判定器 | 32 |

- 定理数は `EXPECTED` の合計 765 本を重複なく分割: `174 + 173 + 180 + 206 + 32 = 765`（メタ論文はモジュールを持たず、short 2 本は paper 1 の再利用）。index は lemma を 1 本含むため 766 と表示する。
- 一貫性チェッカー: `python3 papers/check_papers.py`（`\cite` キー、`\ref`/`\label`、環境均衡、
  `\lean{}` 名の実在、ASCII のみ、定理数・モジュール数、プレースホルダ残存を検査）。
- 一括ビルド: `make -C papers`、一括検査: `make -C papers check`。
- CI: [`.github/workflows/paper.yml`](../.github/workflows/paper.yml) を matrix 化し、
  `paper-mxfp8-accelerator` / `paper-approx-refinement` / `paper-protocol-library` /
  `paper-agent-audit` / `paper-mx-scale-gap` / `paper-sat-tree` の 6 PDF を独立 Artifact としてビルド。旧統合稿は非ブロッキングの別ジョブ。
  `main` への push 時は最後に **rolling GitHub Release** `papers-latest` へ 6 PDF を自動添付する:
  <https://github.com/kyama17/SilicaMine/releases/tag/papers-latest>（tag は固定、asset は毎回更新）。
  PR からの実行は release 作成をスキップし artifact のみ。
- 留意: この環境には TeX Live が無いためローカル PDF ビルドは未実施。原稿はチェッカーと
  目視レビューで検証し、PDF は CI または TeX 環境で生成する。
- **ダッシュボードの論文カバレッジ**: `mine_registry.json` の top-level `papers` と
  各 target の `paper` フィールドから、`scripts/mine_map.py render` が
  「論文ごとの対象・定理数・モジュール数」を自動集計する。`docs/index.html` の
  Paper Coverage 表とターゲット表の `Paper` 列（`papers/<id>/main.tex` へリンク）、
  `docs/mine_map.md` の §2 に反映される。`papers/check_papers.py` も
  registry の割当と論文側の定理数が一致するか検証する。
- 各原稿の README に「節 ↔ モジュール対応表」「検査コマンド」「スコープ・非主張」を記載。
  特に RTL 対応が手動表であること、FP8 が有限 surrogate であること、データパスが
  実数値抽象であることは各論文の Limitations に明記している。

### 論文分割時に修正した既知の不正確さ
- 旧稿の「225 theorems / 22 targets」→ 現行「490 theorems / 38 targets（全 38 に成果物）」。
- `docs/rtl_correspondence.md` が扱うのは adder / skid buffer / AXI4-Lite のみ。
  アクセラレータ RTL はモジュールヘッダのコメントのみで、対応表は無い。
- 監査の mutant 数は contract の最小値ではなく、`audit/mutants/*.lean` の実ファイル数
  （1, 2, 2, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5 = 67）。vacuity は 20/20、mutant は 67/67 kill。

### その他の残タスク（論文分割後または並行）
- 完了: `arith_multiplier`（任意幅厳密乗算器, 8 定理）と `arith_mul_refinement`
  （近似→厳密の `ApproxRefines` 接続, 5 定理）を追加し当時 27/27 (100%)。
- 完了: `SilicaMineBench`（`bench/run_bench.py`, 3 spec / 6 mutants）と
  RTL co-simulation（`scripts/rtl_cosim.py`, Icarus 12.0, 7 cases）。
- 完了: 次期テーマ調査 `docs/survey_next_themes.md`（14 候補、上位 3 件を推奨）。
- 次: `bench/specs/` に `arith-mul-refinement` を追加して 4 spec / 9 mutants に拡張する。
- 次: co-simulation を TileLink-UL / sat_accum へ拡張する（Icarus は
  `~/.local/iverilog/bin` に展開済み。`scripts/rtl_cosim.py` が自動検出）。
- 完了（2026-11-29）: `docs/survey_next_themes.md` の C05（CDC / 非同期 FIFO）を G0–G5 まで実施（`cdc-fifo`、39 定理、mutant 3/3）。
- 次: CDC の `BitVec W` ポインタ版（wrap-around）を `gray_inj_on` の上に載せる。`rtl/cdc_fifo.sv` の 2 クロック co-simulation は Icarus の再導入後。
- 次: `bench/specs/` に `cdc-fifo` を追加（任意スケジュールの data integrity を bench 化）。
- 原稿: 圧縮済み（p1 900 / p2 1038 / p3 1010 / p4 797 行）。投稿先の頁制限に合わせた最終調整は残る。
