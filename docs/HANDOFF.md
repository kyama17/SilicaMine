# SilicaMine（真理鉱山）セッション引き継ぎドキュメント

- **作成日**: 2026-11-28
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
| **Auditor**（独立監査） | `scripts/audit_runner.py` | Gate G4（契約 lint・Vacuity witness・Mutation testing 全 kill・公理監査） |
| **Scribe**（記録・可視化） | `scripts/mine_map.py`, `scripts/lemma_index.py` | `mine_registry.json`, `research/memory/lemma_index.json`, `docs/index.html`, `research/logs/proof_log.jsonl` |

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
   - 複数ワーカー並列時は `git worktree add -b feat/<name> /home/yamamoto/SilicaMine-wt-<name> main` で隔離する。
   - Mathlib を使うワーカーは必ず最初に `lake exe cache get` を実行させる（ソースビルド厳禁）。
4. **`scripts/verify.sh` の厳格 grep**:
   - `SilicaMine/` 内の `.lean` ファイルはコメント内であっても `sorry` や `admit` の単語を書くと `[2/4]` で落ちる。コメントにも書かないこと。

---

## 3. 現在の達成状況（2026-11-28 時点）

- **全体進捗**: **22 / 23 ターゲット検証済み（96%）**
- **補題メモリ（`research/memory/lemma_index.json`）**: **509 宣言（285 検証済み定理 / 224 定義）**
- **品質ゲート（`bash scripts/verify.sh`）**: 終了コード `0`、`0 sorry/admit`、`0 custom axioms`
- **Gate G4 敵対的監査（`research/logs/proof_log.jsonl`）**: **5 タスク累計 12/12 mutants killed（100%）**
  - `mxfp8-block-dot` (1/1), `mxfp8-systolic-e2e` (2/2), `bv-decide-bridge` (2/2), `sat-accum-sr` (4/4), `tilelink-ul` (3/3)

### 鉱脈別の検証済みモジュール一覧

| 鉱脈 | 進捗 | モジュール（定理数） / 参照 RTL |
| --- | :---: | --- |
| **Core** | 4/4 (100%) | `Tactics` (3), `BitVecExt` (8), `Circuit` (3), `ApproxRefinement` (26) |
| **Arithmetic** | 3/4 (75%) | `FullAdder` (4), `RippleCarryAdder` (5, `rtl/rca.sv`), `PrefixAdder` (11, `rtl/prefix_adder.sv`) ※未踏: `arith_multiplier` |
| **Protocol** | 6/6 (100%) | `ValidReady` (1), `SkidBuffer` (11, `rtl/skid_buffer.sv`), `SyncFifo` (12, `rtl/sync_fifo.sv`), `RoundRobinArbiter` (21, `rtl/rr_arbiter.sv`), `Axi4Lite` (22, `rtl/axi4_lite_slave.sv`), `TileLinkUL` (21, `rtl/tilelink_ul_slave.sv`) |
| **Approx** | 7/7 (100%) | `UniformQuant` (11), `FP8` (8), `ApproxMul` (5, `rtl/approx_mul.sv`), `MXFP8` (10, `rtl/mxfp8_dot.sv`), `SystolicArray` (25, `rtl/systolic_pe.sv`), `MXFP8Systolic` (19), `SaturatingAccum` (36, `rtl/sat_accum.sv`) |
| **Spec** | 2/2 (100%) | `docs/rtl_correspondence.md`, `BVDecideBridge` (20) + `docs/benchmark_scaling.md` |

### 実API裏取り済みサーベイ（計 140 文献・リポジトリ）
- [`docs/survey_itp_hardware.md`](survey_itp_hardware.md)（39 件: Lean 4 / Coq / Isabelle / ACL2）
- [`docs/survey_llm_fv_and_approx.md`](survey_llm_fv_and_approx.md)（71 件: 2022–2026 LLM×HW FV & 低精度/近似演算）
- [`docs/survey_research_agents.md`](survey_research_agents.md)（30 件: 自律研究エージェント & 形式証明エージェント）

### 実測ベンチマーク（`docs/benchmark_scaling.md`）
- `bv_decide` 固定幅スイート純粋証明時間: `W = 4` (`0.2790s`) → `W = 64` (`2.226s`)（**7.98× 増加**）
- 任意幅 `∀ W` 構造帰納法: `RippleCarryAdder.lean` (`2.511s`) / `PrefixAdder.lean` (`2.559s`) で全ビット幅を一括証明

### 現行の統合版論文ドラフト（`paper/`）
- [`paper/main.tex`](../paper/main.tex)（IEEE 2段組、8 セクション、ディスプレイ数式の 2段組折り返し修正済み）
- [`paper/references.bib`](../paper/references.bib)（裏取り済み 29 文献、未使用 0 件）
- [`.github/workflows/paper.yml`](../.github/workflows/paper.yml)（GitHub Actions で `main.pdf` 自動ビルド＆Artifact 出力）

---

## 4. 次セッションで最初にやること（合意済みタスク）

ユーザーは **論文を 1 本にまとめず、テーマごとに独立した複数論文へ分割作成** することを希望している。

### 論文分割プラン（`papers/` 以下に独立ディレクトリで作成）

| ディレクトリ | 想定投稿先 | 焦点（コア主張） | 主に参照するモジュール |
| --- | --- | --- | --- |
| `papers/mxfp8-accelerator/` | **DAC / ICCAD** | AI アクセラレータ向け低精度・近似演算の定量誤差保証（MXFP8 ブロックスケール結合・外れ値劣化・シストリックアレイ・飽和アキュムレータ＋確率的丸め） | `MXFP8`, `SystolicArray`, `MXFP8Systolic`, `SaturatingAccum`, `FP8`, `UniformQuant`, `ApproxMul` |
| `papers/approx-refinement/` | **CPP / FMCAD / ITP** | 順序回路上の合成可能な誤差付き Refinement (`ApproxRefines`) 理論（直列 Lipschitz・並列 max/add・無界サイクル縮小フィードバック `ε/(1-α)`）＋ `bv_decide` ハイブリッド検証 | `Circuit`, `ApproxRefinement`, `BVDecideBridge`, `RippleCarryAdder`, `PrefixAdder` |
| `papers/protocol-library/` | **FMCAD / CAV (Tool)** | Lean 4 による任意幅・無界サイクルのバス／制御プロトコル検証ライブラリ（`valid/ready`, Skid Buffer, 任意深さ FIFO, Round-Robin Arbiter, AXI4-Lite, TileLink-UL） | `ValidReady`, `SkidBuffer`, `SyncFifo`, `RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL` |
| `papers/agent-audit/` | **CAV / NeurIPS D&B** | SilicaMine v2: 敵対的監査（Vacuity + Mutation Adequacy）と補題メモリを備えた LLM×Lean 4 形式検証エージェント & 定量誤差仕様ベンチマーク | `AGENTS.md`, `audit_runner.py`, `lemma_index.py`, `research/tasks/*`, `research/logs/proof_log.jsonl` |

### 分割時の実装ポイント
1. OpenCode Go (`opencode-go/deepseek-v4.1-flash`) ワーカーを並列起動して各 `papers/<name>/{main.tex, references.bib, Makefile, README.md}` を作成させる（既存の `paper/main.tex` と `paper/references.bib`、および `docs/survey_*.md`・`research/memory/lemma_index.json` を一次ソースとして流用）。
2. **IEEE 2段組の数式折り返し規約**: 単一行の `\[ ... \]` / `equation` に長い数式を入れず、最初から `align*` / `aligned` で 1 行 45〜50 文字以内に折り返すこと（前回右列への飛び出しが発生した教訓）。
3. 各論文で `\cite` / `\ref` / `\begin`–`\end` / Lean 定理名実在の整合チェックを Python で自動実行する。
4. `.github/workflows/paper.yml` を `strategy.matrix` 化し、4 本それぞれの PDF（`paper-mxfp8-accelerator.pdf`, `paper-approx-refinement.pdf`, `paper-protocol-library.pdf`, `paper-agent-audit.pdf`）を独立 Artifact として自動ビルドする。

### その他の残タスク（論文分割後または並行）
- 未踏ターゲット残り 1 件: `arith_multiplier`（任意幅厳密乗算器）を埋めて 23/23 (100%) にする。
- Rank 4 深化: `SilicaMineBench`（定量誤差仕様の自動形式化＋変異体 adequacy 評価ハーネス）を `papers/agent-audit/` の評価実験と合わせて整備する。
- RTL 接地強化: Verilator / Icarus Verilog 導入環境での小幅 co-simulation テスト追加。
