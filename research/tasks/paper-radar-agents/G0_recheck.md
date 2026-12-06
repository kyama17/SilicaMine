# G0 再確認: エージェント手続き／監査論文の新規性境界（issue #61, Miner2）

- 日付: 2026-12-06
- 作業域: `/home/yamamoto/SilicaMine-wt-radar2`（branch `task/paper-radar-agents`）のみ
- 対象: `docs/paper_radar.md` の A6 のうち Miner2 担当 3 件（A classified）＋ B 監視 3 件
- 方針: 証明・定理・Lean カウント・artifact リリースは一切変更しない。参考文献の監視と主張境界の絞り込みのみ。

## 1. API 実照合結果（記憶ベース引用なし）

| ID | 確認済みタイトル | 著者 | 日付 / 版 | URL | 照合元 | 判定 |
| --- | --- | --- | --- | --- | --- | --- |
| 2609.34960 | ProofLoom: Proof-Obligation-Driven Theory Construction for Autoformalizing Research-Level Stochastic Optimization | Feiming Wang, Daibo Li, Kun Yuan (3 名) | v1 2026-09-28 / **v2 2026-11-14**; cs.AI, math.OC | https://arxiv.org/abs/2609.34960 | arXiv abs + OpenAlex `W7214769641` (DOI 10.48550/arXiv.2609.34960) | ** verified** |
| 2611.21299 | Turing Agent: Agentic Formal Verification for Mathematical Research | Yang Chen ほか **計 16 名**（Qianyi Wang … Shuyue Hu） | 2026-11-16; cs.AI | https://arxiv.org/abs/2611.21299 | arXiv abs + OpenAlex `W7235295683` (DOI 10.48550/arXiv.2611.21299) | ** verified** |
| 2611.26272 | Paper2Lean: Agentic Autoformalization of Mathematical Research Papers at Scale | Yifan Bai, Yantao Li, Jian Yu, Jingwei Liang (4 名) | 2026-11-19; math.OC | https://arxiv.org/abs/2611.26272 | arXiv abs + OpenAlex `W7237052166` (DOI 10.48550/arXiv.2611.26272) | ** verified** |

- Crossref は 3 件とも arXiv DOI（DataCite 発行）のため 404 となる。これは引用の未検証を意味しない（abs の `citation_*` と OpenAlex で一致を確認）。Crossref で独自確認できた会場・DOI は存在しないため、**会場は「arXiv 年」とだけ記載**し、会議名を推測していない。
- 照合クエリログは `docs/survey_research_agents.md` §5.6 に記録した。

## 2. 各論文の機構と SilicaMine との重なり（abs の記述のみ）

- **ProofLoom v2**: オープンな proof obligation が定義・インターフェース・補題・証明計画を駆動。signature contract が改訂の証拠と義務を記録し、**独立 Judge が根拠のない仮定と弱められた結論を却下**。Planner が公開証明を中間主張に展開し、Audit が追随を検査。`SOptLib` が再利用可能な検証済み数学・モデル決定・失敗経路を蓄積し、後続タスクが検索・再利用。15 タスクで human rating 6.3/7・6.4/7（最強 baseline 4.9/7・5.0/7）、490,693 行 no sorry、22 developments で 28 件の誤りを検出。→ G1 contract / G4 faithfulness / lemma memory とほぼ同型。
- **Turing Agent**: 定理形式化＋証明形式化の 2 層、構造的証明分解、並列検証、証明経験の蓄積、**selective semantic review**。Formal TCS Bench で 57–62% faithful formalization、RLMEval TCS subset pass@1 83%。GLM-5.3 と **DeepSeek-V4-Pro** を使用。→ 役割分離・独立レビュー・モデル系まで重なる。
- **Paper2Lean**: 論文を依存 DAG に抽出し、statement / semantic checking・repair / proof / integration の専門エージェントを調整。20 論文すべてが placeholder なしでコンパイルしたが、**人手レビューと意味修復後に** audit で未解決差違なし。OptPaper-20: 494 Lean ファイル / 110,910 行。「compile 成功 ≠ semantic fidelity」を明示。→ blueprint DAG / frozen statement 相当 / G4 faithfulness の先行研究。

## 3. 新規性境界の再定義

### 撤回すべき Paper 4 の主張（新規性として使わない）

1. 役割分離（Geologist / Foreman / Miner / Auditor / Scribe）と生成／評価の分離 — ProofLoom, Turing Agent, Paper2Lean。
2. 契約・signature contract による変更証拠の記録／定理文の凍結 — ProofLoom, Paper2Lean。
3. 独立 Judge / 独立レビューによる仮定追加・定理弱化の却下 — ProofLoom, Turing Agent。
4. 検証済み補題の再利用メモリ（lemma index / SOptLib / proof experience） — ProofLoom, Turing Agent。
5. 構造分解（DAG / サブゴール）と並列証明・並列検証 — Turing Agent, Paper2Lean。
6. 「コンパイル成功 ≠ 忠実性」という問題意識自体 — Paper2Lean（および既存の claimcheck）。

→ **Paper 4 は「エージェント構成・契約・監査のアイデアを新規に導入した」とは主張できない。** Paper 4 の Related Work に新段落を追加し、`docs/survey_research_agents.md` §2.4 / §5.6 に先行研究として明記した。

### 残る主張（撤回しないが、位置づけを明確化）

- **設定**: ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`、MXFP8 の共有指数、丸め・飽和、スケール誤差）。上記 3 件は汎用数学／最適化論文の形式化であり、ハードウェア誤差仕様を扱わない。
- **実行可能な G4 敵対監査**: contract lint + コンパイル必須の vacuity witness + 全意味 mutant が失敗しなければならない検査、を毎回実行して JSONL に残す点。
- **実測値**: 39 タスク、163/163 mutant kill（うち **42 件**がレビュー時に contract のみから書いた reviewer-authored mutant）、20 件の独立 exact-arithmetic cross-check（652,082 assertions）。
- **明示的な限界**: kill は「そのバグを仕様が区別した」ことのみを示し、external faithfulness や残存バグ分布を示さない（Paper 4 §Threats に既存）。この限界は維持し、過大評価しない。

**結論: 数値・証明・artifact の撤回は不要。ただし「プロトコル構造の新規性」は撤回し、寄与を設定＋実行可能監査の実測に限定する。** 既存 `G0_recheck` 系の判断と一致し、 Paper 4 の非主張（Non-claims）節とも矛盾しない。

## 4. 正直な補足所見（修正は未実施）

- **Paper 4 内部の古い記述**: §Threats に「Eleven tasks and thirty mutants are a smoke test」、§Results に「thirty mutants carry the `indep_` prefix」とあり、abstract / §Results テーブル / Contribution 3 の 39 tasks・163 mutants・42 reviewer-authored と食い違う。指示で「do not change counts」のため**未修正**。controller が都合のよい時点で統一すべき（私の PR では数値を一切変更していない）。
- **Turing Agent 著者数**: `docs/paper_radar.md` は「Yang Chen 他 16 名」と書くが、arXiv abs / OpenAlex は Yang Chen + 15 = **計 16 名**。サーベイ側は正しい計 16 名で記載。`docs/paper_radar.md` は OFF LIMITS のため未修正。
- **Paper2Lean の "frozen statements"**: radar 要約の語であり、abs に "frozen" という語は明示されていない。確認できるのは「依存 DAG + statement formalization + semantic check/repair ループ」まで。サーベイと Paper 4 では過大に書いていない。
- **Crossref 404**: arXiv DOI は DataCite なので Crossref に載らない。未検証として扱わない（上記）。

## 5. B 監視項目（Related Work 追加なし）

`2612.03410` Gradus（contract-guided waypoints + persistent Kernel Memory）、`2612.01783` Beyond Equivalence（task-level 検証契約による LLM アーキテクチャ最適化）、`2611.08849` Lea（blueprint / LSP / Loogle / SafeVerify の数学者向け配線）は、主張が重ならないため Paper 4 の Related Work に追加せず、`docs/survey_research_agents.md` §5.6 で監視対象として記録したのみ。3 件とも arXiv abs の `citation_title` / `citation_author` / `citation_date` でタイトル・著者・日付を実照合済み（2026-12-02 / 2026-12-01 / 2026-11-06）。

## 6. 変更ファイルとゲート

- 変更: `docs/survey_research_agents.md`（§2.4, §5.6, 比較表 F10–F12, 日付注記）, `papers/agent-audit/main.tex`（Related Work 1 段落）, `papers/agent-audit/references.bib`（3 エントリ）, 本ファイル。
- **AGENTS.md は未変更**: 比較表（Stage / Role 表）にこれら 3 ツールの名前がなく、プロトコル／ゲート変更の必要もないため（条件付き許可にもかかわらず）触っていない。
- OFF LIMITS（`docs/novelty_ledger.md`, `docs/survey_llm_fv_and_approx.md`, `papers/mx-scale-gap/`, `papers/mxfp8-accelerator/`, `papers/approx-refinement/`, `papers/rtl-link/`, `papers/xfree-semantics/`, `research/memory/`, `mine_registry.json`, `docs/paper_radar.md`, Lean モジュール／定理／カウント, artifact リリース）は一切変更せず。
- ゲート: `python3 papers/check_papers.py` → PASS、`python3 scripts/check_counts.py --strict` → PASS（corpus 836/1422/81）。カウント変更なし。
