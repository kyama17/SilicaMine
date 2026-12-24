# SilicaMine 研究サーベイ
## 自律研究エージェント／形式定理証明・ハードウェア検証エージェント（2024–2026）

- 調査日: **2026-11-28**
- 対象: SilicaMine（Lean 4 による幅非依存 `∀ W`・非有界サイクル `∀ t` の形式ハードウェア検証）
- 目的: 既存の AI Research Agent と Formal Theorem-Proving / Hardware-Verification Agent の**具体的機構**を抽出し、SilicaMine の Geologist / Foreman / Miner ワークフローを v2 に更新する
- 検証済み件数: **30 件（論文 17 件 + GitHub リポジトリ 13 件）**（2026-11-28 時点）
- 表記: `[G#]` は一般自律研究エージェント、`[F#]` は形式定理証明・HW 検証エージェント、`[R#]` はリポジトリ。本文中のリンクはすべて 2026-11-28 にライブ照合済み。
- **更新 2026-12-06**: issue #61 の G0 再確認で `[F10]`–`[F12]` の 3 件を arXiv abs + OpenAlex で個別実照合し、§2.4 / §5.6 に追記した（Cumulative 33 件 = 論文 20 + repo 13）。既存セクションの 2026-11-28 時点の記述は維持する。
- **更新 2026-12-07**: issue #64 の G0 再確認で `[F13]`–`[F14]` の 2 件を arXiv abs + OpenAlex で個別実照合し、§2.1 / §2.5 / §5.7 に追記した（Cumulative 35 件 = 論文 22 + repo 13）。既存セクションの 2026-11-28 / 2026-12-06 時点の記述は維持する。
- **更新 2026-12-11**: issue #72 の G0 再確認で `[F15]` の 1 件を arXiv abs + HTML + OpenAlex で個別実照合し、§2.1 / §2.2 / §2.6 / §5.8 に追記した（Cumulative 36 件 = 論文 23 + repo 13）。**Diffo は先行研究であり、新規性主張は追加しない**。既存セクションの 2026-11-28 / 2026-12-06 / 2026-12-07 時点の記述は維持する。
- **更新 2026-12-17**: issue #108 の G0 再確認で `[F16]` VeriTile / `[F17]` Axilicon の 2 件を arXiv abs + PDF 全文 + OpenAlex で個別実照合し、§2.1 / §2.2 / §5.11 に追記した（Cumulative 49 件 = 論文 33 + repo 16）。**両件とも先行研究であり、新規性主張は追加しない**。既存セクションの時点記述は維持する。
- **更新 2026-12-23**: issue #134 の G0 再確認で `[F18]` Refuto / `[F19]` Adder BDD-Lean の 2 件を arXiv abs + HTML 全文 + PDF + OpenAlex で個別実照合し、§2.1 / §2.2 / §2.7 / §5.12 に追記した（Cumulative 51 件 = 論文 35 + repo 16）。**両件とも先行研究であり、新規性主張は追加しない**。既存セクションの時点記述は維持する。
- **更新 2026-12-24**: issue #141 の G0 再確認で `[F20]` AFTD / `[F21]` AssertALL の 2 件を arXiv abs + HTML/PDF 全文 + OpenAlex + DataCite で個別実照合し、§2.1 / §2.2 / §2.8 / §5.13 に追記した（Cumulative 53 件 = 論文 37 + repo 16）。**両件とも先行研究であり、新規性主張は追加しない**。既存セクションの時点記述は維持する。

> **反ハルシネーション方針.** 本稿の論文タイトル・著者・年・会場・arXiv ID・DOI・GitHub repo は、arXiv abs ページの `citation_title` / `citation_author` / `citation_date` / `citation_comment`、Crossref、OpenAlex、GitHub REST API で個別に照合した。会場が確認できないものは「arXiv 年」とだけ記載し、CAV/DAC/NeurIPS などを推測で補っていない。記憶だけに基づく引用は行っていない。

---

## 0. エグゼクティブサマリ

1. **自律研究エージェントの共通骨格は「生成 → 実験 → 評価 → 反省 → 再生成」である。** 差は「候補をどう探索するか」（逐次 / 木探索 / 進化 / トーナメント）と「誰が批評するか」（自動レビュアー / 複数 ReviewingAgents / Elo ランキング / evaluator）にある。SilicaMine の現行ループはこの骨格のうち「生成」と「証明」だけを持ち、**探索・批評・記憶・計測**が欠けている。
2. **AI Scientist-v2 [G2] の progressive agentic tree search + experiment manager は、そのまま Lean の補題木探索に移植できる。** 「実験マネージャ」は SilicaMine では「Foreman + 予算管理 + 補題 DAG のスケジューラ」に相当する。
3. **Co-Scientist [G3] の generate–debate–evolve と Elo トーナメントは、候補補題・候補定義・候補仕様のランキングに使える。** 特に「自己批判（reflection）→ トーナメント → 進化」の順序は、Miner の単発プロンプトより安定する。
4. **AlphaEvolve [G7] / FunSearch [G8] の「LLM + 自動評価器 + プログラムデータベース」は、証明探索と相性がよい。** 評価器が機械的に強い（Lean が通る/通らない、残ゴール数、axiom purity）ため、進化ループの報酬を捏造しにくい。
5. **形式証明エージェントの現在地は「サブゴール分解 + コンパイラフィードバック + 補題ライブラリ」である。** DeepSeek-Prover-V2 [F2] は再帰的サブゴール分解、Goedel-Prover-V2 [F3] は Lean コンパイラによる自己修正、Kimina-Prover [F4] は formal reasoning pattern、CircuitProver [F7] / Rtl2lean [F8] は証明ライブラリと補題再利用を前面に出す。
6. **SilicaMine に最も近い先行研究は CircuitProver [F7] と Rtl2lean [F8] である。** 両者は「パラメトリック HW → Lean」「Lean フィードバックによる反復証明」「カーネル検証済み補題の再利用」を実装している。SilicaMine が差別化できるのは、`∀ W` / `∀ t` の普遍量化、定量誤差仕様、近似演算、そして**仕様忠実性の監査**である。
7. **claimcheck [F9] は SilicaMine の最大の盲点を突いている。** Lean が通っても「要求より弱い仕様」なら意味がない。現行 `verify.sh` は `sorry` / `admit` / 独自 axiom を見るが、**vacuous（空虚）な定理・仕様の弱化・バグ RTL に対する無反応**は検出できない。Diffo [F15] はこの盲点をさらに外側へ押し出し、「モデルについて証明された定理」が「元のプログラム/RTL について成り立つ」ことを意味しないという **transfer problem** を定式化した（279 リポジトリ中 20 件 = 7.2% しか共通入力で両側を走らせていない）。**「compile ≠ faithful」は既出であり、SilicaMine の新規性ではない。**
8. **現行 SilicaMine ワークフローの弱点は 6 つに整理できる。** (W1) vacuity / faithfulness / mutation の自動監査がない、(W2) blueprint / skeleton-first の契約がない、(W3) 失敗・戦術・補題の永続記憶がない、(W4) 形式的新規性・先行研究ゲートがない、(W5) 証明試行・コスト・補題再利用の定量ログがない、(W6) 独立 critic / ポートフォリオ探索 / 予算付きエスカレーションがない。
9. **v2 プロトコルの最小差分は「契約 → 骨格 → 探索 → 敵対監査 → 統合 → 記憶」の 6 フェーズ + 6 ゲートである。** すぐ導入できる artifact は `contract.yaml`、`blueprint.md`、`sketches/Skeleton.lean`、`logs/proof_log.jsonl`、`audit/vacuity.lean`、`audit/mutants/`、`memory/lemma_index.json`、`novelty_report.json` の 8 つ。
10. **最初の 2 週間でやるべきは、証明を増やすことではなく「証明の主張を監査可能にすること」である。** 既存の `rca_toNat`、`skid_data_integrity`、`approxMul_error_bound`、`fp8_e4m3_round_error_bound`、`mx_block_dot_error_bound` の 5 つに契約と監査を付けるだけで、SilicaMineBench の原型になる。

---

## 1. 一般自律研究エージェント（General Autonomous Research Agents）

### 1.1 機構の比較表

| ID | システム | 会場・年 | 仮説生成 | 探索・ランキング | 批判・レビュー | 記憶・反省 | SilicaMine への借用 |
|---|---|---|---|---|---|---|---|
| G1 | The AI Scientist | arXiv 2024 | 文献と新規性チェックからアイデア生成 | 逐次（v1） | 自動レビュアー（near-human） | 実験→論文→レビューの反復 | 評価器とレビュアーの分離 |
| G2 | The AI Scientist-v2 | arXiv 2025 | 仮説→実験→分析→執筆 | **progressive agentic tree search** + experiment manager | 自動レビュー + **VLM フィードバック** | 実験ツリーと失敗枝 | 補題木探索 + 実験管理 |
| G3 | Co-Scientist | Nature 2026 | Generation agent | **Elo トーナメント** + self-play debate | Reflection / Meta-review agents | Evolution agent、非同期実行 | 候補補題のトーナメント |
| G4 | Agent Laboratory | Findings of EMNLP 2025 | 人間が研究アイデアを提供 | 3 段階パイプライン | 人間フィードバック | 文献レビュー→実験→執筆 | ステージゲートと人間介入 |
| G5 | ResearchAgent | NAACL 2025 | core paper から新規問題を生成 | academic graph + knowledge store | 複数 LLM ReviewingAgents | 反復リビジョン | 検索拡張 + レビューア集合 |
| G6 | PaperBench | arXiv 2025 | （ベンチマーク） | 20 論文の複製タスク | **rubric + LLM judge** | 階層的サブタスク | 受け入れ基準の rubric 化 |
| G7 | AlphaEvolve | arXiv 2025 | プログラム差分の生成 | **進化ループ + program database** | 複数 evaluator | prompt sampler、過去プログラム | 評価器付き進化探索 |
| G8 | FunSearch | Nature 2024 | プログラム生成 | **進化ループ + program database** | systematic evaluator | 過去プログラムの再利用 | 評価器付き進化探索 |

### 1.2 各システムの具体的機構

#### [G1] The AI Scientist（arXiv 2024）

- **機構.** アイデア生成、コード実行、実験、結果の可視化、論文執筆、自動レビューまでを一気通貫で行う。3 つの ML 分野で、1 論文あたり 15 ドル未満で生成したと報告している。自動レビュアーは人間に近い性能で論文スコアを付けると主張する。
- **示唆.** SilicaMine では「Miner が証明を書く」だけでなく、**Geologist が書いた仕様を独立レビュアーが採点する**構造が必要。証明の成否だけでなく「仕様が要求を満たすか」を別モデルに判定させる。

#### [G2] The AI Scientist-v2（arXiv 2025）

- **機構.** v1 の人間製コードテンプレート依存を排除し、**progressive agentic tree search** を導入。専任の **experiment manager agent** が探索を管理する。VLM フィードバックループで図表の内容と見た目を反復改善する。3 本の完全自律原稿を ICLR workshop に投稿し、1 本が平均採択閾値を超えたと報告する。
- **示唆.** Lean の証明探索に置き換えると、(a) 補題をノード、(b) 証明試行を枝、(c) Foreman を experiment manager、(d) Lean のエラーを VLM ではなくテキストフィードバック、として同じ構造が使える。**「どの枝を伸ばすか」を Miner に任せず、Foreman が管理する**のが要点。

#### [G3] Co-Scientist（Nature 2026）

- **機構.** **generate, debate, evolve** を中核に、Generation / Reflection / Ranking / Proximity / Evolution / Meta-review の各エージェントを非同期タスク実行で動かす。仮説は **Elo レーティング付きのトーナメント**で比較・ランキングされ、**self-play の科学討論**で新規仮説を生成する。test-time compute のスケーリングで仮説品質が向上する。生物医学の 3 領域で実験的検証まで行う。
- **示唆.** SilicaMine では「候補補題」「候補定義（例: `mxScale` の floor/round 解釈）」「候補仕様（誤差界の形）」をトーナメントで比較できる。Elo の代わりに「Lean が通る」「残ゴール数」「axiom purity」「証明長」をスコアにすればよい。**自己批判を生成の前段に置く**のが重要。

#### [G4] Agent Laboratory（Findings of EMNLP 2025）

- **機構.** 人間が与えた研究アイデアを入力に、**literature review → experimentation → report writing** の 3 段階を実行し、コードリポジトリと研究レポートを出力する。各段階で人間のフィードバックを受け付ける。o1-preview が最も良い結果を出し、人間の介入が品質を改善し、コストを 84% 削減したと報告する。
- **示唆.** SilicaMine の Phase 0–5 を「文献・新規性」「契約・設計」「実験・証明」「執筆・統合」のステージゲートにし、**各ゲートで人間または Auditor が承認**する運用が有効。

#### [G5] ResearchAgent（NAACL 2025）

- **機構.** 起点論文から、academic graph 上の関連文献と、複数論文から mining した概念の knowledge store を使って、新しい問題・手法・実験を生成する。複数の **LLM ReviewingAgents** がレビューとフィードバックを返し、反復的にリビジョンする。レビュー基準は人間の判断から引き出した選好に合わせる。
- **示唆.** SilicaMine の `mine_map.py check` はローカル registry と `.lake/packages` の**名前**しか見ない。ResearchAgent のように、**外部文献と概念ストアを横断する検索**を novelty gate に組み込む必要がある。

#### [G6] PaperBench（arXiv 2025）

- **機構.** 20 本の ICML 2024 Spotlight / Oral 論文の複製をエージェントに課すベンチマーク。各論文を**階層的に分解した 8,316 個の採点可能タスク**と、著者協力で作った rubric を持つ。LLM judge で自動採点し、judge 自体のベンチマークも作る。最高性能の Claude 3.5 Sonnet + open-source scaffolding でも平均複製スコアは 21.0% で、ML PhD の人間ベースラインを超えない。
- **示唆.** SilicaMineBench も「定理を 1 個通す」ではなく、**仕様読解・定義・補題分割・証明・監査・RTL 対応**の階層 rubric で採点すべき。LLM judge だけに依存せず、Lean の機械的判定と併用する。

#### [G7] AlphaEvolve（arXiv 2025）

- **機構.** LLM 群を編成し、コードを直接変更しながらアルゴリズムを改善する**進化的 coding agent**。Prompt sampler が Program database から過去プログラムを選び、LLM が差分を生成し、Evaluator がスコアを付け、有望なプログラムをデータベースに戻す。4×4 複素行列積を 48 回のスカラー乗算で行う手続きを発見し、データセンターのスケジューリング改善やハードウェア回路の機能的等価簡約にも適用した。
- **示唆.** Lean の証明探索では「プログラム」を「タクティク列・補題候補・定義候補」に置き換えられる。**評価器は Lean カーネル**であり、報酬の捏造が難しい。SilicaMine の Miner を単発生成ではなく、**候補プール付きの進化ループ**にするとよい。

#### [G8] FunSearch（Nature 2024）

- **機構.** 事前学習済み LLM と**系統的 evaluator** を組み合わせた進化的手続き。解そのものではなく「問題を解くプログラム」を探索する。cap set 問題で既知の最良構築を超え、online bin packing で新しいヒューリスティクスを発見した。発見されたプログラムは生の解より解釈しやすい。
- **示唆.** SilicaMine でも「証明そのもの」より「証明を生成するタクティク・補題・補助定義」を探索する方が再利用性が高い。**補題をプログラムとしてデータベースに蓄積**し、次タスクの prompt に挿入する。

### 1.3 横断的な教訓

1. **評価器の分離.** 生成役と評価役を分ける（G1, G3, G6, G7, G8）。SilicaMine では Geologist / Foreman / Miner に対して Auditor を独立させる。
2. **探索の明示.** 逐次生成ではなく、木探索（G2）、トーナメント（G3）、進化（G7, G8）のいずれかを導入する。
3. **記憶の永続化.** 実験ツリー（G2）、program database（G7, G8）、knowledge store（G5）のように、過去の試行を次の試行に使う。
4. ** rubric による受け入れ.** 「通った/落ちた」だけでなく、仕様読解・定義・補題・証明・監査の階層 rubric を持つ（G6）。
5. **人間または独立監査者のゲート.** Agent Laboratory [G4] のステージゲートは、SilicaMine の「Miner が勝手に仕様を変える」事故を防ぐ。

---

## 2. 形式定理証明・ハードウェア検証エージェント

### 2.1 機構の比較表

| ID | システム | 会場・年 | 中核機構 | 報告されている指標 | SilicaMine への借用 |
|---|---|---|---|---|---|
| F1 | DeepSeek-Prover-V1.5 | ICLR 2025 | RLPAF + **RMaxTS**（intrinsic reward MCTS） | miniF2F 63.5%、ProofNet 25.3% | 証明探索の多様性確保 |
| F2 | DeepSeek-Prover-V2 | arXiv 2025 | **再帰的サブゴール分解** + cold start + RL | MiniF2F 88.9%、PutnamBench 49/658 | 補題 DAG の自動生成 |
| F3 | Goedel-Prover-V2 | arXiv 2025 | scaffolded data synthesis + **verifier-guided self-correction** + model averaging | 8B 84.6% pass@32、32B 90.4%（self-correction） | Lean エラーによる自己修正 |
| F4 | Kimina-Prover | arXiv 2025 | **formal reasoning pattern** + RL | miniF2F 80.7% pass@8192 | 推論トレースの形式化 |
| F5 | LeanDojo-v2 | NeurIPS 2026 Math-AI Workshop | データ抽出・fine-tuning・proof search・autocomplete の統合 | Lean4Code IDE | 証明ログと検索の基盤 |
| F6 | mini-Lean-agent | NeurIPS 2026 Workshop | **bash だけ**をツールにする最小エージェント + trusted evaluator | Putnam 2025 で 12/12（Astra、平均 $1.28/問） | 最小ハーネスのベースライン |
| F7 | CircuitProver | arXiv 2026 | パラメトリック HW → Lean + **proof-accumulation** + 再利用ライブラリ | 63 タスク全証明、vanilla 92.1%、証明長 -16.3%、検証時間 -23.2% | 証明ライブラリと反復ループ |
| F8 | Rtl2lean | arXiv 2026 | RTL → Lean + **4 層定理フレームワーク** + kernel 検証済み補題プール | 6 設計、403 定理、補題再利用率 80.2% | 階層定理生成と補題再利用 |
| F9 | claimcheck | arXiv 2026 | **逆翻訳 + judge** による仕様忠実性監査 | 3,234 行、4 言語、macro recall +8.2〜9.8 | 仕様の vacuity / faithfulness 監査 |
| F10 | ProofLoom (v2) | arXiv 2026 (2026-11-14 revised) | **オープンな proof obligation 駆動**の定義・補題・証明計画構築、signature contract、独立 Judge、Planner–Audit、SOptLib 補題メモリ | 15 タスク、human rating 6.3/7・6.4/7（baseline 4.9/7・5.0/7）、490,693 行 no sorry、28 件の誤り検出 | G1 contract / G4 faithfulness / lemma memory の先行研究 |
| F11 | Turing Agent | arXiv 2026 | **2 層エージェント**（statement + proof formalization）、構造分解、並列検証、証明経験の蓄積、selective semantic review | Formal TCS Bench 57–62% faithful、RLMEval TCS subset pass@1 83%、DeepSeek 系（DeepSeek-V4-Pro / GLM-5.3） | 役割分離・独立レビューの先行研究 |
| F12 | Paper2Lean | arXiv 2026 (math.OC) | 論文→**依存 DAG**、専門エージェント（statement / semantic check・repair / proof / integration）、意味修復ループ | OptPaper-20: 20 論文、494 Lean ファイル、110,910 行、audit で未解決差違なし | blueprint DAG / frozen statement / 「compile 成功 ≠ faithful」の先行研究 |
| F13 | LAIF | arXiv 2026 (2026-12-01, cs.AI) | 問題選択・アルゴリズム設計・Lean 4 証明をエージェントが実行。**エージェント制御外**の独立 referee / 「newest theorem を壊す」adversary / 非空虚補題（仮定が成立し結論が失敗しうることを示す）で検証 | 264 results / 44 fields（2026-10・11）、194 pages、2 figures | 独立 AI レビュー・adversary・vacuity 監査の先行例 |
| F14 | SpecBridge | NeurIPS 2026 (arXiv 2026-12-01, cs.SE) | NL 要件＋固定シグネチャ → **NLFP 中間表現** → Lean 仕様。soundness / coverage / multiplicity obligation の明示スロット、検証フィードバックで正しい出力を受け入れ corrupt 出力を拒否 | CLEVER: few-shot+CoT 比 +6.1 / +15.2 / +28.4 pt（LLM-judged alignment / validation / verification） | G1 `nl_spec` / G4 mutant adequacy の先行例 |
| F15 | Diffo | arXiv 2026 (2026-12-09, cs.SE; cs.AI; cs.LO; cs.PL) | **transfer problem** を定式化。3 条件で不一致を排除し、証明と不一致が共存する **5 つの網羅的・最小理由**を Lean 机械化。copy-aware pairing、harness の silent agreement に対する **7 checks**、property-based differential testing、定理への不一致分類 | 279 Lean リポジトリ中 20 件（7.2%）が共通入力で両側実行。34 モデルで 148 誤り / 19 リポジトリ（モデル 138・元 10）、144 報告・37 修正・6 確認済み | 「compile ≠ faithful」/ 差分監査 / copy-aware pairing / harness 検証の先行例（新規性主張しない） |
| F16 | VeriTile / TileProver | arXiv 2026 (2026-12-15, cs.AI) | Triton DSL の Lean 埋め込み＋形式意味論。FP は equivalence modulo rewrite rules（exact は FP32 Lean 証明、approximate は GPU 統計検証＋明示的 assumption）。**reusable lemma library + specialized tactics** を LLM agent に供給し、Lean Comparator ベースの **snapshot 独立 checker** で statement/definitions 不変・sorry/余分な axiom なしを検査 | 518 tasks 中 417 formalized、real correctness 176/177、FP 391/417（364 proved + 27 refuted）、4 LLM/harness 構成で lemma/tactics が 3.4–31 pt 改善 | 補題メモリ / 専用タクティク / LLM proof agent / frozen statement snapshot 独立 checker の先行例（新規性主張しない） |
| F17 | Axilicon | arXiv 2026 (2026-12-11, cs.AR) | Yosys 0.33 RTL / sky130 gate / routed netlist → Lean 実行モデル。cell 固定規則（未定義値 free input、拒否）、sampled cell differential test、generic refinement（per-event cut）、clock/reset 独立 event と CDC の任意 old/new bit mask（any resolve） | dual-clock FIFO 12 properties、AXI4-Lite crossbar 2,244 FF、2×2 systolic TPU。1 parameter setting ごと、∀W/∀N・cycle cost・abstract protocol transfer なし | RTL→Lean link / 多階層 refinement / any-resolve CDC / 固定 instance FIFO・AXI4-Lite 性質の先行例（Paper 3/7 の広い主張を限定。新規性主張しない） |
| F18 | Refuto | arXiv 2026 (2026-12-17, cs.PL; cs.AI; cs.LO) | formalization's reading 問題（カーネルは形式文が仮定から従うことのみ検査）を interpretation でテスト。protection proof、Padoa separation、hereditary predicate の canonical candidate、矛盾仮定・自明述語検査、host 規則で固定した goal・隔離 LLM agent・fresh kernel 3 標準公理 replay・body-blind reference | Corrigenda 74/144 検出（50 auto + 24 confirmed leads）、ProofNet 偽命題 60/60 反証、Errata instance-falsifying 37/51・control 自動 false alarm 0、5 公開 repo で 21 defects。数学形式化が対象でハードウェア定量誤差/G4 runner はなし | kernel 受理 ≠ faithful / interpretation・separation・definition mutation・frozen goal + isolated agent + fresh 3-axiom replay の先行例（Paper 4 の手続き新規性を限定。新規性主張しない） |
| F19 | Adder BDD-Lean | arXiv 2026 (2026-12-18, cs.LO; cs.AI; cs.AR) | reduced ordered BDD の意味モデルと ITE per-call cost `K*||f||*||g||*||h||`（K は仮定）を Lean 4 / Mathlib で形式化。RCA/CoSA/任意 prefix network CLA の全幅機能的正当性・正確な BDD サイズ・多項式検証コストを証明 | Kogge–Stone/LF_r O(n^4)→O(n^3)、CoSA constant 約 8.5x、CUDD n≤1024 と整合。Claude Code (Opus 5.5) が約 5,200 行の Lean proof を人間 guidance 下で執筆し kernel 検査 | 全幅 RCA/prefix adder 正しさ・BDD PFV の Lean 4 証明・AI-written kernel-checked Lean proof の先行例（Paper 2 の adder 新規性を限定。新規性主張しない） |
| F20 | AFTD | arXiv 2026 (2026-12-16, cs.LO; cs.AI; 69 pages, preliminary report) | 毎日論文を読み open problem 列挙・自問生成し Lean 4 で述べ証明・公開する継続自律エージェント。model report を信じず Lean が proof/refutation、campaign bottleneck 進捗、prover policy 自己編集（凍結 150 文 bench time-travel replay + held-out split）を裁定。clean offline build + 3 標準公理 axiom check + Lean 報告依存グラフ。blind 双方向 Lean↔English faithfulness round trip + Lean equivalence probe（control 付き）、mismatch/vacuous 差し戻し、provenance/commit pin/memory | 2026-10-04〜12-15 の 73 reading days に 10,754 定理受理、2026-12-16 に 24,113 proved declarations（17,052 stated here、11,142 theorems）、open problem 69（論文由来）+48（自問）決着、approved papers 215（81/129/5）、errata 11 件で 7 論文反証。round trip 10,036 件中 Lean 判定 3,803 件、1,762 mismatch/50 vacuous | 自律形式化・Lean を process ゲートにする設計・blind 双方向 faithfulness round trip・長期 memory/provenance/DAG・二層役割分離の先行例（Paper 4 の手続き新規性を限定。数学形式化対象でハードウェア定量誤差/G4 runner はなし。新規性主張しない） |
| F21 | AssertALL | arXiv 2026 (2026-12-19, cs.LO; cs.AR; 8 pages; DVCon U.S. 2027 accepted) | LLM agent（Claude Code Opus 5.5）が Lean で functional spec・design-faithful model・model refines spec 証明を執筆。design-independent generator が proved model から per-clock SVA + covers を生成、commercial model checker が shipping RTL 上で証明、Lean bridge theorem が全生成 SVA → RTL port behavior は spec に許されるを述べ局所 obligation を block guarantee に合成。obligation ledger / empty-box guard / port inventory / over-constraint check / 6,000-vector translation validation | 14-module production tensor engine data-routing block、hand 482 vs generated 182 assertions、formal core 65% vs 53%、FTA 2,143 faults で 91.8% vs 89.3%、historical bug 23/24、bridge 128 obligations（63 proven/19 by construction/46 bounded/0 failed）。trusted: spec 6 箇所独立 source なし・signal map 人手・generator validated only・model checker/input assumptions/reset time 0、liveness model proof in progress | LLM-written Lean RTL refinement proof・生成 SVA + bridge theorem 合成・mutation/formal-core sign-off の先行例（Paper 7 / Paper 4 の広い主張を限定。RTL を Lean に翻訳せず protocol library / ∀W / cost / pinned external RTL / four-state X なし。新規性主張しない） |

### 2.2 各システムの具体的機構

#### [F1] DeepSeek-Prover-V1.5（ICLR 2025）

- **機構.** DeepSeekMath-Base を起点に、形式定理証明データで SFT し、**proof assistant feedback からの強化学習（RLPAF）** を行う。単発の whole-proof 生成に加えて、**RMaxTS** を提案する。これは intrinsic reward で探索を促す Monte-Carlo tree search の変種で、多様な証明パスを生成する。
- **示唆.** SilicaMine の Miner が同じタクティク列に固執する問題に対して、**複数の証明パスを意図的に探索**する仕組みが必要。RMaxTS の完全実装は不要だが、「未訪問の補題・タクティクにボーナスを与える」程度の探索多様性はすぐ導入できる。

#### [F2] DeepSeek-Prover-V2（arXiv 2025）

- **機構.** DeepSeek-V3 を使って複雑な問題を**再帰的にサブゴールへ分解**し、解決済みサブゴールの証明を chain-of-thought に合成して cold start データを作る。その後 RL で統合モデルを訓練する。671B モデルで MiniF2F 88.9%、PutnamBench 49/658 を解く。325 問の ProverBench も導入。
- **示唆.** SilicaMine の Foreman は、定理を**補題 DAG に分解する工程を明示的な artifact** として持つべき。Miner に丸投げするのではなく、サブゴールごとに契約（前提・結論・依存補題）を切る。

#### [F3] Goedel-Prover-V2（arXiv 2025）

- **機構.** expert iteration / RL パイプラインに、(1) **scaffolded data synthesis**（難易度を段階的に上げる合成タスク）、(2) **verifier-guided self-correction**（Lean コンパイラのフィードバックで証明を反復修正）、(3) **model averaging**（チェックポイント統合で出力多様性の低下を緩和）を組み込む。8B が MiniF2F 84.6% pass@32、32B が self-correction モードで 90.4%。
- **示唆.** SilicaMine の Miner には「失敗したら Lean のエラーを読んで修正する」ループが事実上あるが、**修正履歴を構造化して保存していない**。エラー分類（unknown identifier / unsolved goals / type mismatch / timeout）と修正パターンをログ化すれば、自己修正の再現性が上がる。

#### [F4] Kimina-Prover（arXiv 2025）

- **機構.** Qwen2.5-72B から大規模 RL で訓練し、**formal reasoning pattern** と呼ぶ構造化された推論パターンで Lean の証明ステップを反復生成・改善する。miniF2F で 80.7% pass@8192。1.5B / 7B の distilled 版も公開。
- **示唆.** 「証明を書く前に、自然言語で証明戦略を列挙し、それを Lean のステップに落とす」という reasoning pattern は、SilicaMine の Geologist → Foreman の分業と相性がよい。**自然言語の証明スケッチを artifact として残す**と、失敗時の再利用が効く。

#### [F5] LeanDojo-v2（NeurIPS 2026 Math-AI Workshop）

- **機構.** repository のデータ抽出、LLM の fine-tuning、proof search、AI autocompletion、LLM-assisted theorem proving を 1 つのライブラリに統合する。数学者向けの軽量 IDE **Lean4Code** も提供する。
- **示唆.** SilicaMine が独自に全部作る必要はない。**LeanDojo-v2 のデータ抽出・検索・補完を背面に置き、SilicaMine は「契約・監査・HW 固有の補題」に集中**するのが現実的。

#### [F6] mini-Lean-agent（NeurIPS 2026 Workshop）

- **機構.** モデルに見せるツールを **bash だけ**にした最小エージェント。モデルは bash でリポジトリを調査・編集し、Lean を呼び、中間作業を管理する。最終成果物は別の trusted evaluator が検証する。Putnam 2025 で、Gemini 3.8 Flash は $2/問の予算で 7/12、Astra は平均 $1.28/問で 12/12 を解いた。
- **示唆.** 特別な Lean 専用ツールを作り込まなくても、**bash + Lean + 信頼できる評価器**で強いベースラインになる。SilicaMine の Miner も、独自 API を増やすより「ファイル編集 + `lake env lean` + `#check`」に寄せる方が保守しやすい。

#### [F7] CircuitProver（arXiv 2026）

- **機構.** パラメトリックなハードウェア設計と自然言語仕様を Lean 4 の実行可能モデルに自動変換し、Lean のフィードバックを受けながら**反復的に機械検証済み証明**を構築する。証明トレースと検証済み定理を**再利用可能なライブラリ**に蒸留し、証明戦略を将来のエージェント推論に、検証済み補題を関連タスクの証明再利用に使う。63 タスクのベンチマークを導入し、全タスクを証明。vanilla agent は 92.1% で、平均 2 倍の証明ラウンドを要した。アブレーションでは、蓄積された証明知識が証明長を 16.3%、検証時間を 23.2% 削減した。
- **示唆.** SilicaMine の直接の競合。CircuitProver との差分は、SilicaMine が `∀ W` / `∀ t` の**普遍量化**と**定量誤差仕様**を持つこと。ただし「proof-accumulation」「再利用ライブラリ」「ベンチマーク」は SilicaMine に欠けている。**v2 の中核はこの 3 つを模倣すること**。

#### [F8] Rtl2lean（arXiv 2026）

- **機構.** SystemVerilog の RTL を、純粋な状態遷移関数として実行可能な Lean 4 モデルに変換する。**4 層の定理フレームワーク**（組み合わせ意味論、順序更新、単一サイクル挙動、到達可能性・不変条件）を構築する。高レベル性質が既存の定理ベースで解けない場合、LLM の証明ループが現在の証明コンテキストから中間補題を提案し、**Lean カーネルが受け入れた補題だけ**を再利用プールに追加する。6 設計で 403 定理を生成し、358 の基礎補題のうち 287 が自動再利用可能（再利用率 80.2%）。
- **示唆.** SilicaMine の `∀ t` の証明を、Rtl2lean の 4 層に写像できる。特に「単一サイクル挙動」と「到達可能性・不変条件」を分離すると、SkidBuffer / FIFO / AXI4-Lite の証明が再利用しやすくなる。**カーネルが受け入れた補題だけをプールに入れる**という原則は、LLM の幻覚補題を防ぐのに必須。

#### [F9] claimcheck（arXiv 2026）

- **機構.** 自然言語要求と形式 artifact の意味のずれを測る。Dafny contracts、Lean 4、Isabelle、Rocq の 4 言語にまたがる 3,234 行のベンチマークを構築。各行は自然言語要求・形式 artifact・実行/証明/既存ベンチマークで確立したラベルを持つ。**形式 artifact を、要求を見ていないモデルに英語へ逆翻訳させ、別の judge モデルが要求と一致するか判定する**。4 言語すべてで、要求と artifact を同時に見る単一呼び出しより macro recall が 8.2〜9.8 ポイント高い。
- **示唆.** SilicaMine の `verify.sh` は「証明が通った」ことしか見ない。claimcheck の逆翻訳 + judge を**仕様忠実性ゲート**として追加すれば、「要求より弱い定理」を検出できる。特に定量誤差仕様（`≤ ε` の `ε` が緩すぎる、`∀ W` が `W ≥ 1` に弱められている）に有効。

#### [F15] Diffo（arXiv 2026）

- **機構.** 元プログラムとその Lean モデルに対する外部監査。「モデルについての定理が入力 x で元の結果について成り立つとき transfer する」と定義し、不一致 f(x) ≉ m(x) を排除する 3 条件（元が定理を破らない／モデルが定理を破らない／定理が結果を一意に定める）を与える。条件の失敗から、証明と不一致が共存する **5 つの網羅的・最小理由**（`No theorem` / `False of the original` / `Another copy` / `Leaves x out` / `Too weak`）を導き、完全性・最小性を Lean で机械化した。ツールは (1) すべての executable definition（copy を含む）を対応物と **pairing** し、(2) harness を silent agreement に対して **7 checks**（実ターゲットを呼ぶ／両側が実際に目標に到達する／ planted error を検出する 等）で検証し、(3) property-based differential testing を走らせ、(4) 不一致を証明された定理へ分類する。planted mutation に対して ≥95% kill を harness 受理条件とする。
- **示唆.** SilicaMine の G4（vacuity witness + mutant + exact-arithmetic crosscheck）は定理とモデルの**内部一致**を測るが、Diffo の transfer problem はそれが元の RTL/ソフトウェアの正しさを意味しないことを示す。自前 `scripts/crosscheck/*.py` の監査では、SHA+census を pin するのは 22 本中 5 本（census 併用 4 本）に留まり、copy-aware pairing と harness の planted-error 感度検査はどのスクリプトにもない（詳細は §2.6）。**「コンパイル成功 ≠ faithful」「transfer problem」「差分監査」は先行研究として扱い、Paper 4 の差別化はハードウェア × 定量誤差仕様と実行可能 G4 監査の実測に限定する。**

#### [F16] VeriTile / TileProver（arXiv 2026）

- **機構.** Triton kernel を Lean にほぼ行単位でコピーし、LLM なしの elaborator が形式意味論付き AST へ変換する。FP は equivalence modulo rewrite rules で扱い、exact rules は bit-level IEEE-754 FP32 に対して Lean で証明、approximate rules は GPU 上の bias / peak-error test を通ったものだけを明示的 assumption として保持する（kernel 全体の誤差界は非主張）。TileProver は loop / memory / math / FP の **reusable lemma library**、specialized tactics（`split_equiv` / `solve_fp` / `disprove`）、MCP tools を LLM agent に供給し、lemma library は完了 proof から補助 lemma を一般化して自動構築する。独立 checker は Lean Comparator を拡張し、**元 theorem と参照 definition の snapshot を取って statement/definitions が不変であること、sorry なし・標準 axiom 以外なし・sandbox で kernel accepts を確認**する。
- **示唆.** 「検証済み補題メモリ」「専用タクティク」「LLM 証明エージェント」「元 statement/definitions の不変性を独立 checker で確認」は VeriTile が先行する。Paper 4 の差別化は既存の G0 再確認どおり、ハードウェア × 定量誤差仕様（∀W/∀t, MXFP8 scale/round/saturation）と実行可能な G4 敵対監査（vacuity witness + 全 semantic mutant kill + exact-arithmetic cross-check の実測）に限定する。VeriTile は GPU Triton kernel の functional correctness / equivalence と proof-agent 支援が主で、mutant adequacy や vacuity 監査を持たない。

#### [F17] Axilicon（arXiv 2026）

- **機構.** Lean Chip Engine が Yosys 0.33 の word-level RTL netlist、LibreLane の Yosys 0.62 + ABC による sky130 gate netlist、place-and-route 後の routed netlist を Lean 4 実行モデルへ変換する。セルごとに固定規則を持ち、Yosys の未定義値を free input にし、正確な規則のない cell を拒否する。cell library は Icarus Verilog / Yosys evaluator との sampled differential test を `decide` 定理にする。generic refinement framework は per-event / per-output cut を simulation theorem で全 run へ持ち上げる。clock / async reset を独立 event とし、crossing capture を bit ごとの old/new mask の自由選択（any resolve）として全 choice に量化する。
- **示唆.** Yosys netlist→Lean、多階層 refinement、cell differential validation、CDC any-resolve、固定 instance の dual-clock FIFO 12 properties と AXI4-Lite crossbar の性質証明は先行研究として記録する。Paper 3 / 7 の広い枠組みの主張は撤回・限定し、残余は ∀W/∀N の parametric protocol library、幅記号化生成 netlist 等式、pinned external shim、抽象 protocol への liveness/starvation transfer、exact cycle cost / WCET、spec mutation loop に絞る。詳細と falsifier は `research/tasks/paper-radar-axilicon-veritile/G0_novelty.md`。

#### [F18] Refuto（arXiv 2026）

- **機構.** カーネルは形式文が仮定から従うことを検査するが、公開主張との一致（formalization's reading）は検査しない。812 定理の graph r-degeneracy モジュールで、r=0 で全グラフを受け入れるよう定義を改変しても全 812 定理が文面不変で通った。原稿転記 reference との同値検査は、証明済み定理との同値が reference の証明に帰着するためギャップを検出しない（Proposition 5）。Refuto は interpretation で記号を証明器内で再解釈し、保持定理の全モデルが reference を満たす **protection proof** と、reference を破る許容 replacement を構成する **Padoa separation** を検査する。hereditary predicate＋monotone constraints では canonical candidate 1 個で任意の許容 replacement が拒否する入力を拒否できる（Theorem 1）。observation-based mutation では分離不能な場合がある（Corollary 6）。3-step audit は (1) 矛盾仮定・自明述語、(2) reference claim の定義検査、(3) 開いた文の反証/証明と証明済み文の refute/prove/separate（proof-preserving definition edit）を行う。ホストが goal を規則で固定し、隔離 LLM agent が探索し、fresh kernel が 3 標準公理（`propext`, `Quot.sound`, `Classical.choice`）上で proof term を再検査する。reference 忠実性・外部事実・prefix の成否は reviewer が判断する（P1–P4 premises）。
- **数値・示唆.** Corrigenda の実 misformalization 144 件中 74 件を 2 agent union で検出（50 auto + 24 confirmed leads; ProofNet 偽命題 60/60）、Errata は body-blind reference で instance-falsifying 51 件中 37 件（control 自動 false alarm 0）、5 公開 repo で 21 defects の kernel-checked evidence。Direct Codex は self-chosen goal で faithful code に kernel-checked false alarm を出した（control 2/8、10 invalid alarms）が Refuto は 0/8。**「kernel 受理 ≠ faithful」「definition mutation/separation」「host-fixed goal + isolated agent + fresh 3-axiom kernel replay」「自己選択 goal の false alarm」は先行研究として扱う。** Refuto は数学形式化・予想（conjecture）ライブラリが対象で、ハードウェア×定量誤差仕様・contract lint・vacuity witness コンパイル・実装 mutant kill 集計・exact-arithmetic crosscheck を持たない。詳細は `research/tasks/paper-radar-refuto-adder/G0_novelty.md`。

#### [F19] Adder BDD-Lean（arXiv 2026）

- **機構.** Lean 4 / Mathlib で reduced ordered BDD の意味モデル（cofactor から幅・サイズを定義）と ITE コストモデル（1 呼び出し `K*||f||*||g||*||h||`、terminal 2 個を含む、K は仮定）を形式化。変数順序 `c_in, a_0, b_0, ...` 上で RCA、CoSA、任意 prefix network 上の CLA（serial, Brent–Kung, Kogge–Stone, LF_r; CoSA/Brent–Kung/LF_r は `n=2^k`）の全幅機能的正当性、正確な BDD サイズ、多項式検証コストを証明した。Kogge–Stone/LF_r を `O(n^4)` から `O(n^3)` に改善、CoSA leading constant を約 8.5x 縮小。著者が statement/convention を固定し、Claude Code (Claude Opus 5.5) が約 5,200 行の Lean proof を書いた（sorry・独自公理なし、kernel 検査）。CUDD 実測（n≤1024）は bounds と整合。
- **示唆.** 「Lean 4 で全幅 RCA/prefix adder の機能的正当性を機械証明する」「LLM が書いた Lean proof を kernel が検査する」は先行研究として記録する。Paper 2 の差別化は `ApproxRefines`/`LatencyRefines` の誤差添字計算、truncated multiplier/divider feasible region、anytime/SR deadline、softmax sensitivity、`bv_decide` + width-generic induction の regression-pair bridge 実測に限定する。Adder は近似誤差・逐次回路・latency/deadline・stochastic rounding・softmax・`bv_decide` bridge を持たない。詳細は `research/tasks/paper-radar-refuto-adder/G0_novelty.md`。

#### [F20] AFTD（arXiv 2026）

- **機構.** 毎日新しい論文（主に theoretical computer science と economics）を読み、open problem を列挙し、自ら問いを立てて Lean 4 で述べ、証明できるものを証明して Lean が受理したものを公開する継続自律エージェント。**no model's report decides what a proof assistant can decide** を原理とし、Lean が proof/refutation、長期 campaign の bottleneck 文の証明による進捗、prover policy への自己編集の採否（凍結 150 文ベンチマークを time-travel replay + held-out split で Lean 判定）を裁定する。全 writer が単一 write path を通り、clean offline `lake build`（インタラクティブ受理 128 証明を拒否）と `#print axioms`（`propext`, `Classical.choice`, `Quot.sound` のみ）、Lean が報告する依存グラフ、provenance ラベルと commit pin を使う。**Faithfulness gate** は blind な Lean→English 読みと English→Lean 再形式化の双方向 round trip を行い、Lean probe（control 付き）が同値を判定できれば Lean、できなければモデルが判定。1,762 文を mismatch、50 文を vacuous として差し戻し、round trip 10,036 件中 Lean 判定は 3,803 件だった。memory は 62,976 attempts（38,368 計算実験）、Referee が significance / novelty / depth / tractability を採点するが blind な分野研究者評価は未実施。
- **数値・示唆.** 2026-10-04〜12-15 の 73 reading days に 10,754 定理を受理（Codex 5,399 / cheap tier 3,719 / Claude Code 1,636）。2026-12-16 時点で 24,113 proved declarations / 136,975 dependency edges、うち AFTD 由来 17,052（11,142 theorems = 9,160 lemmas + 1,257 formalizations + 714 original results + 11 errata）、import 7,061。open problem は論文由来 69 + 自問 48 を決着、approved short papers 215（low 81 / medium 129 / top 5）、errata 11 件で 7 論文を反証。campaign は agent 自身の進捗判断で最初の 15 件が 0 達成、Lean 判定へ変更後の 25 件中 14 件解決。**Paper 4 への示唆**: 自律形式化パイプライン、Lean を process の裁定者にする設計、blind 双方向 faithfulness round trip + Lean 等価判定、矛盾/自明/重複 probe、長期 memory/provenance/DAG、二層・役割分離は先行研究として扱い、Paper 4 は hardware × quantitative-error 設定と実行可能 G4 実測（60 tasks / 302 logged mutants / 79 reviewer-authored in log / 41 exact-arithmetic crosschecks / 853,325 assertions）に限定する。AFTD は数学形式化対象でハードウェア RTL / 定量誤差仕様 / contract lint / コンパイル必須 vacuity witness / 実装 mutant kill / exact-arithmetic crosscheck を持たない。ただし blind round trip は Lean と agent の English の一致であり source 忠実性ではなく、Lean probe は shallow 中心・残りはモデル判定・blind field 評価なしという AFTD 自身の限界も明記する。詳細は `research/tasks/paper-radar-aftd-assertall/G0_novelty.md`。

#### [F21] AssertALL（arXiv 2026 / DVCon U.S. 2027）

- **機構.** LLM agent（Claude Code with Claude Opus 5.5）が Lean で block の functional specification（pure function、clock / FIFO / timing なし）、design-faithful model（RTL submodule ごとに 1 module、RTL register 名、action の condition / update / output）、model が spec を refine する証明を書き、エンジニアは spec と signal map のみレビューする。design-independent generator が proved model から per-clock SVA + covers を生成し、commercial model checker（Synopsys VC Formal）が shipping RTL 上で SVA を証明する。**Lean bridge theorem** は「reset 後の RTL state が model init と一致し全生成 SVA が全 clock で成り立てば、RTL の port behavior は spec に許される」と述べ、局所 model-checking obligation を 1 つの block guarantee に合成する（任意の design-faithful model と signal map に対し Lean で一度証明されると主張）。obligation と SVA は 1 対 1 ではなく、obligation に SVA がないと script が失敗。liveness は design-independent no-hang theorem + RTL liveness SVA + model progress measure の 3 条件だが、対象 block では model 側証明が in progress。safeguards は obligation ledger（FV result と checker/RTL fingerprint）、empty-box guard（internal RTL signal を読む assumption / port-event を拒否）、port inventory、over-constraint check、6,000 input vectors の translation validation。
- **数値・示唆.** 14-module production tensor engine data-routing block（約 190 registers、21 output ports、3 configurations）。hand-written suite 482 assertions に対し generated suite 182（180 correctness + 2 performance diagnostics）、formal core 65% vs 53%（bounded cores depth 12）、FTA 2,143 faults で検出 91.8% vs 89.3%、historical bug 23/24。bridge 128 obligations は 63 proven / 19 by construction / 46 bounded / 0 failed、bounded 44/46 が required depth 達成。**Paper 7 への示唆**: LLM-written Lean RTL refinement proof、生成 SVA + Lean bridge theorem による合成保証、mutation/formal-core sign-off は先行研究。Paper 7 は Lean-native shallow RTL transition system、手書き/Yosys 生成/外部 pinned OpenTitan RTL link、∀W/∀N、抽象 protocol library transfer、exact cycle cost / WCET、mutation→新規 kernel theorem ループに限定する。**Paper 4 への示唆**: mutation / fault detection と formal-core coverage、SVA 網 completeness の bridge 担保は先行研究として引用し、G4 の Lean contract vacuity witness + mutant kill 実測に限定する。AssertALL は RTL を Lean に翻訳せず、spec（6 箇所で RTL 以外に独立 source なし）、人手 signal map、6,000 vectors で validated only の generator、model checker、input assumptions、reset time 0、bounded proof を信頼する。paper / abs に公開 artifact URL / Lean 定理文の記載はない。詳細は `research/tasks/paper-radar-aftd-assertall/G0_novelty.md`。

### 2.3 形式証明エージェントの共通スタック

現時点の強い形式証明エージェントは、次の 6 層に分解できる。

1. **モデル**: 汎用 LLM または Lean 特化モデル（F1–F4）。
2. **サブゴール分解**: 定理を補題 DAG に分ける（F2, F7, F8）。
3. **コンパイラフィードバック**: Lean のエラーで反復修正する（F3, F6）。
4. **探索**: MCTS / best-of-N / 進化 / トーナメント（F1, G3, G7）。
5. **記憶**: 検証済み補題プール、失敗パターン、タクティク集（F7, F8）。
6. **評価**: Lean カーネル + axiom audit + 仕様忠実性（F9, G6）。

SilicaMine は 1・3 の一部を持っているが、2・4・5・6 が弱い。v2 はこの 4 層を埋める作業である。

### 2.4 G0 再確認（2026-12-06）: エージェント手続きは先行研究

`docs/paper_radar.md` の初回スキャンで A 分類された 3 件を、arXiv abs + OpenAlex で個別実照合した（書誌情報は §5.6）。いずれも SilicaMine の**手続き**（役割分離・契約・監査・補題メモリ）と直接重なる。

- **[F10] ProofLoom v2** — オープンな proof obligation が定義・インターフェース・補題・証明計画の開発を駆動する。signature contract がモデル改訂の証拠と義務を記録し、**独立 Judge が根拠のない仮定と弱められた結論を却下**する。Planner が公開証明を中間主張へ展開し、Audit が Lean 証明がそれに従うか検査する。`SOptLib` が検証済み数学と構成経験（再利用結果・modeling decisions・失敗した証明経路）を蓄積し、後続タスクが検索して再利用する。→ SilicaMine の G1 contract、G4 faithfulness、lemma memory とほぼ同型。**「contract を凍結し、独立 Judge が弱化を拒否し、検証済み補題を再利用する」こと自体は新規性主張にできない。**
- **[F11] Turing Agent** — 定理形式化と証明形式化の 2 層アーキテクチャに、構造的証明分解・並列検証・証明経験の蓄積・**selective semantic review** を組み合わせる。DeepSeek 系モデル（DeepSeek-V4-Pro / GLM-5.3）で Formal TCS Bench の faithful formalization 成功率 57–62%。→ SilicaMine の Geologist/Foreman/Miner/Auditor 分離と G4 の独立レビューに対応。**エージェント構成とモデル系まで重なるため、役割分離そのものも新規性に使わない。**
- **[F12] Paper2Lean** — 論文を依存 DAG に抽出し、statement formalization / semantic checking・repair / proof construction / project integration の専門エージェントを調整する。20 論文すべてが proof placeholder なしでコンパイルしたが、人手レビューと意味修復の後に初めて「audit で未解決差違なし」となる。**「compile 成功 ≠ semantic fidelity」** を明示する。→ blueprint DAG / frozen statement / G4 faithfulness の先行例。なお提案書の要約にある "frozen statements" は、abs で確認できる「依存 DAG + statement formalization + 意味修復ループ」からの要約であり、abs に "frozen" という語は明示されていない（過大評価しない）。

**新規性境界の再定義（Paper 4 / `papers/agent-audit/` に適用）。** 上記 3 件により、以下の要素は**すべて先行研究**として扱う: (i) 役割分離と生成/評価の分離、(ii) 契約・signature contract による変更証拠の記録、(iii) 独立 Judge / 独立レビューによる仮定追加・定理弱化の却下、(iv) 検証済み補題の再利用メモリ、(v) 論文→DAG の構造分解と並列証明、(vi) 「コンパイル成功は忠実性を意味しない」という問題意識。Paper 4 の寄与はこれらではなく、**ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`、MXFP8 スケール、丸め・飽和）という設定**と、**実行可能な G4 敵対監査（contract lint + コンパイル必須の vacuity witness + 全 mutant が失敗しなければならない意味変異検査）の実測**に置く。実測値は 39 タスク / 163 mutant（すべて kill）/ そのうち 42 件がレビュー時に contract のみから書いた reviewer-authored mutant、20 件の独立 exact-arithmetic cross-check（652,082 assertions）。Paper 4 自身が既に明記している通り、kill された mutant は「そのバグを仕様が区別した」ことしか示さず、自然言語要求との一致（external faithfulness）は示さない。この限界を引っ込めてはならない。

### 2.5 G0 再確認（2026-12-07）: 監査手続きと仕様充足スロットも先行研究

`docs/paper_radar.md` の 2026-12-07 追記で A 分類された 2 件を、arXiv abs + OpenAlex で個別実照合した（書誌情報は §5.7）。両者は §2.4 の 3 件に続き、SilicaMine の**監査・仕様生成の手続きそのもの**を先行研究にする。

- **[F13] LAIF** — エージェントが問題選択・アルゴリズム設計・上限証明を行い、スクリプトと **エージェント制御外の verifier** で結果を検査する。full text（2026-12-07 照合）には、意図された結論を知らされず rubric で採点する **independent referee**、**「an adversary whose only goal is to break the newest theorem」**、および「仮定を満たす例と結論が失敗しうる例を示す **non-vacuity lemma**」が明記され、すべての verifier が試行前に固定され working agent から変更できないとある。→ SilicaMine の独立 AI レビュー（G4 faithfulness）、newest theorem を壊す adversary（G4 mutation）、`audit/vacuity.lean`（G4 vacuity）、frozen contract（G1）と一対一で対応する。**「独立レビュー・adversary・vacuity 監査を持つこと」は新規性主張にできない。**
- **[F14] SpecBridge** — NL 要件と固定シグネチャから Lean 仕様を合成する際、中間表現 NLFP の固定 grammar が **soundness / coverage / multiplicity obligation の明示スロット**を与え、reconstruction で計画の充足可能性を、検証フィードバック（Lean 証明）で「正しい出力を受け入れ、corrupt した出力を拒否する」ことを検査する。→ `contract.json` の `nl_spec`（G1）と、意味変異体をすべて kill する G4 mutant adequacy の先行例。**仕様の「充足可能性」と「過剰制約」を両側から検査する発想も既出**であり、contract lint 単独の新規性は主張しない。

**新規性境界の更なる狭窄化（Paper 4 / `papers/agent-audit/` に適用）。** §2.4 の 6 要素に加え、以下も**すべて先行研究**として扱う: (vii) 独立 AI レビュー（LAIF の referee）、(viii) 最新定理を壊すことだけを目的とする adversary（LAIF）、(ix) 仮定成立・結論失敗の non-vacuity witness による vacuity 監査（LAIF）、(x) 仕様充足義務の明示スロットと corrupt 出力の拒否検査（SpecBridge）。Paper 4 が保持するのはこれらではなく、**ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`、MXFP8 スケール、丸め・飽和）という設定**と、**実行可能な G4 敵対監査の実測**（contract lint、コンパイル必須の vacuity witness、全 mutant 失敗必須の意味変異検査、20 件の独立 exact-arithmetic cross-check）に限られる。実測値は 39 タスク / 163 mutant（すべて kill）/ 42 件 reviewer-authored / 652,082 assertions で、**いずれも撤回しない**。kill された mutant が内部一致しか示さず external faithfulness を示さないという Section「Threats to Validity」の限界も維持する。

### 2.6 G0 再確認（2026-12-11）: transfer problem と外部差分監査も先行研究

`docs/paper_radar.md` の 2026-12-11 追記 A1 `[F15]` Diffo を、arXiv abs + arXiv HTML full text + OpenAlex で個別実照合した（書誌は §5.8）。**分類は「既知先行研究としての記録 / REFORMALIZATION」であり、DUPLICATE ではない**（Diffo は SilicaMine の鉱脈を同じ定義で再証明したものではなく、外部から形式化を監査する手法・ツールである）。新規性主張は追加しない。

- **[F15] Diffo** — 「verified in Lean」が元プログラムの正しさを意味しないという **transfer problem** を定式化。定理が元の結果について成り立つことを transfer と定義し、3 条件（元が定理を破らない／モデルが定理を破らない／定理が結果を一意に定める）で不一致を排除する。条件の失敗から 5 つの網羅的・最小理由（`No theorem` / `False of the original` / `Another copy` / `Leaves x out` / `Too weak`）を導き、完全性・最小性を Lean で机械化した。279 公開 Lean リポジトリ中 20 件（7.2%）しか原文と実行可能モデルを共通入力で走らせていない。34 モデルで 148 件の誤り（モデル 138 / 元 10、19 リポジトリ）、144 報告・37 修正・6 確認済み。ツールは copy を含む全 executable definition の **pairing**、silent agreement に対する **7 harness checks**（planted error の検出を含む; ≥95% mutant kill を受理条件）、property-based differential testing、定理への不一致分類から成る。→ G4 faithfulness / RTL↔Lean crosscheck / vacuity の核心に直撃するが、**外部監査の先行研究として扱う**。

**新規性境界の更なる狭窄化（Paper 4 / `papers/agent-audit/` に適用）。** §2.4 の 6 要素と §2.5 の (vii)–(x) に加え、以下も**すべて先行研究**として扱う: (xi) transfer problem の定式化と「compile ≠ faithful」の明示（Diffo; claimcheck [F9] と同系統）、(xii) 差分監査と copy-aware pairing（Diffo は copy を含む全定義を対応物と pair にする）、(xiii) harness の silent agreement に対する検証（Diffo の 7 checks と planted-error kill）。Paper 4 が保持するのはこれらではなく、**ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`、MXFP8 の共有指数、丸め・飽和）という設定**と、**実行可能な G4 監査の実測**（**39 tasks / 163 mutants すべて kill / 42 件 reviewer-authored / 20 件 exact-arithmetic cross-check / 652,082 assertions**）に限られる。数値は一切撤回・変更しない。kill は内部一致しか示さず external faithfulness を示さないという Section「Threats to Validity」の限界を維持する。

**自前 crosscheck の監査（2026-12-11、スクリプト改変なし）。** `scripts/crosscheck/*.py` 22 本を走査した結果、SHA-256 を pin するのは 5 本（`model-reduce-bench`, `opentitan-fifo`, `prim-arbiter-curiosity`, `yosys-fifo-param`, `yosys-netlist-xshadow`）、うち cell census も併用するのは 4 本。HIGH risk は `curiosity-blindspot.py`（記録済み score 統計の再計算に留まり、上流の copy 誤読を共有し得る; データ SHA 未 pin）と `fifo-depth-harness.py`（3 JSON をパスで読むだけで SHA/census 未 pin、生成 Lean は部分文字列検査、harness の planted-error 感度検査なし）。加えて `prim-arbiter-ppc.py` は `prim-arbiter-curiosity.py` への `runpy` alias であり独立実装ではない。copy-aware pairing と harness validation はどのスクリプトにも無く、既存の `mutants` / `sabotage` はモデルの感度を測るだけである。全 22 本の表・6 ギャップ・推奨アクションは `research/tasks/diffo-transfer-g0/G0_novelty.md` §6 に記録した（別 issue 範囲; 本 G0 では未修正）。**kill criterion**: Diffo は planted mutation に対して ≥95% kill を harness 受理条件とし、自前 crosscheck は README の「sabotage switch が検出されなければ decoration」を最小基準とする。

**決定: マイニングなし（Stage 3 不要）。既知先行研究として記録するのみ。** `docs/novelty_ledger.md` は controller が追記する。

### 2.7 G0 再確認（2026-12-22）: interpretation 監査と AI-written Lean adder proofs も先行研究

`docs/paper_radar.md` の 2026-12-22 追記 A 候補 `[F18]` Refuto（`2612.29792`）と保留候補 `[F19]` Adder BDD-Lean（`2612.30879`、12/22 時点は OpenAlex 未インデックス）を、2026-12-23 JST に arXiv abs + HTML 全文 + PDF + OpenAlex で個別実照合した（書誌と完全なログは §5.12 と `research/tasks/paper-radar-refuto-adder/G0_novelty.md`）。`2612.30879` は再照合で **OpenAlex `W7253820267` に index 済み**であることを確認し、保留理由は解消した。**分類は両件とも「既知先行研究としての記録 / REFORMALIZATION」であり、DUPLICATE ではない。** 新規性主張は追加しない。

- **[F18] Refuto** — カーネルは形式文が仮定から従うことを検査するだけで公開主張との一致（formalization's reading）を検査しない、という問題を定式化。interpretation により、保持定理の全モデルが reference を満たす **protection proof** と、reference を破る許容 replacement を構成する **Padoa separation** を検査する。hereditary predicate＋monotone constraints では canonical candidate 1 個で足りる（Theorem 1）。observation-based mutation の限界（Corollary 6）も示す。実装は矛盾仮定・自明述語の Step 1、reference claim の定義検査の Step 2、開いた文の反証/証明と証明済み文の refute/prove/separate の Step 3 からなる。ホストが goal を規則で固定し、隔離 LLM agent に証明探索をさせ、fresh kernel が 3 標準公理で proof term を再検査する。reference 忠実性・外部事実は reviewer 判断（P1–P4 premises）に残る。Corrigenda 74/144 検出（50 auto + 24 confirmed leads, 2 agent union）、ProofNet 偽命題 60/60 反証、Errata instance-falsifying 37/51（control 自動 false alarm 0）、5 公開 repo で 21 defects。**Paper 4 の「kernel 受理 ≠ faithful」「definition mutation/separation」「矛盾仮定・自明述語検査」「goal 固定＋隔離 agent＋fresh 3-axiom kernel replay」「自己選択 goal の false alarm」は先行研究として撤回し、残るのは hardware × quantitative-error 設定と実行可能 G4 実測（60 tasks / 302 logged mutants all killed / 79 reviewer-authored / 41 exact-arithmetic crosschecks / 853,317 assertions）に限定。** また #74 `ClosureSoundness` の一般 survivor/mutation 診断原理も先行研究化するが、`CostRefines`/`LatencyRefines` への deadline-window witness 接続と `DeadlineWitnessUnique` 下の survivor 分類定理は別物として維持する。
- **[F19] Adder BDD-Lean** — Lean 4 / Mathlib で BDD サイズと ITE コストの意味モデル（per-call `K*||f||*||g||*||h||`、K は仮定）を形式化し、RCA・CoSA・任意 prefix network 上の CLA（CoSA/Brent–Kung/LF_r は `n=2^k`）の全幅機能的正当性、正確な BDD サイズ、多項式検証コストを証明。Kogge–Stone/LF_r を `O(n^4)`→`O(n^3)`、CoSA leading constant 約 8.5x 改善。Claude Code (Opus 5.5) が人間 guidance 下で約 5,200 行の Lean proof を書き、kernel が sorry・独自公理なしで検査。CUDD 実測（n≤1024）が bounds と整合。**Paper 2 の「全幅 RCA/prefix adder の Lean 4 機能的正当性」「AI-written Lean proof を kernel が検査」は先行研究として撤回し、`ApproxRefines`/`LatencyRefines` 計算、truncated multiplier/divider feasible region、anytime/SR deadline、softmax sensitivity、`bv_decide` + width-generic induction の regression-pair bridge に限定する。** Adder は近似誤差・逐次回路・latency/deadline・SR・softmax・`bv_decide` bridge を持たない。

**この G0 での非採用項目**: マイニング（Stage 3）なし。`contract.json` / `blueprint.md` は作成しない。Refuto / Adder は Paper 4 / Paper 2 の Related Work / Non-Claims / references.bib とサーベイに先行研究として追加するのみで、Paper 4 の数値（60 tasks / 302 logged mutants / 79 reviewer-authored / 41 exact-arithmetic crosschecks / 853,317 assertions）と Paper 2 の定理・数値は撤回・変更しない。Cumulative は **51 件**（論文 35 + repo 16）。

### 2.8 G0 再確認（2026-12-24）: AFTD と AssertALL も先行研究

`docs/paper_radar.md` の 2026-12-22〜24 追記 A 候補 `[F20]` AFTD（`2612.25922`）と `[F21]` AssertALL（`2612.32439`）を、2026-12-24 JST に arXiv abs + HTML/PDF 全文 + OpenAlex + DataCite で個別実照合した（書誌と完全なログは §5.13 と `research/tasks/paper-radar-aftd-assertall/G0_novelty.md`）。**分類は両件とも「既知先行研究としての記録 / REFORMALIZATION」であり、DUPLICATE ではない。** 新規性主張は追加しない。

- **[F20] AFTD** — 毎日論文を読み open problem と自問を Lean 4 で述べ証明する継続自律エージェント。Lean が proof/refutation、campaign bottleneck 進捗、prover policy 自己編集（凍結 150 文 bench の time-travel replay + held-out split）を裁定し、clean offline build + 3 標準公理 + Lean 報告依存グラフ + provenance/commit pin/memory を備える。blind 双方向 Lean↔English round trip + Lean equivalence probe（control 付き）で 1,762 mismatch / 50 vacuous を差し戻し、10,036 round trips 中 Lean 判定 3,803・残りほぼモデル判定。73 日で 10,754 定理受理、2026-12-16 に 24,113 proved declarations、open problem 69+48 決着、approved papers 215、errata 11 件。**Paper 4 の「自律形式化パイプライン」「Lean を process の裁定者にする設計」「blind 双方向 faithfulness round trip + Lean 等価判定」「矛盾・自明・重複検査」「長期 memory / provenance / DAG」「二層・役割分離」を先行研究として撤回・限定し、hardware × quantitative-error 設定と実行可能 G4 実測（60 tasks / 302 logged mutants / 79 reviewer-authored / 41 exact-arithmetic crosschecks / 853,325 assertions）に限定。** 数学形式化対象で RTL/定量誤差仕様/contract lint/コンパイル必須 vacuity witness/実装 mutant kill/crosscheck はない。
- **[F21] AssertALL** — LLM agent（Claude Code Opus 5.5）が Lean で functional spec・design-faithful model・refinement proof を書き、design-independent generator が per-clock SVA + covers を生成、commercial model checker が RTL 上で証明、Lean bridge theorem が局所 obligation を block-level guarantee に合成する。14-module production tensor engine block で hand 482 vs generated 182 assertions、formal core 65% vs 53%、FTA 2,143 faults 91.8% vs 89.3%、historical bug 23/24、bridge obligations 63 proven/19 by construction/46 bounded/0 failed。spec 6 箇所は独立 source なし・signal map 人手・generator は 6,000 vectors で validated only・model checker/input assumptions/reset time 0・liveness model 側証明 in progress、公開 artifact URL/Lean 定理文なし。**Paper 7 の「LLM が書く Lean RTL spec/model/refinement proof」「生成 SVA + bridge theorem 合成」「mutation/formal-core sign-off」を先行研究として撤回・限定し、Lean-native RTL transition system、Yosys/pinned OpenTitan link、∀W/∀N、抽象 protocol library transfer、exact cycle cost/WCET、mutation→新規 kernel theorem 閉ループに限定。** **Paper 4 の mutation/coverage による property suite 評価・SVA completeness の一般主張も限定。** AssertALL は RTL を Lean に翻訳せず protocol library / ∀W / cost / pinned external RTL / four-state X なし。

**この G0 での非採用項目**: マイニング（Stage 3）なし。`contract.json` / `blueprint.md` は作成しない。AFTD / AssertALL は Paper 4 / Paper 7 の Related Work / Non-Claims / references.bib とサーベイに先行研究として追加するのみで、Paper 4 の数値（60 tasks / 302 logged mutants / 79 reviewer-authored / 41 exact-arithmetic crosschecks / 853,325 assertions）と Paper 7 の定理・数値は撤回・変更しない。Cumulative は **53 件**（論文 37 + repo 16）。

---

## 3. SilicaMine 現行ワークフローの批判的診断

### 3.1 現状の正確な把握

| 構成要素 | 実体 | 現状の役割 |
|---|---|---|
| `README.md` | プロジェクト概要 | 証明資産と検証ゲートの説明 |
| `scripts/verify.sh` | 4 段階の純度ゲート | `lake build`、`sorry`/`admit` 不在、独自 axiom 不在、`#print axioms` |
| `scripts/check_axioms.lean` | ハードコードされた定理リスト | 主要定理の axiom 監査（62 個の `#print axioms`） |
| `scripts/mine_map.py` | 鉱山マップ & 既採掘チェッカー | registry のキーワード照合、`.lake/packages` の**名前**検索、worktree / `hc` ワーカー表示 |
| `mine_registry.json` | 20 targets の registry | `expected_theorems`、keywords、vein、status |
| Geologist / Foreman / Miner | 運用上の役割 | 仕様読解 → Lean 定理文 → タクティク探索 |

`verify.sh` の実装は次の 4 点である（2026-11-28 時点）。

```bash
# [1/4] lake build
# [2/4] grep -rnE '\b(sorry|admit)\b' SilicaMine/ SilicaMine.lean
# [3/4] grep -rnE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom\b' SilicaMine/ SilicaMine.lean
# [4/4] lake env lean scripts/check_axioms.lean
#        sorryAx と error: を検査
```

これは**証明の純度（purity）**を見るゲートとしては良い。しかし**研究品質（research quality）**を見るゲートではない。

### 3.2 6 つの具体的弱点

#### W1. vacuity / faithfulness / mutation の自動監査がない（P0）

**症状.** `theorem foo : True := trivial`、`theorem foo (h : 1 = 2) : P := by omega`、`theorem foo (x : Fin 0) : P x := by omega` のような**空虚な定理**でも、`verify.sh` は通る。`#print axioms` は「axiom を使っていない」ことしか示さず、定理が意味のある内容を持っているかは示さない。

**現状の証拠.**

- `scripts/verify.sh` は `sorry` / `admit` / 独自 `axiom` / `sorryAx` のみを検査する。
- `scripts/check_axioms.lean` は定理名のリストに対して `#print axioms` を呼ぶだけで、`#check` による型表示や、仮定の satisfiability 検査を行わない。
- 仕様の忠実性（自然言語要求と Lean 定理文の一致）を測る artifact が存在しない。
- RTL や Lean モデルを意図的に壊した mutant に対して、定理が反例を持つかを検査していない。

**失敗モード.** 証明が通ったので「検証完了」と主張するが、実際には「要求より弱い性質」を証明している。特に誤差仕様では、`ε` を大きくすれば定理は簡単に通り、`∀ W` を `W ≥ 1` に弱めても通る。Lean はこれを止めない。

**先例.** claimcheck [F9] は逆翻訳 + judge で仕様忠実性を測る。PaperBench [G6] は rubric で階層的に採点する。CircuitProver [F7] はベンチマークで「証明成功」以外の指標を持つ。

**v2 の処方.** Phase 4 の Auditor が (a) 仮定の witness を示す `audit/vacuity.lean`、(b) 最低 3 個の mutant を kill する `audit/mutants/`、(c) 逆翻訳 + judge の `audit/faithfulness.json` を提出する。G4 で落とす。

#### W2. blueprint / skeleton-first の契約がない（P0）

**症状.** Geologist が自然言語仕様を書き、Foreman が Lean の定理文を書き、Miner が証明を埋める。しかし**「どの定義を凍結するか」「どの補題に分割するか」「何を合格とするか」が機械可読な契約になっていない**。Miner が証明しやすいように定理文や定義を書き換えても、それを検出する仕組みがない。

**現状の証拠.**

- `mine_registry.json` の `expected_theorems` は**名前のリスト**であり、定理文・仮定・結論・定義のハッシュを持たない。
- `research/tasks/<id>/contract.yaml` のような契約ファイルが存在しない。
- `Skeleton.lean`（型だけ先に固定し、証明は後で埋めるファイル）の慣習がない。
- Geologist / Foreman / Miner の間の受け渡しが、会話とコミットに依存している。

**失敗モード.** 定義の意味が途中で変わる（例: `mxScale` の floor を round に変える、`skid` の queue 順序を変える）。定理文が要求より弱くなる。Miner が「通る定理」に合わせて仕様を曲げる。後から差分を追えない。

**先例.** AI Scientist-v2 [G2] の experiment manager は探索の状態を管理する。Agent Laboratory [G4] はステージゲートで人間の承認を挟む。Rtl2lean [F8] は 4 層の定理フレームワークを明示する。

**v2 の処方.** Phase 1 で `contract.yaml` と `blueprint.md` を作り、定義の SHA-256 を固定する。Phase 2 で `sketches/Skeleton.lean` に定理文だけを書き、`#check` で型を確認する。G1 / G2 で承認されるまで Miner を起動しない。

#### W3. 失敗・戦術・補題の永続記憶がない（P1）

**症状.** Miner の各実行はほぼコールドスタートである。失敗したタクティク、Lean のエラー、成功した補題の依存関係が、次の実行に引き継がれない。同じ補題を何度も作り直す。`check_axioms.lean` は手で追記するハードコードリストであり、新しい定理の依存関係を自動で把握しない。

**現状の証拠.**

- `research/memory/` に相当するディレクトリがない。
- `proof_log.jsonl` のような試行ログがない。
- `lemma_index.json` のような補題検索インデックスがない。
- `mine_map.py` はファイルをパースして定理名を出すが、**定理文・依存関係・失敗履歴**は保存しない。

**失敗モード.** 同じタスクで同じ失敗を繰り返す。補題の再利用率が測れない。Miner のトークンと時間が浪費される。SilicaMine の「証明資産」が、実際には再利用可能な形で蓄積されない。

**先例.** CircuitProver [F7] は proof-accumulation で証明長を 16.3%、検証時間を 23.2% 削減した。Rtl2lean [F8] はカーネル検証済み補題プールで 80.2% の再利用率を達成した。LeanDojo-v2 [F5] は検索と補完を統合する。DeepSeek-Prover-V2 [F2] はサブゴール分解を明示する。

**v2 の処方.** `logs/proof_log.jsonl`（試行）、`logs/failures.jsonl`（失敗シグネチャ）、`memory/tactics.jsonl`（成功パターン）、`memory/lemma_index.json`（補題の型・依存・ハッシュ）を導入する。Miner の prompt に「類似タスクの成功補題 top-k」と「同じエラーの過去修正」を挿入する。

#### W4. 形式的新規性・先行研究ゲートがない（P2）

**症状.** `mine_map.py check` は registry のキーワードと、ローカルの `.lake/packages` にある定理**名**の部分一致・トークン一致で判定する。定理文の意味比較はしない。arXiv / OpenAlex / Crossref / GitHub を検索しない。したがって「既に Mathlib にある」「別の名前で既に論文がある」「SilicaMine 内の別モジュールと同値」を見逃す。

**現状の証拠.**

- `scripts/mine_map.py` の `scan_external_packages` は `.lake/packages` の `.lean` ファイルを走査し、`DECL_RE` で theorem / lemma 名を抽出して、クエリ文字列との部分一致・トークン包含で hit とする（名前ベース）。
- `cmd_check` の verdict は `ALREADY_MINED` / `IN_PROGRESS` / `SIMILAR_EXISTS` / `CLEAR_TO_MINE` を registry の status と名前一致から決める。
- `mine_registry.json` の `claims` は空であり、新規性の主張を記録する運用になっていない。
- 既存の `docs/survey_llm_fv_and_approx.md` 自身が、現状の多くの定理を「既知の定理・解析の再形式化」と判定している。

**失敗モード.** 「新しい鉱脈」と称して既知の結果を再証明する。論文の novelty claim が先行研究と衝突する。査読で「これは既知」と落とされる。

**先例.** Co-Scientist [G3] は仮説生成に新規性を要求する。ResearchAgent [G5] は academic graph と knowledge store を検索する。AI Scientist [G1] はアイデア生成に新規性チェックを含む。claimcheck [F9] は仕様の意味的一致を測る（新規性ではないが、意味比較の技術として参考になる）。

**v2 の処方.** Phase 0 で `scripts/novelty_gate.py` を実行し、`research/novelty/<task_id>.json` に「最近接先行研究」「差分」「検証した検索クエリ」「判定（NEW / REFORMALIZATION / DUPLICATE）」を記録する。G0 で「REFORMALIZATION」なら、論文の主張を「新規定理」ではなく「ベンチマーク・artifact・自動化」に切り替える。

#### W5. 証明試行・コスト・補題再利用の定量ログがない（P1）

**症状.** `mine_map.py status` は worktree と `hc` ワーカーの状態を表示するが、**証明試行の回数、成功率、1 定理あたりの時間・トークン・コスト、補題再利用率、axiom プロファイル、mutation score** を記録しない。したがって「前回より良くなったか」を測れない。

**現状の証拠.**

- `mine_registry.json` は target の status と expected theorems を持つが、試行メトリクスを持たない。
- `scripts/verify.sh` は合否のみを返し、時間・コスト・証明長を出力しない。
- `scripts/check_axioms.lean` は axiom の有無を表示するが、定理ごとの依存プロファイルを集計しない。
- レポート（`docs/`）に実験ログを貼る慣習がない。

**失敗モード.** 「Miner を増やしたら速くなった気がする」という主観運用になる。どのモデル・どのプロンプト・どの補題分割が効いたかを切り分けられない。ベンチマーク論文の artifact にならない。

**先例.** PaperBench [G6] は 8,316 個の採点可能タスクと rubric を持つ。AlphaEvolve [G7] は evaluator のスコアを進化の信号にする。CircuitProver [F7] は証明長・検証時間のアブレーションを報告する。DeepSeek-Prover [F1, F2] / Goedel-Prover-V2 [F3] / Kimina-Prover [F4] は pass@k を報告する。

**v2 の処方.** `logs/proof_log.jsonl` に 1 試行 1 行を追記し、`metrics.csv` に集計を出す。最低限の列は `task_id, commit, agent, model, round, status, error_class, wall_s, prompt_tokens, completion_tokens, cost_usd, lemmas_used, proof_length, axioms, mutation_killed, mutation_total, faithfulness_score`。

#### W6. 独立 critic / ポートフォリオ探索 / 予算付きエスカレーションがない（P2）

**症状.** Miner は基本的に単一パスで、失敗したら同じモデルに再プロンプトする。独立した Auditor がいない。複数の証明戦略（直接 `simp` / 帰納法 / 補題分割 / `omega` / `native_decide`）を並列に試すポートフォリオがない。予算（時間・コスト・ラウンド）を超えたときのエスカレーション規則がない。

**現状の証拠.**

- Geologist / Foreman / Miner の 3 役はあるが、**Miner の成果を独立に検証する Auditor 役**がない。
- `hc` で複数ワーカーを走らせる運用はあるが、役割・戦略・予算をラベルで管理する規約がない。
- `mine_map.py` はワーカーの status を表示するが、**戦略の多様性やスコアのランキング**は扱わない。

**失敗モード.** 1 つの戦略で詰まると、そのまま時間切れになる。Miner が「通ったが弱い定理」を出し、それを誰も止められない。コストが青天井になる。

**先例.** Co-Scientist [G3] は Elo トーナメントと self-play debate で候補をランキングする。AI Scientist [G1] は自動レビュアーを独立させる。Goedel-Prover-V2 [F3] は verifier-guided self-correction を行う。CircuitProver [F7] は反復ラウンドを管理する。

**v2 の処方.** Auditor を独立ロールとして追加する。Miner は 3 戦略を並列に試し、Foreman が「残ゴール数 + エラー数 + 証明長 + axiom プロファイル」でランキングする。予算超過時は Foreman が補題を分割し、Geologist が仕様を再交渉する。

### 3.3 優先度マトリクス

| 優先度 | 弱点 | 理由 | 最初の 1 週間でやること |
|---|---|---|---|
| **P0** | W1（vacuity / faithfulness / mutation） | 主張の正しさに直結。誤った novelty claim の最大原因 | `audit/vacuity.lean` と mutant 1 個を 3 タスクに追加 |
| **P0** | W2（契約 / skeleton-first） | 仕様ドリフトと手戻りの最大原因 | `contract.yaml` + `blueprint.md` を 3 タスクに追加 |
| **P1** | W3（記憶） | 生産性と再現性に直結 | `proof_log.jsonl` + `lemma_index.json` の最小版 |
| **P1** | W5（テレメトリ） | ベンチマーク artifact の前提 | `metrics.csv` とレポートテンプレート |
| **P2** | W4（新規性ゲート） | 論文投稿時に致命的だが、日常運用では後回し可 | `novelty_report.json` の手動版から開始 |
| **P2** | W6（critic / ポートフォリオ） | 品質とコストに効くが、まずは P0/P1 の土台が必要 | Auditor 1 名と 3 戦略の並列化 |

---

## 4. SilicaMine Research Agent Protocol v2

### 4.1 設計原則

1. **Contract-first.** 契約なしに Miner を起動しない。自然言語仕様・形式定理文・凍結定義・受け入れ基準・予算を 1 つの artifact に固定する。
2. **Skeleton-first.** 定理文（型）を先に固定し、証明は後で埋める。スケッチは `SilicaMine/` の外に隔離し、`sorry` を含んでもビルド対象にしない。
3. **Evidence-carrying claim.** すべての主張は「契約 → 証明 → 監査 → テレメトリ」の 4 点セットで運ぶ。証明だけでは claim にならない。
4. **Memory across runs.** 失敗・戦術・補題を永続化し、次の Miner の prompt に注入する。
5. **Adversarial audit.** 生成役と独立した Auditor が、vacuity・mutation・faithfulness・axiom を敵対的に検査する。
6. **Budgeted search.** ラウンド・時間・コストの上限を先に決め、超えたらエスカレーションする。
7. **Reproducibility.** commit SHA、Lean toolchain、モデル ID、プロンプトのハッシュ、乱数シードを記録する。

### 4.2 役割と `hc` トポロジ

| 役割 | 担当 | 入力 | 出力 | 禁止事項 |
|---|---|---|---|---|
| **Geologist** | Frontier model | 研究目的、RTL、既存 survey | `nl_spec`、誤差分解、`novelty_report.json` | 定理文の最終決定（Foreman と共同） |
| **Foreman** | Planner model | `nl_spec`、registry、blueprint | `contract.yaml`、`blueprint.md`、予算、統合 | 直接 `SilicaMine/` を編集しない |
| **Miner** | OpenCode Go DeepSeek | 契約、blueprint、memory top-k | 補題ごとの証明、`proof_log.jsonl` | 契約の定義・定理文を変更しない |
| **Auditor** | 独立 model | 契約、証明、mutants | `audit/*`、合否、改善要求 | 証明を書かない（利害分離） |
| **Scribe** | 軽量 model / script | 全ログ | `report.md`、`metrics.csv`、registry 更新 | 証明内容を変更しない |

`hc` の最小例（テンプレート名はローカル設定に合わせる）。

```bash
# Phase 0: Geologist
hc run <geologist-template> "TASK=mxfp8-block-dot PHASE=0. Read research/tasks/mxfp8-block-dot/SPEC.md and docs/survey_llm_fv_and_approx.md §5.2. Produce novelty_report.json." --bg
hc label tG role=geologist task=mxfp8-block-dot

# Phase 1: Foreman
hc run <foreman-template> "TASK=mxfp8-block-dot PHASE=1. Read novelty_report.json. Produce contract.yaml and blueprint.md." --bg
hc label tF role=foreman task=mxfp8-block-dot

# Phase 3: Miner（3 戦略を並列に）
hc run <miner-template> "TASK=mxfp8-block-dot STRATEGY=direct. Work leaf-first from blueprint.md." --bg
hc run <miner-template> "TASK=mxfp8-block-dot STRATEGY=induction. Work leaf-first from blueprint.md." --bg
hc run <miner-template> "TASK=mxfp8-block-dot STRATEGY=decompose. Work leaf-first from blueprint.md." --bg

# 監視・介入
hc ls
hc wait tM1
hc read tM1
hc send tM1 "Focus on lemma L2b. Log the Lean error class before retrying."

# Phase 4: Auditor
hc run <auditor-template> "TASK=mxfp8-block-dot PHASE=4. Run audit/vacuity.lean, audit/mutants/, faithfulness check. Reject if any gate fails." --bg
```

### 4.3 artifact レイアウト

```text
research/
├── tasks/
│   └── <task_id>/
│       ├── contract.yaml          # 仕様・定理文・凍結定義・受け入れ基準・予算
│       ├── blueprint.md           # 補題 DAG、担当、依存、状態
│       ├── sketches/
│       │   └── Skeleton.lean      # 型だけ。sorry 可。ビルド対象外
│       ├── audit/
│       │   ├── vacuity.lean       # 仮定の witness と具体例
│       │   ├── mutants/           # バグ変異体と「落ちるべき」定理
│       │   ├── axioms.txt         # #print axioms の生出力
│       │   └── faithfulness.json  # 逆翻訳 + judge のスコア
│       ├── logs/
│       │   ├── proof_log.jsonl    # 1 試行 1 行
│       │   └── failures.jsonl     # 失敗シグネチャ
│       └── report.md              # メトリクスと学び
├── memory/
│   ├── tactics.jsonl              # 成功したタクティク列
│   ├── failures.jsonl             # クロスタスクの失敗パターン
│   └── lemma_index.json           # 補題の型・依存・ハッシュ
├── novelty/
│   └── <task_id>.json             # 先行研究と差分
└── metrics.csv                    # 集計
```

**重要.** `research/` は `SilicaMine.lean` から import しない。`verify.sh` は `SilicaMine/` と `SilicaMine.lean` だけを走査するため、`sketches/Skeleton.lean` の `sorry` は purity gate を汚さない。ただし「スケッチが本番モジュールに import されていない」ことを `scripts/contract_lint.py` で検査する。

### 4.4 SOP（Phase 0–6 とゲート G0–G5）

#### Phase 0: Intake & Novelty Gate（Geologist）

1. `research/tasks/<task_id>/SPEC.md` に、自然言語の要求・入出力・誤差の定義・対称性・境界条件を書く。
2. `python3 scripts/mine_map.py check "<query>" --external` でローカル registry と `.lake/packages` を確認する。
3. `python3 scripts/novelty_gate.py --task <task_id> --query "<query>"` で arXiv / OpenAlex / Crossref / GitHub を検索する。
4. `research/novelty/<task_id>.json` に、最近接先行研究、差分、検索クエリ、判定（`NEW` / `REFORMALIZATION` / `DUPLICATE`）を書く。

**Gate G0.** 判定が `DUPLICATE` なら中止。`REFORMALIZATION` なら、主張を「新規定理」から「ベンチマーク / artifact / 自動化」に切り替える。Geologist と Foreman が署名する。

#### Phase 1: Contract & Blueprint（Geologist + Foreman）

1. `contract.yaml` を書く（§4.5）。
2. `blueprint.md` に補題 DAG を書く（§4.6）。各ノードに `id`、`statement`、`depends_on`、`owner`、`status` を持たせる。
3. 定義（`def` / `abbrev` / `structure`）の SHA-256 を `definitions_frozen` に記録する。
4. `python3 scripts/contract_lint.py research/tasks/<task_id>/contract.yaml` を通す。

**Gate G1.** lint が通り、Geologist / Foreman / Auditor が契約を承認する。定義の変更はバージョン番号を上げ、契約を再承認する。

#### Phase 2: Skeleton & Typecheck（Foreman）

1. `sketches/Skeleton.lean` に、`contract.yaml` の定理文をそのまま書く。証明は `sorry` でよい。
2. `set_option autoImplicit false` を先頭に置く。
3. `lake env lean research/tasks/<task_id>/sketches/Skeleton.lean` で型が通ることを確認する。
4. `#check` で各定理の型を表示し、`audit/axioms.txt` に保存する。

**Gate G2.** すべての契約定理に skeleton があり、型が一致する。`True` / `False` を結論に持つ定理、矛盾した仮定、空の型（`Fin 0` など）だけを量化する定理は reject する。

#### Phase 3: Proof Mining（Miner + Foreman）

1. Miner は `blueprint.md` の葉から順に、1 補題ずつ証明する。1 補題 = 1 コミット = 1 ログ。
2. 各試行の前に、`memory/lemma_index.json` から類似補題 top-k を、`memory/failures.jsonl` から同じエラー分類の過去修正を読む。
3. 3 戦略（direct / induction / decompose）を並列に走らせる。Foreman は「残ゴール数、エラー数、証明長、axiom プロファイル」で候補をランキングする。
4. 失敗したら `logs/failures.jsonl` に `error_class`、`goal_shape`、`attempted_tactics`、`minimal_repro` を書く。
5. 3 ラウンド進捗がなければ Foreman が補題を分割し、Geologist に仕様の再交渉を依頼する。

**Gate G3.** blueprint の全葉が閉じ、`bash scripts/verify.sh` が通る。`sorry` / `admit` / 独自 axiom がゼロ。

#### Phase 4: Adversarial Audit（Auditor）

1. **Axiom audit.** `#print axioms` を全契約定理に対して実行し、`sorryAx` と whitelist 外の axiom を拒否する。whitelist は `propext`、`Classical.choice`、`Quot.sound` など、プロジェクト方針で明示したものだけ。
2. **Vacuity audit.** `audit/vacuity.lean` で、各定理の仮定を満たす具体例を構成し、定理を具体値にインスタンス化して非自明な事実を確認する。
3. **Mutation audit.** `audit/mutants/` に最低 3 個の意味的変異体（境界を 1 ずつずらす、演算子を反転する、飽和を外す、スケールを固定する）を置き、元の定理が反例を持つ（＝ mutant ファイルが Lean で通らない）ことを確認する。
4. **Faithfulness audit.** Lean 定理文を、要求を見ていないモデルに英語へ逆翻訳させ、別の judge が `nl_spec` と一致するか判定する。スコアと差分を `audit/faithfulness.json` に保存する。
5. **Generalization smoke test.** `W = 1, 2, 3`、`t = 0, 1, 2`、`k = 1, 2, 32` などで `#eval` / `native_decide` の具体検査を行う。

**Gate G4.** vacuity が pass、mutant が全 kill（または合意した閾値以上）、faithfulness が閾値以上、axiom が whitelist 内、generalization が pass。1 つでも落ちたら Phase 1（仕様）または Phase 3（証明）に戻す。

#### Phase 5: Integration & Claim（Foreman + Scribe）

1. 証明を `SilicaMine/` の本番モジュールに移し、`SilicaMine.lean` に import を追加する。
2. `scripts/check_axioms.lean` に定理を**自動追記**する（手書きリストをやめる。§4.7 の `lemma_index.py` と generator を使う）。
3. `mine_registry.json` に target、theorem、module、commit SHA、contract hash、audit 結果を追記する。
4. `bash scripts/verify.sh` と `python3 scripts/mine_map.py render` を実行する。
5. `research/tasks/<task_id>/report.md` にメトリクスと学びを書く。

**Gate G5.** CI が green、registry に claim が記録され、report が存在する。ここで初めて README / survey に「mined」と書ける。

#### Phase 6: Retro & Memory（Scribe + Foreman）

1. 成功したタクティク列を `memory/tactics.jsonl` に、失敗パターンを `memory/failures.jsonl` に追記する。
2. 再利用可能な補題を `memory/lemma_index.json` に登録する。
3. `metrics.csv` を更新し、success@k、中央値ラウンド、1 定理あたりコスト、補題再利用率、mutation score、faithfulness score を集計する。
4. タスクを close し、claim を release する。

### 4.5 `contract.yaml` のスキーマと例

```yaml
task_id: rca-toNat-audit
title: "RCA arbitrary-width correctness: contract and audit"
nl_spec: |
  For every width W, inputs a b : BitVec W and carry-in cin : Bool,
  the sum output plus carry-out weighted by 2^W equals
  a.toNat + b.toNat + cin.toNat. This must hold for W = 0 as well.
formal:
  module: SilicaMine.Arithmetic.RippleCarryAdder
  theorem: rca_toNat
  statement: |
    theorem rca_toNat (W : Nat) (a b : BitVec W) (cin : Bool) :
        (rca W a b cin).1.toNat + (rca W a b cin).2.toNat * 2 ^ W =
          a.toNat + b.toNat + cin.toNat
  binders: [W, a, b, cin]
  assumptions: []
  conclusion: "sum + carry * 2^W = a + b + cin"
definitions_frozen:
  - name: rca
    file: SilicaMine/Arithmetic/RippleCarryAdder.lean
    sha256: "<record-at-freeze-time>"
out_of_scope:
  - "signed interpretation of BitVec"
  - "timing / glitch behavior"
acceptance:
  build: true
  no_sorry: true
  no_custom_axiom: true
  axiom_whitelist: [propext, Classical.choice, Quot.sound]
  vacuity_witness: audit/vacuity.lean
  mutants: 3
  faithfulness: ">= 0.8"
  generalization: ["W=0,1,2,3", "cin=false,true"]
budget:
  max_rounds: 12
  max_wall_min: 90
  max_cost_usd: 3
```

**運用ルール.**

- `formal.statement` は `Skeleton.lean` と本番モジュールで**同一文字列**にする（空白差は lint で正規化）。
- `definitions_frozen` の SHA-256 が変わったら、`contract_version` を上げる。
- `acceptance` は Auditor が実行できる形（ファイルパス or コマンド）で書く。
- `budget` は Miner の起動前に Foreman が設定する。

### 4.6 `blueprint.md` の例（補題 DAG）

```markdown
# Blueprint: rca_toNat-audit

## Goal
`rca_toNat` for all `W : Nat`, including `W = 0`.

## DAG
- [ ] T0 `rca_toNat`
  - [x] L1 `rca_zero`            (W = 0 case)
  - [ ] L2 `rca_step`           (W+1 case, depends on L1)
    - [x] L2a `fullAdder_spec`  (1-bit full adder)
    - [ ] L2b `lsb_add_two_tail`(BitVec decomposition)
  - [ ] L3 `rca_eq_add`         (derived form, optional)

## Contracts per lemma
| id | statement | depends_on | owner | status |
|---|---|---|---|---|
| T0 | `rca_toNat` | L1, L2 | Miner-A | mining |
| L1 | `rca_zero` | — | Miner-A | done |
| L2 | `rca_step` | L1, L2a, L2b | Miner-B | mining |
| L2a | `fullAdder_spec` | — | Miner-A | done |
| L2b | `lsb_add_two_tail` | — | Miner-B | mining |

## Stop rules
- No progress for 3 rounds -> Foreman splits the failing lemma.
- Budget exhausted -> escalate to Geologist for spec renegotiation.
- Any definition change -> bump contract_version and re-run G1.
```

### 4.7 すぐ導入できる軽量スクリプト

以下は**提案**であり、次の PR で `scripts/` に追加する。ここでは仕様と最小実装を示す。

#### (a) `scripts/contract_lint.py`

```python
#!/usr/bin/env python3
"""Validate a SilicaMine contract before mining. Zero tolerance for sorry/admit/trivial."""
import json, re, sys
from pathlib import Path
try:
    import yaml
except ImportError:
    sys.exit("pip install pyyaml")

REQUIRED = ["task_id", "title", "nl_spec", "formal",
            "definitions_frozen", "acceptance", "budget"]
FORBIDDEN = [r"\bTrue\b", r"\bFalse\b", r"\bsorry\b", r"\badmit\b", r"\bby\s+trivial\b"]

def main(path: str) -> int:
    c = yaml.safe_load(Path(path).read_text(encoding="utf-8"))
    errs = [f"missing: {k}" for k in REQUIRED if k not in c]
    formal = c.get("formal", {})
    stmt = formal.get("statement", "")
    if formal.get("theorem", "") not in stmt:
        errs.append("formal.theorem is not present in formal.statement")
    for pat in FORBIDDEN:
        if re.search(pat, stmt):
            errs.append(f"forbidden pattern in statement: {pat}")
    if len(c.get("nl_spec", "").strip()) < 40:
        errs.append("nl_spec is too short to be auditable")
    for k in ["build", "no_sorry", "no_custom_axiom", "vacuity_witness",
              "mutants", "faithfulness"]:
        if k not in c.get("acceptance", {}):
            errs.append(f"acceptance.{k} missing")
    print(json.dumps({"ok": not errs, "errors": errs},
                     ensure_ascii=False, indent=2))
    return 0 if not errs else 1

if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
```

#### (b) `audit/vacuity.lean`（タスクごとに Auditor が書く）

```lean
import SilicaMine
open SilicaMine

-- 1) The hypotheses are satisfiable: exhibit one concrete witness.
example : ∃ (W : Nat) (a b : BitVec W) (cin : Bool), True := by
  exact ⟨4, 3, 5, false, trivial⟩

-- 2) The theorem instantiates to a non-trivial concrete fact.
example : (rca 4 3 5 false).1 = 8 := by native_decide

-- 3) The boundary case W = 0 is covered, not skipped.
example : (rca 0 0 0 false).1 = 0 := by native_decide
```

**判定.** `lake env lean audit/vacuity.lean` が通り、かつ `#eval` の結果が期待値と一致すること。仮定が unsatisfiable なら witness が作れず、このファイルは落ちる。

#### (c) `scripts/mutation_check.py`

```python
#!/usr/bin/env python3
"""Run semantic mutants. A mutant is 'killed' when the mutated theorem fails to compile."""
import json, subprocess, sys
from pathlib import Path
try:
    import yaml
except ImportError:
    sys.exit("pip install pyyaml")

def main(contract_path: str) -> int:
    c = yaml.safe_load(Path(contract_path).read_text(encoding="utf-8"))
    task_dir = Path(contract_path).parent
    results = []
    for m in c.get("mutants", []):
        lean_file = task_dir / m["file"]
        r = subprocess.run(["lake", "env", "lean", str(lean_file)],
                           capture_output=True, text=True, timeout=m.get("timeout_s", 120))
        killed = r.returncode != 0
        results.append({"id": m["id"], "killed": killed,
                        "stderr": r.stderr[-400:]})
    total = len(results)
    killed = sum(1 for x in results if x["killed"])
    score = killed / total if total else 0.0
    print(json.dumps({"killed": killed, "total": total, "score": score,
                      "results": results}, ensure_ascii=False, indent=2))
    return 0 if total >= 3 and score >= 0.8 else 1

if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
```

`audit/mutants/*.lean` の例（SkidBuffer の queue 順序を壊す）:

```lean
import SilicaMine
open SilicaMine

-- Mutant: emit the newest beat instead of the oldest.
def badSkidStep ... := ...

-- Attempt the original theorem about the mutant.
-- Expected: this file FAILS to compile (the mutant is killed).
-- If it compiles, the specification is too weak (the mutant survived).
example : ... := by
  native_decide
```

> 実装上の注意: mutant ファイルは `research/` の外・ビルド対象外に置く。`mutation_check.py` は「コンパイルが失敗すること」を期待する。`sorry` を許すと常に成功してしまうので、mutant ファイルでは `set_option autoImplicit false` と `#check` を使い、`sorry` を禁止する lint を併用する。`example` の `...` はタスク固有の定理文に置換する。

#### (d) `scripts/proof_log.py`

```python
#!/usr/bin/env python3
"""Append one structured proof-attempt record."""
import argparse, json, time
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("--task", required=True)
p.add_argument("--agent", required=True)
p.add_argument("--model", default="")
p.add_argument("--round", type=int, default=0)
p.add_argument("--status", required=True,
               choices=["pass", "fail", "timeout", "error", "escalate"])
p.add_argument("--error-class", default="")
p.add_argument("--lemmas", default="")
p.add_argument("--seconds", type=float, default=0.0)
p.add_argument("--cost", type=float, default=0.0)
a = p.parse_args()

rec = {
    "ts": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    **vars(a),
}
out = Path(f"research/tasks/{a.task}/logs/proof_log.jsonl")
out.parent.mkdir(parents=True, exist_ok=True)
with out.open("a", encoding="utf-8") as f:
    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
print(out)
```

#### (e) `scripts/lemma_index.py`

```python
#!/usr/bin/env python3
"""Build a lightweight index of Lean declarations: name, type, file, deps."""
import json, re, sys
from pathlib import Path

DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)

def main(root: str) -> int:
    out = []
    for p in Path(root).rglob("*.lean"):
        text = p.read_text(encoding="utf-8", errors="replace")
        lines = text.splitlines()
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if not m:
                continue
            kind, name = m.groups()
            # capture the declaration up to the first ':=' or ':= by'
            chunk = "\n".join(lines[i:i + 8])
            out.append({"name": name, "kind": kind,
                        "file": str(p), "line": i + 1,
                        "snippet": chunk[:400]})
    index = {"declarations": out, "count": len(out)}
    Path("research/memory/lemma_index.json").write_text(
        json.dumps(index, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"indexed {len(out)} declarations")
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1] if len(sys.argv) > 1 else "SilicaMine"))
```

`--similar "<query>"` を追加するときは、`difflib.SequenceMatcher` か簡易な token Jaccard で上位 k を返す。埋め込みモデルは必須ではない。

#### (f) `scripts/novelty_gate.py`（骨子）

```python
#!/usr/bin/env python3
"""Query arXiv, OpenAlex, Crossref, GitHub and local packages; write a novelty report."""
import json, sys, urllib.parse, urllib.request

def get(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "SilicaMine-novelty-gate"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "replace")

def main(task: str, query: str) -> int:
    q = urllib.parse.quote(query)
    report = {"task": task, "query": query, "sources": {}}
    # 1) arXiv search HTML (abs metadata is the source of truth)
    report["sources"]["arxiv"] = f"https://arxiv.org/search/?query={q}&searchtype=all&size=25"
    # 2) OpenAlex
    report["sources"]["openalex"] = f"https://api.openalex.org/works?search={q}&per-page=10"
    # 3) Crossref
    report["sources"]["crossref"] = f"https://api.crossref.org/works?query.bibliographic={q}&rows=10"
    # 4) GitHub
    report["sources"]["github"] = f"https://api.github.com/search/repositories?q={q}&per_page=10"
    out = f"research/novelty/{task}.json"
    with open(out, "w", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
    print(out)
    return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
```

> 実運用では、各エンドポイントのレスポンスからタイトル・著者・年・DOI・URL を抽出し、`nearest_prior_art` と `delta` を人手または LLM で埋める。**自動判定だけで `NEW` にしない**。OpenAlex / arXiv のレート制限に注意し、結果をキャッシュする。

#### (g) `scripts/verify_v2.sh`

```bash
#!/usr/bin/env bash
set -euo pipefail

TASK="${1:?usage: bash scripts/verify_v2.sh <task-id>}"
ROOT="research/tasks/${TASK}"

echo "[v2 1/6] purity gate"
bash scripts/verify.sh

echo "[v2 2/6] contract lint"
python3 scripts/contract_lint.py "${ROOT}/contract.yaml"

echo "[v2 3/6] typecheck skeleton"
lake env lean "${ROOT}/sketches/Skeleton.lean"

echo "[v2 4/6] vacuity witness"
lake env lean "${ROOT}/audit/vacuity.lean"

echo "[v2 5/6] mutation audit"
python3 scripts/mutation_check.py "${ROOT}/contract.yaml"

echo "[v2 6/6] telemetry summary"
python3 scripts/metrics_report.py "${TASK}"

echo "PASS: ${TASK} is contract-complete and audit-complete."
```

### 4.8 メトリクスとテレメトリ

#### 生ログ（`logs/proof_log.jsonl`）

| フィールド | 型 | 意味 |
|---|---|---|
| `ts` | string | UTC タイムスタンプ |
| `task_id` | string | タスク ID |
| `commit` | string | 試行時の commit SHA |
| `agent` | string | geologist / foreman / miner / auditor |
| `model` | string | モデル ID |
| `round` | int | 試行ラウンド |
| `lemma` | string | 対象補題 |
| `strategy` | string | direct / induction / decompose |
| `status` | string | pass / fail / timeout / error / escalate |
| `error_class` | string | unknown identifier / unsolved goals / type mismatch / timeout / other |
| `wall_s` | float | 実時間（秒） |
| `prompt_tokens` | int | 入力トークン |
| `completion_tokens` | int | 出力トークン |
| `cost_usd` | float | 概算コスト |
| `lemmas_used` | list | 再利用した補題 |
| `proof_length` | int | 証明の行数・トークン数 |
| `axioms` | list | `#print axioms` の結果 |
| `mutation_killed` | int | kill した mutant 数 |
| `mutation_total` | int | mutant 総数 |
| `faithfulness_score` | float | 逆翻訳 + judge のスコア |

#### 集計（`metrics.csv`）

| 指標 | 定義 | 目標 |
|---|---|---|
| `success@k` | k 回以内に補題が閉じる割合 | ベースライン比 +10pt |
| `median_rounds` | 補題あたりの中央値ラウンド | 減少 |
| `cost_per_theorem` | 1 定理あたりの USD | 予算内 |
| `lemma_reuse_rate` | 既存補題を引用した証明の割合 | 30% 以上 |
| `mutation_score` | kill した mutant / 全 mutant | 0.8 以上 |
| `faithfulness_score` | judge の一致率 | 0.8 以上 |
| `axiom_profile` | 定理ごとの axiom 集合 | whitelist 内 |
| `vacuity_pass_rate` | witness が通った定理の割合 | 100% |

### 4.9 Definition of Done（DoD）チェックリスト

- [ ] `contract.yaml` が存在し、`contract_lint.py` が通る。
- [ ] `blueprint.md` の全ノードに owner と status がある。
- [ ] `sketches/Skeleton.lean` の型が契約と一致し、`#check` で確認済み。
- [ ] `bash scripts/verify.sh` が通る（0 error、0 sorry/admit、0 custom axiom）。
- [ ] 全契約定理の `#print axioms` が whitelist 内。
- [ ] `audit/vacuity.lean` が通り、仮定の witness と具体例が存在する。
- [ ] `audit/mutants/` の全 mutant が kill されている（または合意した閾値以上）。
- [ ] `audit/faithfulness.json` のスコアが閾値以上。
- [ ] `W` / `t` / `k` の一般化スモークテストが通る。
- [ ] `logs/proof_log.jsonl` に全試行が記録されている。
- [ ] `mine_registry.json` に commit SHA、contract hash、audit 結果が記録されている。
- [ ] `report.md` にメトリクスと学びがある。
- [ ] `memory/lemma_index.json` に再利用可能な補題が登録されている。

### 4.10 2 週間の導入計画

| 期間 | やること | 成果物 | 成功条件 |
|---|---|---|---|
| Day 1–2 | 3 タスク（`rca_toNat`、`skid_data_integrity`、`approxMul_error_bound`）に契約を追加 | `contract.yaml` × 3、`blueprint.md` × 3 | lint が通る |
| Day 3–5 | vacuity witness と mutant 1 個を各タスクに追加 | `audit/vacuity.lean`、`audit/mutants/` | 既存証明が audit を通過 |
| Day 6–8 | `proof_log.py` と `lemma_index.py` を導入 | `proof_log.jsonl`、`lemma_index.json` | 次の Miner 実行からログが残る |
| Day 9–10 | `novelty_gate.py` を 1 タスクで試運転 | `novelty_report.json` | 最近接先行研究が 3 件以上 |
| Day 11–12 | Auditor ロールを追加し、1 タスクで敵対監査 | `audit/faithfulness.json` | 仕様の弱化を 1 件以上検出 |
| Day 13–14 | `verify_v2.sh` に統合し、5 タスクでベンチマーク | `metrics.csv`、`report.md` | ベースライン値が取れる |

**パイロット 5 タスク（既存資産を使う）.**

1. `rca_toNat`（算術、`∀ W`）
2. `skid_data_integrity`（プロトコル、`∀ t`、`∀ α`）
3. `approxMul_error_bound`（近似乗算器、誤差界）
4. `fp8_e4m3_round_error_bound`（低精度 FP、丸め界）
5. `mx_block_dot_error_bound`（MXFP8、ブロック共有指数）

### 4.11 アンチパターン

1. **「証明が通った = 研究が完了した」.** 契約・監査・テレメトリがない証明は、研究 artifact ではない。
2. **「registry に名前がある = 新規」.** `mine_map.py check` は名前ベースであり、意味ベースではない。
3. **「Miner に丸投げ」.** サブゴール分解と予算管理を Foreman が持つ。
4. **「仕様を Miner に合わせる」.** 定義・定理文の変更は contract version を上げ、G1 を再実行する。
5. **「LLM judge だけを信じる」.** Lean カーネル、`#print axioms`、mutation、vacuity の機械的判定と併用する。
6. **「コストを記録しない」.** 1 定理あたりの USD と時間を測らないと、スケーリングの議論ができない。
7. **「スケッチを本番に混ぜる」.** `research/` はビルド対象外にし、import されていないことを lint で確認する。

---

## 5. 検証済み文献・リポジトリ一覧

> すべて 2026-11-28 にライブ照合。arXiv は abs ページの `citation_title` / `citation_author` / `citation_date` / `citation_comment`、DOI は Crossref / OpenAlex、GitHub は REST API で確認した。会場が確認できないものは「arXiv 年」と記載する。著者は First Author から数名 + `et al.` で略記する。

### 5.1 一般自律研究エージェント（8 件）

- **[G1]** Chris Lu, Cong Lu, Robert Tjarko Lange, Jakob Foerster, Jeff Clune, David Ha. *The AI Scientist: Towards Fully Automated Open-Ended Scientific Discovery.* arXiv 2024. https://arxiv.org/abs/2408.06292
- **[G2]** Yutaro Yamada, Robert Tjarko Lange, Cong Lu, Shengran Hu, Chris Lu, Jakob Foerster, et al. *The AI Scientist-v2: Workshop-Level Automated Scientific Discovery via Agentic Tree Search.* arXiv 2025. https://arxiv.org/abs/2504.08066
- **[G3]** Juraj Gottweis, Wei-Hung Weng, Alexander Daryin, Tao Tu, Petar Sirkovic, Artiom Myaskovsky, et al. *Accelerating scientific discovery with Co-Scientist.* **Nature 655, 487–496 (2026).** DOI: https://doi.org/10.1038/s41586-026-10644-y / arXiv: https://arxiv.org/abs/2502.18864
- **[G4]** Samuel Schmidgall, Yusheng Su, Ze Wang, Ximeng Sun, Jialian Wu, Xiaodong Yu, et al. *Agent Laboratory: Using LLM Agents as Research Assistants.* **Findings of EMNLP 2025.** DOI: https://doi.org/10.18653/v1/2025.findings-emnlp.320 / arXiv: https://arxiv.org/abs/2501.04227
- **[G5]** Jinheon Baek, Sujay Kumar Jauhar, Silviu Cucerzan, Sung Ju Hwang. *ResearchAgent: Iterative Research Idea Generation over Scientific Literature with Large Language Models.* **NAACL 2025.** https://arxiv.org/abs/2404.07738
- **[G6]** Giulio Starace, Oliver Jaffe, Dane Sherburn, James Aung, Jun Shern Chan, Leon Maksin, et al. *PaperBench: Evaluating AI's Ability to Replicate AI Research.* arXiv 2025. https://arxiv.org/abs/2504.01848
- **[G7]** Alexander Novikov, Ngân Vũ, Marvin Eisenberger, Emilien Dupont, Po-Sen Huang, Adam Zsolt Wagner, et al. *AlphaEvolve: A coding agent for scientific and algorithmic discovery.* arXiv 2025. https://arxiv.org/abs/2506.13131
- **[G8]** Bernardino Romera-Paredes, Mohammadamin Barekatain, Alexander Novikov, Matej Balog, M. Pawan Kumar, Emilien Dupont, et al. *Mathematical discoveries from program search with large language models.* **Nature 625, 468–475 (2024).** DOI: https://doi.org/10.1038/s41586-023-06924-6

### 5.2 形式定理証明・HW 検証エージェント（9 件）

- **[F1]** Huajian Xin, Z. Z. Ren, Junxiao Song, Zhihong Shao, Wanjia Zhao, Haocheng Wang, et al. *DeepSeek-Prover-V1.5: Harnessing Proof Assistant Feedback for Reinforcement Learning and Monte-Carlo Tree Search.* **ICLR 2025**（OpenAlex で会場を確認）. https://arxiv.org/abs/2408.08152
- **[F2]** Z. Z. Ren, Zhihong Shao, Junxiao Song, Huajian Xin, Haocheng Wang, Wanjia Zhao, et al. *DeepSeek-Prover-V2: Advancing Formal Mathematical Reasoning via Reinforcement Learning for Subgoal Decomposition.* arXiv 2025. https://arxiv.org/abs/2504.21801
- **[F3]** Yong Lin, Shange Tang, Bohan Lyu, Ziran Yang, Jui-Hui Chung, Haoyu Zhao, et al. *Goedel-Prover-V2: Scaling Formal Theorem Proving with Scaffolded Data Synthesis and Self-Correction.* arXiv 2025. https://arxiv.org/abs/2508.03613
- **[F4]** Haiming Wang, Mert Unsal, Xiaohan Lin, Mantas Baksys, Junqi Liu, Marco Dos Santos, et al. *Kimina-Prover Preview: Towards Large Formal Reasoning Models with Reinforcement Learning.* arXiv 2025. https://arxiv.org/abs/2504.11354
- **[F5]** Ryan Hsiang, William Adkisson, Robert Joseph George, Anima Anandkumar. *LeanDojo-v2: A Comprehensive Library for AI-Assisted Theorem Proving in Lean.* **NeurIPS 2026 Math-AI Workshop**（arXiv comment で確認）. https://arxiv.org/abs/2611.09048
- **[F6]** Tomas Ortega, Simon Park, Ayush Khaitan, Liam Fowl, Alex Kontorovich, Sanjeev Arora. *Do Theorem Provers Need Theorem-Proving Agents? mini-Lean-agent: A Coding-Agent Baseline for Lean.* **NeurIPS 2026 Workshop (6th Workshop on Mathematical Reasoning and AI)**（arXiv comment で確認）. https://arxiv.org/abs/2610.17331
- **[F7]** Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao Xie, Hongce Zhang. *CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification.* arXiv 2026. https://arxiv.org/abs/2607.27259
- **[F8]** Hongqin Lyu, Junxing Dong, Yonghao Wang, Zhiteng Chao, Tiancheng Wang, Huawei Li. *Rtl2lean: Automated RTL-to-Lean Translation with Hierarchical Theorem Generation and Lemma Reuse.* arXiv 2026. https://arxiv.org/abs/2607.16855
- **[F9]** Martin Amster, One An, Holly Baker, Fernanda Graciolli, Simon Henniger, Nada Amin. *claimcheck: Measuring and Improving Specification Faithfulness.* arXiv 2026. https://arxiv.org/abs/2610.17358

### 5.3 GitHub リポジトリ（13 件、star 数は 2026-11-28 時点）

- **[R1]** `SakanaAI/AI-Scientist` — 15,054 stars. https://github.com/SakanaAI/AI-Scientist
- **[R2]** `SakanaAI/AI-Scientist-v2` — 7,564 stars. https://github.com/SakanaAI/AI-Scientist-v2
- **[R3]** `google-deepmind/funsearch` — 1,158 stars. https://github.com/google-deepmind/funsearch
- **[R4]** `google-deepmind/alphaevolve` — 91 stars. https://github.com/google-deepmind/alphaevolve
- **[R5]** `deepseek-ai/DeepSeek-Prover-V1.5` — 599 stars. https://github.com/deepseek-ai/DeepSeek-Prover-V1.5
- **[R6]** `deepseek-ai/DeepSeek-Prover-V2` — 1,330 stars. https://github.com/deepseek-ai/DeepSeek-Prover-V2
- **[R7]** `Goedel-LM/Goedel-Prover-V2` — 200 stars. https://github.com/Goedel-LM/Goedel-Prover-V2
- **[R8]** `MoonshotAI/Kimina-Prover-Preview` — 383 stars. https://github.com/MoonshotAI/Kimina-Prover-Preview
- **[R9]** `lean-dojo/LeanDojo-v2` — 164 stars. https://github.com/lean-dojo/LeanDojo-v2
- **[R10]** `muzafferkal/circuitprover-sv` — 3 stars（CircuitProver の独立実装）. https://github.com/muzafferkal/circuitprover-sv
- **[R11]** `SamuelSchmidgall/AgentLaboratory` — 5,952 stars. https://github.com/SamuelSchmidgall/AgentLaboratory
- **[R12]** `openai/frontier-evals` — 1,348 stars（PaperBench は `project/paperbench/` に存在）. https://github.com/openai/frontier-evals
- **[R13]** `TomasOrtega/mini-lean-agent` — 8 stars. https://github.com/TomasOrtega/mini-lean-agent

### 5.4 クエリログ（代表例）

```text
# arXiv abs（メタデータ照合）
https://arxiv.org/abs/2408.06292   # The AI Scientist
https://arxiv.org/abs/2504.08066   # The AI Scientist-v2
https://arxiv.org/abs/2502.18864   # Co-Scientist
https://arxiv.org/abs/2501.04227   # Agent Laboratory
https://arxiv.org/abs/2404.07738   # ResearchAgent
https://arxiv.org/abs/2504.01848   # PaperBench
https://arxiv.org/abs/2506.13131   # AlphaEvolve
https://arxiv.org/abs/2408.08152   # DeepSeek-Prover-V1.5
https://arxiv.org/abs/2504.21801   # DeepSeek-Prover-V2
https://arxiv.org/abs/2508.03613   # Goedel-Prover-V2
https://arxiv.org/abs/2504.11354   # Kimina-Prover
https://arxiv.org/abs/2611.09048   # LeanDojo-v2
https://arxiv.org/abs/2610.17331   # mini-Lean-agent
https://arxiv.org/abs/2607.27259   # CircuitProver
https://arxiv.org/abs/2607.16855   # Rtl2lean
https://arxiv.org/abs/2610.17358   # claimcheck

# Crossref / OpenAlex（DOI・会場・著者）
https://api.crossref.org/works/10.1038/s41586-023-06924-6   # FunSearch
https://api.crossref.org/works/10.1038/s41586-026-10644-y   # Co-Scientist
https://api.crossref.org/works/10.18653/v1/2025.findings-emnlp.320  # Agent Laboratory
https://api.openalex.org/works?filter=title.search:DeepSeek-Prover-V1.5
https://api.openalex.org/works?filter=title.search:Co-Scientist

# GitHub REST API
https://api.github.com/repos/SakanaAI/AI-Scientist
https://api.github.com/repos/google-deepmind/funsearch
https://api.github.com/repos/lean-dojo/LeanDojo-v2
https://api.github.com/repos/MoonshotAI/Kimina-Prover-Preview
https://api.github.com/repos/openai/frontier-evals
https://api.github.com/search/repositories?q=mini-Lean-agent
```

### 5.5 注意事項

- arXiv API（`export.arxiv.org`）は本環境でタイムアウト / 429 が発生したため、**arXiv abs ページ**の `citation_*` メタデータを主に使用した。これは arXiv 公式の書誌情報であり、API と同等の照合に使える。
- OpenAlex は無料枠の日次予算を共有するため、大量クエリを避けた。DOI 解決は Crossref と併用した。
- 会場名が arXiv comments から確認できない論文は「arXiv 年」と記載した。**推測で CAV/DAC/NeurIPS 等を補わない**方針を徹底した。
- GitHub の star 数は 2026-11-28 時点の値であり、変動する。
- 本稿の SilicaMine 診断と v2 プロトコルは、文献調査に基づく**提案**である。実装・実験による検証は次の PR で行う。
- 検証済み件数は **30 件**（論文 17 件 + リポジトリ 13 件）。本文の `[G1]`–`[G8]`、`[F1]`–`[F9]`、`[R1]`–`[R13]` に対応する。
- **2026-12-06 追加**: `[F10]`–`[F12]` の 3 件を個別実照合した（§5.6）。累計は **33 件**（論文 20 件 + リポジトリ 13 件）。上の 30 件は 2026-11-28 時点の値として維持する。
- **2026-12-07 追加**: `[F13]`–`[F14]` の 2 件を個別実照合した（§5.7）。累計は **35 件**（論文 22 件 + リポジトリ 13 件）。上の 33 件は 2026-12-06 時点の値として維持する。
- **2026-12-11 追加**: `[F15]` の 1 件を個別実照合した（§5.8）。累計は **36 件**（論文 23 件 + リポジトリ 13 件）。上の 35 件は 2026-12-07 時点の値として維持する。新材料は先行研究としてのみ記録し、新規性主張は追加しない。
- **2026-12-17 追加**: `[F16]` VeriTile / `[F17]` Axilicon の 2 件を個別実照合した（§5.11）。累計は **49 件**（論文 33 件 + リポジトリ 16 件）。上の 36 件は 2026-12-11 時点の値として維持する。新材料は先行研究としてのみ記録し、新規性主張は追加しない。
- **2026-12-23 追加**: `[F18]` Refuto / `[F19]` Adder BDD-Lean の 2 件を個別実照合した（§5.12）。累計は **51 件**（論文 35 件 + リポジトリ 16 件）。上の 49 件は 2026-12-17 時点の値として維持する。新材料は先行研究としてのみ記録し、新規性主張は追加しない。
- **2026-12-24 追加**: `[F20]` AFTD / `[F21]` AssertALL の 2 件を個別実照合した（§5.13）。累計は **53 件**（論文 37 件 + リポジトリ 16 件）。上の 51 件は 2026-12-23 時点の値として維持する。新材料は先行研究としてのみ記録し、新規性主張は追加しない。

### 5.6 追加実照合（2026-12-06, issue #61 G0 再確認）

> 以下はすべて **2026-12-06 にライブ API で照合**した。arXiv abs の Title / Authors / Submission history / Comments、および OpenAlex DOI 解決（`api.openalex.org/works/https://doi.org/...`）の title / publication_date / authorships を突き合わせた。記憶ベースの会場・DOI は記入していない。arXiv の DOI は DataCite 発行であり Crossref では 404 となる（既存 `2609.34960` で確認）。したがって Crossref での不在は「未検証」を意味しない。

- **[F10]** Feiming Wang, Daibo Li, Kun Yuan. *ProofLoom: Proof-Obligation-Driven Theory Construction for Autoformalizing Research-Level Stochastic Optimization.* **arXiv:2609.34960 [cs.AI; math.OC]** — submitted 2026-09-28 (v1), **last revised 2026-11-14 (v2)**, 38 pages, 4 figures. DOI: https://doi.org/10.48550/arXiv.2609.34960 / OpenAlex `W7214769641`. https://arxiv.org/abs/2609.34960
- **[F11]** Yang Chen, Qianyi Wang, Ronghui Yang, Zhanhao Li, Yu Cong, Chen Zhang, Hangfan Zhang, Shao Zhang, Shuai Li, Toru Takisaka, Chao Xu, Yi Zhou, Zhihao Tang, Xiao Wang, Bo Zhang, Shuyue Hu (**16 名**). *Turing Agent: Agentic Formal Verification for Mathematical Research.* **arXiv:2611.21299 [cs.AI]** — submitted 2026-11-16. DOI: https://doi.org/10.48550/arXiv.2611.21299 / OpenAlex `W7235295683`. https://arxiv.org/abs/2611.21299
- **[F12]** Yifan Bai, Yantao Li, Jian Yu, Jingwei Liang. *Paper2Lean: Agentic Autoformalization of Mathematical Research Papers at Scale.* **arXiv:2611.26272 [math.OC]** — submitted 2026-11-19. DOI: https://doi.org/10.48550/arXiv.2611.26272 / OpenAlex `W7237052166`. https://arxiv.org/abs/2611.26272

**照合クエリログ（2026-12-06）**

```text
https://arxiv.org/abs/2609.34960                                  # ProofLoom v2, 2026-11-14 v2
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2609.34960
https://arxiv.org/abs/2611.21299                                  # Turing Agent
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2611.21299?select=id,doi,title,publication_date,authorships,primary_location
https://arxiv.org/abs/2611.26272                                  # Paper2Lean
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2611.26272?select=id,doi,title,publication_date,authorships,primary_location
https://api.crossref.org/works/10.48550/arXiv.2609.34960          # 404 (DataCite DOI; 期待どおり)
```

**B 監視項目（分類 B、References 追加なし）**: `2612.03410` Gradus（contract-guided waypoints + persistent Kernel Memory）、`2612.01783` Beyond Equivalence（task-level 検証契約で LLM アーキテクチャ最適化）、`2611.08849` Lea（blueprint / LSP / Loogle / SafeVerify を配線した数学者向け Lean エージェント）。いずれも `docs/paper_radar.md` の既存エントリを参照するのみで、Paper 4 の Related Work には追加しない（主張が重ならないため）。

### 5.7 追加実照合（2026-12-07, issue #64 G0 再確認）

> 以下はすべて **2026-12-07 にライブ API で照合**した。arXiv abs の `citation_title` / `citation_author` / `citation_date` / `citation_comment` / Submission history、および OpenAlex DOI 解決（`api.openalex.org/works/https://doi.org/...`）の `title` / `publication_date` / `authorships` / `ids` を突き合わせた。記憶ベースのタイトル・著者・会場は記入していない。LAIF の機構（referee / adversary / non-vacuity lemma）は abs だけでなく arXiv HTML full text も照合した。

- **[F13]** Sebastian Senge（**1 名**）. *LAIF: Autoresearch for the Rest of Us. A Framework for Open Computational Problems, with its Results of October and November 2026.* **arXiv:2612.01141 [cs.AI]** — submitted **2026-12-01** (v1), 194 pages, 2 figures, results repository `github.com/ssenge/LAIF`. DOI: https://doi.org/10.48550/arXiv.2612.01141 / OpenAlex `W7241646313` (publication_date 2026-12-01). https://arxiv.org/abs/2612.01141
  - 注意: `docs/paper_radar.md` の短縮タイトル "LAIF: Autoresearch for the Rest of Us" は便宜的な略記であり、**正式タイトルは上の通り長い**。会場は確認できず「arXiv 年」と記載する（Zenodo Copy の DOI は参考文献ではなく pre-print の別置きとして OpenAlex に記録される）。
- **[F14]** Wenjie Zhang, Yun Lin, Zining He, Meiqi Wu, Jin Song Dong（**5 名**）. *SpecBridge: Learning Natural-Language Formalization Plans for the Formal Specification Synthesis Task.* **arXiv:2612.01482 [cs.SE]** — submitted **2026-12-01** (v1), **Accepted at NeurIPS 2026**（arXiv comment で確認）, 24 pages, 9 figures, 9 tables. DOI: https://doi.org/10.48550/arXiv.2612.01482 / OpenAlex `W7242315596` (publication_date 2026-12-01; OpenAlex は arXiv preprint ロケーションのみを記録し、会場は comment 由来). https://arxiv.org/abs/2612.01482

**照合クエリログ（2026-12-07）**

```text
https://arxiv.org/abs/2612.01141                                                  # LAIF, abs メタデータ
https://arxiv.org/html/2612.01141v1                                               # LAIF, full text（referee / adversary / non-vacuity の実在確認）
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.01141          # OpenAlex W7241646313
https://arxiv.org/abs/2612.01482                                                  # SpecBridge, abs メタデータ
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.01482          # OpenAlex W7242315596
```

**この G0 での非採用項目**: A2 の 2 件は参考文献に採用したが、`2612.06013` FuzzTLA と `2611.40707` OPAL は B2 の監視のみ（参考文献追加なし）。Cumulative は **35 件**（論文 22 + repo 13）。

### 5.8 追加実照合（2026-12-11, issue #72 G0 再確認）

> 以下はすべて **2026-12-11 にライブ API で照合**した。arXiv abs の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history と、arXiv HTML full text の本文（5 理由の Table 1、3 条件の Prop. 3.3、7 harness checks の Fig. 5）、および OpenAlex DOI 解決（`api.openalex.org/works/https://doi.org/...`）の `title` / `publication_date` / `authorships` / `ids` を突き合わせた。記憶ベースのタイトル・著者・会場は記入していない。Crossref は arXiv DOI（DataCite）を収録しないため 404 となるが、これは未検証を意味しない。

- **[F15]** Yifeng He, Yinzhe Zhao, Hao Chen（**3 名**、UC Davis / Zhejiang University / The University of Hong Kong）. *Diffo: Differential Auditing of Formalizations of Code.* **arXiv:2612.15219 [cs.SE; cs.AI; cs.LO; cs.PL]** — submitted **2026-12-09** (v1). DOI: https://doi.org/10.48550/arXiv.2612.15219 / OpenAlex `W7250232024` (publication_date 2026-12-09). https://arxiv.org/abs/2612.15219
  - 会場は確認できず「arXiv 年」と記載する。abs の Comments に実装 `github.com/pae-labs/Diffo` があるが本 G0 では未監査。**先行研究としてのみ記録し、新規性主張は追加しない**（§2.6）。

**照合クエリログ（2026-12-11）**

```text
https://arxiv.org/abs/2612.15219                                                  # Diffo, abs メタデータ
https://arxiv.org/html/2612.15219v1                                               # Diffo, full text（5 理由 / 3 条件 / 7 harness checks / 数値の実在確認）
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.15219          # OpenAlex W7250232024
https://arxiv.org/abs/2610.17358                                                  # claimcheck, 書誌再確認（既存 [F9]）
```

**この G0 での非採用項目**: マイニング（Stage 3）なし。Diffo は Paper 4 / 7 の Related Work と本サーベイに先行研究として追加するのみ。`2612.14168` LePallas / `2612.14358` closure soundness / `2612.14014` BitExact LLM は既存の 2026-12-11 radar エントリを参照するのみで、本 G0 では再報告しない。Cumulative は **36 件**（論文 23 + repo 13）。


### 5.9 追加実照合（2026-12-13, issue #81 Stage 0）

> 2026-12-13 にライブ API（arXiv abs、OpenAlex、GitHub code search）で実照合。`docs/paper_radar.md` と `docs/novelty_ledger.md` の既知 ID との重複排除済み。**すべて先行研究としてのみ記録し、SilicaMine の新規性には数えない**（issue #81 は Stage 0 で KILL）。

- **DafnyCert** — arXiv:2611.15548, https://arxiv.org/abs/2611.15548 — weakness certificate = 代替実装＋出力が違う witness input、3,570/3,910（91.3%）自動 certified、16.3% label disagreement。VERIFIED。
- **MutDafny** — arXiv:2511.15403（ICSE 2026）, https://arxiv.org/abs/2511.15403 — 40 mutation operators / 794 programs。VERIFIED。
- **SpecMut** — arXiv:2612.16085（ICSE 2027）, https://arxiv.org/abs/2612.16085 — 4,090 NL-spec mutants、adequacy SC/GR。VERIFIED（#76 Stage 1 でも確認）。
- **KyleClouthier/vacuity** — `lean/Vacuity.lean` に定理 `havoc_decides_vacuity`（"mutant は不要、1 クエリで決定"）、Zenodo `10.5281/zenodo.21865170`、OpenAlex `W7202043583`、"Passing Proofs That Prove Nothing… Machine-Checked in Lean 4"（20 theorems / 14 axiom-free / no sorry）。VERIFIED。
- **google-deepmind/code-verification** `BugInjection/` — `bug_injection.py run --record`、生成 `Witness.lean`、`#guard` meta-stage。GitHub code search で VERIFIED（clone／監査は未実施）。
- **strata-org/Strata-Python** `MutantsTest.lean`、**kooshi/hadwiger-nelson** `scripts/vacuity.sh --self-test`（ratchet＋planted negative control）、**resonatehq/** `vacuity.lean`。GitHub code search で VERIFIED（code hit のみ）。
- **Mutation Analysis for Coq** — OpenAlex `W2998975145`（ASE 2019）。OpenAlex メタデータ VERIFIED。

**照合クエリログ（2026-12-13）**

```text
https://arxiv.org/abs/2612.15219                                                  # Diffo（#72 G0 既知、再確認）
https://arxiv.org/abs/2610.17358                                                  # claimcheck（既知）
https://arxiv.org/abs/2612.16085                                                  # SpecMut
https://arxiv.org/abs/2612.01482                                                  # SpecBridge（既知）
https://arxiv.org/abs/2612.01141                                                  # LAIF（既知）
https://arxiv.org/abs/2611.15548                                                  # DafnyCert
http://export.arxiv.org/api/query?search_query=all:"mutation testing"+AND+all:"formal specification"  # 1 hit (2511.15403)
https://api.openalex.org/works?search=mutation%20testing%20Lean%20specification%20vacuity             # count 68
gh search code "vacuity|mutant" --language=Lean --limit=100                       # 各 100 capped
```

**この G0 での非採用項目**: マイニングなし。内部 mutant 生成の機械化は既出（DafnyCert / MutDafny / SpecMut / vacuity / DeepMind bug injection）で、Paper 4 の差別化は「ハードウェア×定量誤差仕様」と「実行可能 G4 監査」に限定する旨を維持。LAIF の "adversary breaks newest theorem" は survey §2.5 の全文記録に依存し本次再取得せず（UNVERIFIED）。Semantic Scholar は key なし、paper-search-pro venv は未使用。Cumulative は **42 件**（論文 29 + repo 13）。

### 5.10 追加実照合（2026-12-13, issue #82 Stage 1）

> 認証付き `gh api search/code`（HTTP 200、Stage 0 の 401 は未認証のため）とライブ API で実照合。**先行研究としてのみ記録し、新規性主張はしない**（issue #82 は Stage 1 で KILL）。

- **Granite** — arXiv:2607.27480（Lau / Erbsen / Chlipala, 2026-07-29）. Rocq＋実 RTL で pipelined RISC with speculation / precise interrupts / I/O の cycle-by-cycle timing が ISA leakage contract の observable のみで決まることを証明。leakage-aware refinement via determinism、constant-time discipline が timing leakage を排除。https://arxiv.org/abs/2607.27480 **VERIFIED**。
- **`emberian/obend`** `lean/Obend/Hardware/PipelinedRisc.lean` — Lean 4 の 5 段パイプライン RISC、forwarding / interlocks、Burch–Dill flushing、**`pipelinedRisc_multiCycle_refines_isa`**、合成可能 RTL の refine 定理。https://github.com/emberian/obend **VERIFIED**。
- **`anditwasso/gift`** `proofs/lean4/Gift/Security/Gift07_SecurityIfcTiniConstantTime.lean` — `Trace := List Event`、`LowEquiv`、`tini_noninterference`、**`constant_time_trace_equiv`**。https://github.com/anditwasso/gift **VERIFIED**。
- その他の Lean 4 non-interference: `facebookresearch/atlas-lean/CSLibExt/Security/Noninterference/*`、`spitters/catcrypt-compiler/.../SpeculativeCTMask.lean`、`deterministicstatemachine/dsm/lean4/DSMNonInterference.lean`。GitHub code search **VERIFIED**（clone 監査は未実施）。
- Kami `10.1145/3110268`、Essence of Bluespec / Kôika `10.1145/3385412.3385965`、SNI `10.1109/CSF.2019.00027`、Spectector `1812.08639`、SNIP `10.1145/3704887`、HW/SW speculation contracts `10.1109/SP40001.2021.00036`、ITree RISC-V `2605.04933`、Vigil `2612.16181`、Fjfj / PLDI 2025 `10.1145/3729331`（正式題名 *Making Concurrent Hardware Verification Sequential*）— すべて Crossref / arXiv / OpenAlex で **VERIFIED**。

**照合クエリログ（2026-12-13）**

```text
gh api search/code 'constant-time AND language:Lean'                     # 200, 996 hits
gh api search/code 'noninterference AND language:Lean'                   # 200, 344 hits
gh api search/code 'pipeline AND refinement AND language:Lean'           # 200, 564 hits
gh api search/code 'constant-time refinement AND language:Lean'          # 200, 45 hits
gh api search/code 'constant-time pipeline observer AND language:Lean'   # 200, 6 hits
https://arxiv.org/abs/2607.27480                                         # Granite
https://arxiv.org/abs/2605.04933                                         # ITree RISC-V
https://doi.org/10.1145/3110268                                          # Kami
https://doi.org/10.1145/3385412.3385965                                  # Essence of Bluespec / Kôika
https://doi.org/10.1145/3729331                                          # Fjfj / PLDI 2025
```

**この G0 での非採用項目**: マイニングなし。gift の `constant_time_trace_equiv` と obend の `pipelinedRisc_multiCycle_refines_isa` が直接 artifact として存在し、Granite が security 結果を所有するため、SilicaMine 側に残るのは既存 `LatencyRefines.obs` への 20 行 bridge のみ（新規性なし・別 issue を作らない）。Cumulative は **47 件**（論文 31 + repo 16）。

### 5.11 追加実照合（2026-12-17, issue #108 G0 再確認）

> 以下はすべて **2026-12-17 にライブ API で照合**した。arXiv abs の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history、OpenAlex DOI 解決（`api.openalex.org/works/https://doi.org/...`）の `title` / `publication_date` / `authorships` / `ids`、および arXiv PDF 全文（HTML は両件 404）を突き合わせた。記憶ベースのタイトル・著者・会場は記入していない。Crossref は arXiv DOI（DataCite）を収録しないため両件 404 となるが、未検証を意味しない。

- **[F16]** Zenan Li, Ziran Yang, Mike He, Zhaoyu Li, Aarti Gupta, Kaiyu Yang（**6 名**）. *VeriTile: Machine-Checked Verification of Triton Kernels with LLM Agents.* **arXiv:2612.23724 [cs.AI]** — submitted **2026-12-15** (v1), 15 pages. DOI: https://doi.org/10.48550/arXiv.2612.23724 / OpenAlex `W7252496021` (publication_date 2026-12-15). https://arxiv.org/abs/2612.23724
  - 会場は確認できず「arXiv 年」と記載する。本文の GitHub URL は `https://github.com/VeriInfra-Lab/VeriTile` だが、本 G0 では clone / 再実行していない。**先行研究としてのみ記録し、新規性主張は追加しない**。
- **[F17]** Bhuvanesh S Kayarabettu（**1 名**、University of Wisconsin–Madison; OpenAlex は Bhuvanesh Sathish Kayarabettu 表記）. *Axilicon: Lean 4 Framework for Multi-Level Hardware Verification.* **arXiv:2612.18767 [cs.AR]** — submitted **2026-12-11** (v1), 8 pages, 6 figures, 3 tables. DOI: https://doi.org/10.48550/arXiv.2612.18767 / OpenAlex `W7251732894` (publication_date 2026-12-11). https://arxiv.org/abs/2612.18767
  - 会場は確認できず「arXiv 年」と記載する。本文に明示的な実装 URL はなく、本 G0 ではコード監査・再現実験をしていない。**先行研究としてのみ記録し、新規性主張は追加しない**。

**照合クエリログ（2026-12-17）**

```text
https://arxiv.org/abs/2612.23724                                                  # VeriTile abs メタデータ
https://arxiv.org/pdf/2612.23724                                                  # VeriTile PDF 全文（HTML は 404）
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.23724          # OpenAlex W7252496021
https://api.crossref.org/works/10.48550/arXiv.2612.23724                          # 404（DataCite DOI）
https://arxiv.org/abs/2612.18767                                                  # Axilicon abs メタデータ
https://arxiv.org/pdf/2612.18767                                                  # Axilicon PDF 全文（HTML は 404）
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.18767          # OpenAlex W7251732894
https://api.crossref.org/works/10.48550/arXiv.2612.18767                          # 404（DataCite DOI）
```

**この G0 での非採用項目**: マイニング（Stage 3）なし。contract.json / blueprint.md は作成しない。VeriTile / Axilicon は先行研究として各論文の Related Work / Non-Claims とサーベイに追加するのみで、Paper 4 の数値（48 tasks / 198 mutants / 50 reviewer-authored / 29 cross-checks / 724,393 assertions）は撤回・変更しない。Cumulative は **49 件**（論文 33 + repo 16）。

### 5.12 追加実照合（2026-12-23 JST, issue #134 G0 再確認）

> 以下はすべて **2026-12-23 JST（2026-12-22 UTC）にライブ API で照合**した。arXiv abs の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments、arXiv HTML 全文と PDF、OpenAlex DOI 解決（`api.openalex.org/works/https://doi.org/...`）の `title` / `publication_date` / `authorships` / `ids` を突き合わせた。記憶ベースのタイトル・著者・会場は記入していない。Crossref は arXiv DOI（DataCite）を収録しないため両件 404 となるが、未検証を意味しない。

- **[F18]** Yifeng He, Xiaoyun Gong, Yinzhe Zhao, Jicheng Wang, Wenbo Chen, Hao Chen（**6 名**）. *Refuto: Testing Formalized Mathematics by Interpretation.* **arXiv:2612.29792 [cs.PL; cs.AI; cs.LO]** — submitted **2026-12-17** (v1, 23:50:55 UTC), 7,225 KB. DOI: https://doi.org/10.48550/arXiv.2612.29792 / OpenAlex `W7253787087` (publication_date 2026-12-17; created 2026-12-21, updated 2026-12-22). https://arxiv.org/abs/2612.29792
  - 会場は確認できず「arXiv 年」と記載する。abs の Comments に `https://github.com/pae-labs/Refuto` があるが、本 G0 では clone / コード監査 / 再実行をしていない。**先行研究としてのみ記録し、新規性主張は追加しない**。
- **[F19]** Luca Müller, Rolf Drechsler（**2 名**）. *Machine-Checked Polynomial Formal Verification: Tighter Adder Bounds with AI-Written Lean Proofs.* **arXiv:2612.30879 [cs.LO; cs.AI; cs.AR]** — submitted **2026-12-18** (v1, 14:42:44 UTC), 6 pages, 1 figure, 1 table. DOI: https://doi.org/10.48550/arXiv.2612.30879 / OpenAlex `W7253820267` (publication_date 2026-12-18; created 2026-12-22, updated 2026-12-22). https://arxiv.org/abs/2612.30879
  - 12/22 radar 時点の OpenAlex 未インデックス（タイトル一致 0.06）は stale。本日の DOI 直接解決と `filter=title.search:Machine-Checked Polynomial Formal Verification` で `W7253820267` を確認した。abs の Comments に Lean proofs `https://github.com/lucamu/pfv-adders-lean` があるが、本 G0 では clone / ビルドしていない。会場は確認できず「arXiv 年」と記載する。**先行研究としてのみ記録し、新規性主張は追加しない**。

**照合クエリログ（2026-12-23 JST）**

```text
https://arxiv.org/abs/2612.29792                                                  # Refuto abs メタデータ
https://arxiv.org/html/2612.29792v1                                               # Refuto HTML 全文
https://arxiv.org/pdf/2612.29792                                                  # Refuto PDF
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.29792          # OpenAlex W7253787087
https://api.openalex.org/works?search=Refuto%20Testing%20Formalized%20Mathematics%20by%20Interpretation&per-page=5
https://api.crossref.org/works/10.48550/arXiv.2612.29792                          # 404（DataCite DOI）
https://arxiv.org/abs/2612.30879                                                  # Adder abs メタデータ
https://arxiv.org/html/2612.30879v1                                               # Adder HTML 全文
https://arxiv.org/pdf/2612.30879                                                  # Adder PDF
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.30879          # OpenAlex W7253820267（recheck: now indexed）
https://api.openalex.org/works?filter=title.search:Machine-Checked%20Polynomial%20Formal%20Verification&per-page=5
https://api.crossref.org/works/10.48550/arXiv.2612.30879                          # 404（DataCite DOI）
```

**この G0 での非採用項目**: マイニング（Stage 3）なし。`contract.json` / `blueprint.md` は作成しない。Refuto / Adder は Paper 4 / Paper 2 の Related Work / Non-Claims / references.bib とサーベイに先行研究として追加するのみで、Paper 4 の数値（60 tasks / 302 logged mutants / 79 reviewer-authored / 41 cross-checks / 853,325 assertions）と Paper 2 の定理・数値は撤回・変更しない。Cumulative は **51 件**（論文 35 + repo 16）。


### 5.13 追加実照合（2026-12-24 JST, issue #141 G0 再確認）

> 以下はすべて **2026-12-24 JST（2026-12-24 UTC）にライブ API で照合**した。arXiv abs の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments、arXiv HTML 全文（AFTD は 200、AssertALL は 404）と PDF、OpenAlex DOI 解決・DOI filter・exact-title filter、DataCite API の title / creators / publisher / created / updated を突き合わせた。Crossref は arXiv DOI（DataCite）を収録しないため両件 404 となるが、未検証を意味しない。

- **[F20]** Xinrun Wang, Chang Yang, Shiji Xing, Runsheng Yu, Bo Li（**5 名**、Singapore Management University / Hong Kong Polytechnic University / Hong Kong University of Science and Technology）. *AFTD: An Open Programme for Auto-Formalizing Theoretical Domains.* **arXiv:2612.25922 [cs.LO; cs.AI]** — submitted **2026-12-16** (v1), 69 pages, 14 figures, 15 tables, preliminary report. DOI: https://doi.org/10.48550/arXiv.2612.25922 / OpenAlex `W7252632365` (publication_date 2026-12-16; created 2026-12-17, updated 2026-12-24; DataCite created 2026-12-17, updated 2026-12-18). https://arxiv.org/abs/2612.25922
  - 会場は確認できず「arXiv 年」と記載する。HTML 冒頭に Code: https://github.com/rainwangphy/aftd、Website: https://rainwangphy.github.io/aftd-platform/ があるが、本 G0 では clone / コード監査 / 再実行をしていない。**先行研究としてのみ記録し、新規性主張は追加しない**。
  - radar の「10,754 定理」「69 open problem」は abs と一致（10,754 は 4 Oct–15 Dec の 73 reading days の受理数）。ただし open problem は論文由来 69 に加えて自問 48 も決着しており、radar は 48 を落としている。ライブラリ総数は 24,113 proved declarations（2026-12-16）、AFTD 由来 11,142 theorems で、10,754 と矛盾しない。
- **[F21]** Yu Zeng, Todd Swanson（**2 名**、Amazon）. *Compositional RTL Verification with Theorem Proving and Model Checking.* **arXiv:2612.32439 [cs.LO; cs.AR]** — submitted **2026-12-19** (v1), 8 pages, **Accepted for presentation at DVCon U.S. 2027**. DOI: https://doi.org/10.48550/arXiv.2612.32439 / OpenAlex `W7253982760` (publication_date 2026-12-19; created 2026-12-23, updated 2026-12-23; DataCite created/updated 2026-12-22). https://arxiv.org/abs/2612.32439
  - arXiv HTML は HTTP 404 のため abs + PDF 全文で確認。abs / PDF に公開コード・artifact URL の記載はない。本 G0 では未 clone / 未取得。**先行研究としてのみ記録し、新規性主張は追加しない**。
  - radar が保留理由にした「OpenAlex タイトル一致 0.44」は現在の DOI 直接解決・DOI filter・exact-title filter（count 1）では再現せず、`W7253982760` は now indexed（created 2026-12-23）。broad title search は 938 hits だが一般語のため非特異。radar / issue の「変異検出 92%（手書き 89%）」「formal core 65%（53%）」は四捨五入として PDF と一致（正確には 91.8% vs 89.3%、65% vs 53%、2,143 faults、182 vs 482 assertions）。bridge theorem は Lean で証明されると本文が述べるが、公開 Lean 定理文・generator 実体はなく、generator は 6,000 vectors で validated only、spec 6 箇所は独立 source なし、signal map 人手、model checker / input assumptions / bounded proof / reset time 0 を信頼し、liveness の model 側証明は in progress。したがって「spec 相対の SVA 網の完全性」であり、外部 faithfulness の証明ではない。

**照合クエリログ（2026-12-24 JST）**

```text
https://arxiv.org/abs/2612.25922
https://arxiv.org/html/2612.25922v1
https://arxiv.org/pdf/2612.25922
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.25922
https://api.openalex.org/works?filter=doi:10.48550/arXiv.2612.25922   # 504 transient; DOI direct/title search で再確認
https://api.openalex.org/works?filter=title.search:AFTD%20Open%20Programme%20Auto-Formalizing%20Theoretical%20Domains&per-page=3
https://api.datacite.org/dois/10.48550/arXiv.2612.25922
https://api.crossref.org/works/10.48550/arXiv.2612.25922              # 404 (DataCite DOI)
https://arxiv.org/abs/2612.32439
https://arxiv.org/html/2612.32439v1                                   # 404
https://arxiv.org/pdf/2612.32439
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.32439
https://api.openalex.org/works?filter=doi:10.48550/arXiv.2612.32439
https://api.openalex.org/works?filter=title.search:Compositional%20RTL%20Verification%20with%20Theorem%20Proving%20and%20Model%20Checking&per-page=3
https://api.datacite.org/dois/10.48550/arXiv.2612.32439
https://api.crossref.org/works/10.48550/arXiv.2612.32439              # 404 (DataCite DOI)
```

**この G0 での非採用項目**: マイニング（Stage 3）なし。`contract.json` / `blueprint.md` は作成しない。AFTD / AssertALL は Paper 4 / Paper 7 の Related Work / Non-Claims / references.bib とサーベイに先行研究として追加するのみで、Paper 4 の数値（60 tasks / 302 logged mutants / 79 reviewer-authored / 41 exact-arithmetic crosschecks / 853,325 assertions）と Paper 7 の定理・数値は撤回・変更しない。Cumulative は **53 件**（論文 37 + repo 16）。
