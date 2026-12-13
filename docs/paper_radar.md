# SilicaMine 論文レーダー（日次スキャン）

**目的**: SilicaMine（Lean 4 による幅非依存・非有界サイクル形式ハードウェア検証、近似演算 MXFP8/FP8、LLM エージェントによる定理証明）に関連する新着論文を**毎日 09:00 JST** に探索し、先行研究・新規性の脅威・手法の参考を早期に検出する。

- 実行: OpenCode automation `SilicaMine paper radar`（cron `0 9 * * *`, `Asia/Tokyo`）
- 出力: このファイルに日付付きで追記 ＋ セッションに要約（最大 10 行、日本語）
- 関連調査: [survey_itp_hardware.md](survey_itp_hardware.md), [survey_llm_fv_and_approx.md](survey_llm_fv_and_approx.md), [survey_research_agents.md](survey_research_agents.md), [novelty_ledger.md](novelty_ledger.md)

---

## 1. 日次スキャン手順（automation 用）

1. **窓**: 前回スキャン日から現在まで（初期値 2026-11-28、既存サーベイ最終調査日）。数日空いた場合は **7 日** まで遡る。
2. **検索クエリ**（取捨選択して構わないが、最低 3 系統をカバー）:
   - `"formal verification" "Lean 4" hardware RTL refinement`
   - `approximate arithmetic FP8 MXFP8 microscaling formal verification error bound`
   - `LLM agent theorem proving hardware verification autoformalization`
   - `SAT LRAT certificate Lean circuit verification`
   - **paper-search-pro（導入済み）**: `PSP_HOME=$HOME/.config/opencode/skills/paper-search-pro`, `PSP_PY=$HOME/.paper-search-pro/venv/bin/python`。日次差分の主経路は `PYTHONPATH=$PSP_HOME $PSP_PY -m scripts.arxiv_helper freshness "<query>" --days 2 --limit 20`（arXiv の T-0〜T-2。キー不要）。補助で `PYTHONPATH=$PSP_HOME $PSP_PY -m scripts.agent_search "<query>" --year-min <year-1> --per-strategy 20 --limit 30`（OpenAlex。キーなしでは 429 が出ることがあるので警告を記録し、失敗時は arXiv search HTML にフォールバック）。
3. **実照合（必須）**: 候補は arXiv abs ページ（タイトル／著者／投稿日／カテゴリ）で確認する。引用しようとする DOI・タイトルは `PYTHONPATH=$PSP_HOME $PSP_PY -m scripts.agent_search --verify-refs refs.json` で OpenAlex → CrossRef → Semantic Scholar の実在照合を通す（`exists: false` は採用しない）。記憶ベースの DOI・会場・著者は絶対に採用しない（`docs/survey_llm_fv_and_approx.md` §1.2 の誤引用監査に従う）。paper-search-pro の関連度スコアは `heuristic_v1` の下限シグナルにすぎず、A/B/C は必ず意味で判断する。
4. **重複排除**: §3 の既知インデックス、および `docs/survey_*.md`, `docs/novelty_ledger.md`, `research/tasks/*/G0_novelty.md` に載っている ID/タイトルは報告しない（新バージョン等で内容が変わった場合のみ「更新」として記載）。
5. **分類**:
   - `A 直接`: SilicaMine の証明対象・新規性主張・エージェント手続きと重なる（要 G0 再確認候補）。
   - `B 隣接`: 手法・ベンチマーク・ツールの参考になるが主張は重ならない。
   - `C 低関連`: キーワード一致のみ。記録は最小限。
6. **書き込み**: §4「日次ログ」の**末尾**に `### YYYY-MM-DD` セクションを追加。各項目は `ID / タイトル / 著者 / 投稿日 / URL / 一行関連性 / 分類 / 推奨アクション`。新着なしなら明示的に「新着なし」と書く。最後に §3 既知インデックスを更新して同じ論文を翌日以降再報告しないようにする。
7. **セッション報告**: 日本語で最大 10 行。A 分類を先頭に、各論文を 1 行、最後にファイルパスと「新着なし」の有無。API 失敗・照合不可の項目は「未検証」と明記して推奨アクションに回さない。

> 注意: このスキャンは参考文献の**監視**のみを行う。論文の主張を SilicaMine の新規性として自動で採用したり、arXiv / Zenodo への投稿・バージョン更新を行ったりしてはならない（contract の publish 禁止条項を守る）。

---

## 2. 初回スキャン（2026-12-06）

既存サーベイ最終更新 2026-11-28 以降を中心に、追加で SilicaMine の中核テーマ（MX スケール誤差、エージェント型形式化）を揉み出した。以下は **arXiv abs ページで 2026-12-06 に実照合済み** の項目。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| A | [2612.05654](https://arxiv.org/abs/2612.05654) | **TensorLean: Formal Verification of Production GPU Kernels** — Wei Qiang, Ganxiang Yang, Yi Rong, Ronghui Gu / 2026-12-03 | PTX 意味論を Lean 4 で形式化し、実浮動小数点 PTX へ **inductive round-off bound inference** で保証を拡張。2,078 kernel instance を検証し 66 件の新規バグを発見。SilicaMine の `Approx*` 誤差界、`MXFP8Systolic` の end-to-end 誤差分解と手法が最も近い。MX ブロック共有指数の扱いはない。 | `MXFP8` / `SaturatingAccum` の G0 先行研究に追加。round-off bound の inductive 推論が既出である点を明記。 |
| A | [2611.37210](https://arxiv.org/abs/2611.37210) | **Composing SAT and Algebraic Certificates in Lean for End-to-End Circuit Verification** — Daniela Kaufmann, Pedro Saccomani / 2026-11-27 | PAC 証明（代数）と LRAT 反駁（SAT）を **単一の Lean 4 定理**に合成し、PAC の公理と入力回路を接続。`BVDecideBridge`（CaDiCaL + LRAT の固定幅リーフ検証）と証明書合成の問題意識が一致。64-bit AOKI 乗算器 192 個を各 7 分以内で認証。 | `BVDecideBridge` の G0 に追加。「証明書の合成」は既出、SilicaMine の差別化は `∀ W` 構造帰納であることを再確認。 |
| A | [2609.34960](https://arxiv.org/abs/2609.34960) | **ProofLoom: Proof-Obligation-Driven Theory Construction for Autoformalizing Research-Level Stochastic Optimization** (v2, 2026-11-14) — Feiming Wang, Daibo Li, Kun Yuan | オープンな proof obligation が定義・補題・証明計画の開発を駆動。signature contract が変更証拠を記録し、**独立 Judge が仮定追加・定理弱化を却下**。Planner–Audit が原本の議論との一致を検査し、`SOptLib` に再利用補題を蓄積。`AGENTS.md` の G1 contract / G4 faithfulness / lemma memory と概念的にほぼ同型。 | 研究エージェント手続きの先行研究として `docs/survey_research_agents.md` と AGENTS.md の比較表に追加。新規性は「汎用数学」ではなく「ハードウェア×定量誤差仕様」にある点を再確認。 |
| A | [2611.21299](https://arxiv.org/abs/2611.21299) | **Turing Agent: Agentic Formal Verification for Mathematical Research** — Yang Chen 他 16 名 / 2026-11-16 | 2 層エージェント（定理形式化＋証明形式化）、構造的証明分解、並列検証、証明経験の蓄積、**selective semantic review**。 Formal TCS Bench で 57–62% faithful formalization、DeepSeek-V4-Pro を使用。SilicaMine の Geologist/Foreman/Miner/Auditor 分離と G4 の独立レビューに対応。 | 同上。モデル系（DeepSeek）まで重なるため「エージェント構成自体」は新規性主張に使わない。 |
| A | [2611.26272](https://arxiv.org/abs/2611.26272) | **Paper2Lean: Agentic Autoformalization of Mathematical Research Papers at Scale** — Yifan Bai, Yantao Li, Jian Yu, Jingwei Liang / 2026-11-19 | 論文を依存 DAG に分解し、ステートメントを凍結してから並列証明。conversation の意味検査・修復ループと監査で「コンパイル成功 ≠ faithful」を指摘。`AGENTS.md` の blueprint DAG／frozen theorem statements／G4 faithfulness と直接対応。 | 同上。frozen contract の先行例として参照。 |
| A | [2601.19026](https://arxiv.org/abs/2601.19026) | **Is Finer Better? The Limits of Microscaling Formats in Large Language Models** — Andrea Fasoli 他 / 2026-01-26 (ICLR 2026) | MX のブロックサイズを小さくすると精度が**逆に悪化**する現象を実験＋理論で解析。原因はせまいテンソル分布と量子化スケールのダイナミックレンジの相互作用。SilicaMine の `MXScaleGap`（step bound は error bound でない／E8M0 誤差が任意 n 倍になり得る）と同じ理論的領域。形式化なし。 | `MXScaleGap` / `MXScale` の G0 先行研究に追加（未載だった）。「E8M0 スケール誤差の限界」は実験・理論ともに既出である点を明記。 |
| B | [2612.03410](https://arxiv.org/abs/2612.03410) | **Gradus: Reaching Hard-to-Hit Functional Coverage Targets via Contract-Guided Waypoints** — Nanbing Li, Yansong Xu, Yun Liang / 2026-12-02 | LLM エージェントが RTL の到達困難なカバレッジを contract 付き waypoint で探索し、検証済み遷移を **persistent Kernel Memory** に蓄積して再利用。局部 BMC とシミュレーションの使い分け。SilicaMine の lemma memory / 反例再利用の参考。 | 監視のみ（カバレッジ閉loop は SilicaMine の対象外）。 |
| B | [2612.01783](https://arxiv.org/abs/2612.01783) | **Beyond Equivalence: Task-Level Verification Unlocks Architectural Optimizations by LLM Agents** — Felix Arnold, Ryan Amaudruz, Renzo Andri, Lukas Cavigelli / 2026-12-01 | cycle 単位の等価性ではなく task 単位の出力正しさへ検証契約を緩め、LLM がアーキテクチャ最適化を行う（area-runtime 最大 82% 改善）。SilicaMine の「サイクル級 vs トランザクション級 refinement」の契約設計と対比可能。 | 監視のみ（RTL 最適化は対象外だが、refinement 契約の議論で引用候補）。 |
| B | [2611.08849](https://arxiv.org/abs/2611.08849) | **Lea: An Agent Backbone for Mathematician-Controlled Formalization in Lean** — Shaswat Patel 他 / 2026-11-06 | blueprint / LSP / Loogle / SafeVerify を配線した Lean エージェント基盤。数学者が証明分解を保持したまま対話的に形式化。SilicaMine の automation＋workflow 運用の参考。 | 監視のみ。 |

**除外（既知として重複排除）**: LeanHardware `2612.05355`、QiMeng-TheoremV `2611.36857`、Golden Ruler `2606.09686`、FloatLib `2609.19352`、Rtl2lean `2607.16855`、CircuitProver `2607.27259`（いずれも repo 内 survey / G0 / references.bib に記載済み）。

---

## 3. 既知論文インデックス（重複排除用）

新しい項目を報告したら、ここに `arXiv ID` を追加する。ID のない場合はタイトルと著者を一行で。

```text
2606.09686  Golden Ruler (numeric format catalog)
2607.16855  Rtl2lean
2607.27259  CircuitProver
2609.19352  FloatLib
2609.34960  ProofLoom (v2 2026-11-14)
2611.08849  Lea
2611.21299  Turing Agent
2611.26272  Paper2Lean
2611.36857  QiMeng-TheoremV
2611.37210  Composing SAT and Algebraic Certificates in Lean
2612.01783  Beyond Equivalence
2612.03410  Gradus
2612.05355  LeanHardware
2612.05654  TensorLean
2601.19026  Is Finer Better?
2612.01141  LAIF (autoresearch framework)
2612.01482  SpecBridge (NL formalization plan)
2612.06013  FuzzTLA / Who Checks the Model Checkers
2611.40707  OPAL (v2 2026-12-01)
2612.05161  InFormal (SystemVerilog FPV)
2612.05746  Arrayset Revisited (ACL2-2026)
2612.04376  Verifier-Guided Repair of TLA+ Specifications
2612.07467  Lean-Blockchain Agentic Coding
2612.04218  Preserving Regularity in Finite-Precision Transformer Approximation
2612.10971  EvoSVA (skill-learning SVA generation)
2612.08845  HierAssert (hierarchical RTL assertion generation)
2612.09760  OAK-Forge (verdict errors in AI-infra agents)
2612.11070  ReFuzzRTL (RL RTL fuzzing)
2612.09384  SiliconCoder (semiconductor code LLM)
2612.12814  AssertLLM-Agent (agentic FPV improvement)
2612.13627  Blaze (portable ML compilation, Lean 4 theorems)
2612.12488  XDOTP16 (packed INT16 dot-product instruction)
2612.12096  Verifiable agentic quantum compiler (NA-MLIR)
2612.15219  Diffo (differential auditing of formalizations)
2612.14168  LePallas (Lean 4 TPU Pallas kernels)
2612.14358  Closure soundness in RTL verification
2612.14014  BitExact LLM (bit-identical BF16 inference)
2612.16181  Vigil (deductive RTL liveness verification)
2612.16515  OptiLean (trusted agentic hardware optimization)
2612.16166  Machine-Checked Proof Companions (QuantLib)
2612.17179  From Coverage to Checking (CheckmateRTL, DATE 2027)
```

---

## 4. 日次ログ

### 2026-12-06（初回）

- arXiv abs で 14 候補を実照合、既知 5 件を除外し **新着 9 件**（A: 6 / B: 3）を記録。
- 最優先: `2612.05654` TensorLean（浮動小数点 round-off の inductive 推論）、`2611.37210`（PAC+LRAT の Lean 合成）、`2609.34960` ProofLoom（contract/Judge/監査/補題メモリ）。
- 既存 G0 に未載だった MX 理論: `2601.19026`（ICLR 2026）。
- 新規性・投稿アクションは発生せず。参考文献の監視のみ。

### 2026-12-07

- 検索: arXiv 4 系統（`formal verification` + Lean / MXFP8 quantization error bound / agent theorem proving Lean / circuit verification LRAT Lean、いずれも告知日順）＋ OpenAlex 2 系統（2026-12-05 以降）。
- **12/6 以降の新投稿は検出されず**（arXiv 検索の先頭は 12/3 投稿の `2612.06013`）。ただし初回スキャンのクエリでは拾えていなかった **12/1–12/3 投稿の取りこぼし 4 件** を、重複排除のうえ記録する。すべて arXiv abs ページで 2026-12-07 に実照合。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| A | [2612.01141](https://arxiv.org/abs/2612.01141) | **LAIF: Autoresearch for the Rest of Us** — Sebastian Senge / 2026-12-01 | エージェントが問題を選び、スクリプト・**エージェント制御外の独立 AI レビュア**・Lean 4 で検証。科学スキル（手続きのパッケージ化）、ワークフローエンジン、計算スケジューラ、文献ゲートを備え、**vacuous statement の監査**と「newest theorem を壊すことだけを目的とする adversary」を明示的に持つ。`AGENTS.md` の G4（vacuity / mutation / 独立レビュー）と workflow 設計の先行例。 | `docs/survey_research_agents.md` の G0 比較に追加。独立レビュー・adversary・vacuity 監査は先行研究として扱い、Paper 4 の差別化はハードウェア×定量誤差仕様に限定。 |
| A | [2612.01482](https://arxiv.org/abs/2612.01482) | **SpecBridge: Learning Natural-Language Formalization Plans for the Formal Specification Synthesis Task** — Wenjie Zhang, Yun Lin, Zining He, Meiqi Wu, Jin Song Dong / 2026-12-01 (NeurIPS 2026) | NL 要件＋固定シグネチャから Lean 仕様を合成。中間表現 NLFP に soundness / coverage / multiplicity obligation のスロットを明示し、検証フィードバックで**正しい出力は受け入れ、 corrupt した出力は拒否**することを Lean 証明で検査。`contract.json` の `nl_spec` と G4 の mutant adequacy に相当。 | G1 contract / G4 mutation の先行例として記録。仕様の「充足可能性」と「過剰制約」の両側検査が既出である点を明記。 |
| B | [2612.06013](https://arxiv.org/abs/2612.06013) | **Who Checks the Model Checkers: Hardened Testing of TLA+ Tools** — Igor Konnov / 2026-12-03 | FuzzTLA が TLC / Apalache を差分・property-based・**mutation**・metamorphic テストで検査し、2026 年 8–12 月に 110 件（誤判定を含む）を発見。frontier AI がモデルチェッカの判定を信じて証明探索を進める危険を指摘。SilicaMine の G4 mutant 監査対象は実装だが、**ツール側の誤判定**という前提注意に直結。 | `novelty_ledger.md` の「MC は safety のみと言わない」注意の補強として参照。証明カーネル（Lean）と外部オラクル（pono/Yosys）の信頼境界を再把握。 |
| B | [2611.40707](https://arxiv.org/abs/2611.40707) | **OPAL: Optimizing Proofs at Library Scale via Metric-Driven Coding Agents** (v2, 2026-12-01; AAAI 2027) — Chengwu Liu 他 11 名 | blueprint の `\lean{}` リンクが最終ターゲット定理を固定し、**ステートメントを保存する実行可能な意味保存チェッカ**を提供。補助コード 81–95% は自由にリファクタ可能。contract がないと受理された改善の約半数が意味検査で落ちる。AGENTS.md の frozen theorem signatures / G4 faithfulness の先行例。 | 監視のみ。frozen contract の設計根拠として参照可。 |

- API 状況: OpenAlex `fulltext.search` は該当しない文献（羊膜・看護文献など）を多数返すため候補抽出のみに利用し、採用はすべて arXiv abs で照合。arXiv API は 429 回避のため未使用（abs / search HTML を使用）。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。

### 2026-12-08

- 検索: arXiv 4 系統（前日と同じ `formal verification` + Lean / hardware verification / theorem proving agent Lean / quantization error bound、いずれも告知日順）＋ websearch 1 系統。新着の先頭は 12/4 投稿の `2612.07467`。
- **前回スキャン以降の新投稿 1 件**（`2612.07467`）に加え、**12/2–12/3 投稿の取りこぼし 4 件** を重複排除のうえ記録。すべて arXiv abs ページで 2026-12-08 に実照合。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| A | [2612.05161](https://arxiv.org/abs/2612.05161) | **InFormal: An Open-Source Formal Verifier for SystemVerilog** — Mayur Kubavat / 2026-12-03 | SystemVerilog/SVA → word-level Btor2 のオープン FPV。未モデル構文を推測せず拒否し、**proven / cex / vacuous / not modeled の 4 状態契約**を明示。前処理とビットレベル求解を TCB 外に置き、SAFE/UNSAFE 判定を未前処理モデルの fresh encoding で再検査。矛盾仮定・到達不能 antecedent もスクリーニング。SilicaMine の G4 vacuity 監査・RTL リンク・TCB 境界と直接重なる。 | RTL リンクと G4 の先行研究として `docs/survey_itp_hardware.md` に追加。「vacuous 判定の明示分離」と「判定の再エンコーディング再検査」は既出として扱う。 |
| B | [2612.05746](https://arxiv.org/abs/2612.05746) | **Arrayset Revisited** — David Hardin (Collins Aerospace) / 2026-12-03 (ACL2-2026, EPTCS 459) | 任意サイズの背配列を持つ multiset データ構造の完全な機能正しさを ACL2 で証明し、Verus（SMT）と比較。ハードウェア実装向け RAR（Restricted Algorithmic Rust）＋検証済み機能を HW/SW へ割り当てるハイブリッド運用。SilicaMine の幅非依存データ構造・再利用補題ライブラリと問題意識が近い。 | 監視のみ。`SyncFifo` / キュー系の先行研究として参照可。 |
| B | [2612.04376](https://arxiv.org/abs/2612.04376) | **Verifier-Guided Repair of LLM-Generated TLA+ Specifications: A Skill-Mediated Agentic Loop for NASA DDMR-26** — Tianxiang Lu / 2026-11-25 (ETECOM 2026) | TLC の診断＋再利用可能な repair skill で生成仕様を 1 回だけ修復。生成された TLC 設定が **88 件中 87 件で符号化済み不変条件を省略**しており、executable pass と property pass が大きく乖離（88/100 vs 75/100）。SilicaMine の G3 retry と G4 vacuity 対策（「通った」の意味を疑う）に直結する警告例。 | 監視のみ。G4 の「合格の定義」を仕様側にも適用する根拠として参照。 |
| B | [2612.07467](https://arxiv.org/abs/2612.07467) | **Lean-Blockchain Agentic Coding: Certifying Existing Python in Lean 4** — Leo Brunswic, Jinhua Wang, Prajakt Tagalpallewar, Biswa Sengupta / 2026-12-04 | 各バージョンを Lean カーネルが受け入れる「ブロック」として扱い、変更部分の証明だけを添えて再認証を局所化。PySem に対する連鎖したインタプリタの意味等価を証明し、41 ラウンドで 29 倍高速化。SilicaMine の compositional refinement／証明再利用と発想が近いが対象は Python。 | 監視のみ。証明の局部再認証の先行例として記録。 |
| B | [2612.04218](https://arxiv.org/abs/2612.04218) | **Preserving Regularity in Finite-Precision Transformer Approximation** — Yuling Jiao, Huazhen Lin, Yuchen Luo, Wei Shao, Jerry Zhijian Yang / 2026-12-02 | 固定小数点ビット幅を共有する Transformer で一様誤差 ε と記憶量 $O(\varepsilon^{-D/\lambda})$ の最適性を解析。量子化が正則性を劣化させ得ることを定式化。SilicaMine の量子化誤差界・丸め向きの話題と理論的に隣接（形式化なし）。 | 監視のみ。`UniformQuant` / `ApproxMul` の定量比較候補として記録。 |

- API 状況: OpenAlex は前日同様ノイズが多いため今回は未使用。arXiv search（HTML）と abs ページで全候補を照合し、照合失敗なし。arXiv API は 429 回避のため未使用。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。

### 2026-12-09

- 検索: arXiv 4 系統（前日と同じ `formal verification` + Lean / hardware verification / theorem proving agent Lean / quantization error bound、いずれも告知日順）。新着の先頭は 12/7 投稿の `2612.11070` / `2612.10971`。
- **前回スキャン以降の新投稿 5 件**（A なし、B 4 / C 1）を記録。すべて arXiv abs ページで 2026-12-09 に実照合。加えて既知 2 件の新バージョンを確認した。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| B | [2612.10971](https://arxiv.org/abs/2612.10971) | **EvoSVA: Evolutionary SVA Generation via Skill Learning from Verification Trajectories** — Wenbin Che, Hongce Zhang / 2026-12-07 | 検証義務への分解、候補アサーションの進化的生成、構文・形式検証・カバレッジによる評価、成功／失敗／非昇格の軌跡を**再利用可能スキルへ蒸留**。既存手法が「構文的に正しく証明できるが vacuous」アサーションを生む問題を明示的にターゲット。SilicaMine の G4 vacuity と failure memory の先行例。 | 監視のみ。SVA 生成は既に飽和しているというサーベイ評価を維持しつつ、vacuity 対策とスキル再利用の先行例として参照。 |
| B | [2612.08845](https://arxiv.org/abs/2612.08845) | **HierAssert: Bridging Specifications and RTL Implementations through Hierarchical Constraint Construction for RTL Assertion Generation** — Yonghao Wang, Sing Sen Ye, Long Fung Lok, Hongqin Lyu, Evangeline F. Y. Young / 2026-12-05 | 仕様を機能責任と詳細制約へ階層分解し、**SAT ベースの contract composition** と反例駆動洗練で制約ギャップを検出。mutation ベースの誤 detection 率も評価軸に含む。G1 contract／G4 mutation と発想が近いが対象は SVA 生成。 | 監視のみ。contract 合成＋反例洗練の先行例として参照。 |
| B | [2612.09760](https://arxiv.org/abs/2612.09760) | **OAK-Forge: Measuring and Mitigating Verdict Errors in AI-Infrastructure Agents** — Zhenming Liu 他 6 名 / 2026-12-06 | エージェントの判定誤差を noise/selection・adaptive reuse・in-process tampering に分解し、**contract-frozen harness**、同ジョブ交互ペアリング、held-out ゲート、完全オフライン再生で緩和。量子化判断 644 件の再現実験で選択分割の楽観バイアスと不正提出の受け入れを定量。外部オラクルの判定を信じる SilicaMine の G4 にも通じる。 | 監視のみ。ベンチマーク／オラクルの「判定の信頼性」監査の参考として記録。 |
| B | [2612.11070](https://arxiv.org/abs/2612.11070) | **ReFuzzRTL: Fuzzing RISC-V RTL with Reinforcement Learning and Mined Assertions** — Mohammad Reza Heidari Iman, Oscar Francisco Lopez Carrasco, Giorgio Di Natale / 2026-12-07 | Multi-Armed Bandit による刺激生成と、**マイニングされたアサーションの信頼性をラベル付けしてフィルタ**する手続き。形式的証明ではなくシミュレーションベースだが、アサーションの選択は G4 の vacuity／mutant adequacy と問題意識が近い。 | 監視のみ。 |
| C | [2612.09384](https://arxiv.org/abs/2612.09384) | **SiliconCoder: Learning to Code Professionally across the Semiconductor Design Flow** — Hongcheng Gao 他 9 名 / 2026-12-06 | 半導体向け 27B code LLM。自動検証可能なコーディング課題で学習するが、形式検証や証明は対象外。 | 記録のみ。 |

**既知項目の更新（arXiv abs で確認）**:
- `2612.05161` InFormal **v2**（2026-12-06）: 計測を c6a4235 / 9912654c に統一し、945 properties 中 837 判定、167 designs 中 163 読み込み、SymbiYosys と 467/467 一致。4 状態契約・TCB 外再検査の主張は不変。
- `2612.04376` TLA+ repair **v2**（2026-12-06）: 出版情報（ETECOM 2026, DOI `10.1109/ETECOM71863.2026.11811287`）を追加。実験数値と「87/88 で不変条件が省略されていた」指摘は不変。

- API 状況: OpenAlex はノイズ多めのため未使用。arXiv search（HTML）と abs ページで全候補を照合し、照合失敗なし。arXiv API は 429 回避のため未使用。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。

### 2026-12-10

- 検索: arXiv 4 系統（前日と同じ `formal verification` + Lean / hardware verification / theorem proving agent Lean / quantization error bound、いずれも告知日順）。新着の先頭は 12/8 投稿の `2612.13627` / `2612.12814` / `2612.12488`。
- **前回スキャン以降の新投稿 4 件**（A なし、B 3 / C 1）を記録。すべて arXiv abs ページで 2026-12-10 に実照合。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| B | [2612.12814](https://arxiv.org/abs/2612.12814) | **AssertLLM-Agent: From LLM-based Assertion Generation to Agentic Verification Improvement** — Wenji Fang, Yuchao Wu, Zhiyuan Yan, Mengming Li, Min Li, Shang Liu, Junxian He, Fengbin Tu, Hongce Zhang, Zhiyao Xie / 2026-12-08 | AssertLLM のジャーナル拡張。testplan 生成→SVA 合成→FPV・カバレッジ・**mutation testing** による洗練を反復し、成功軌跡を再利用スキルへ蒸留。20 仕様で pre-RTL 84% FPV / 88% COI、post-RTL 100% FPV / **92% mutation kill rate**。SilicaMine の G4 mutant adequacy と lemma/failure memory の先行例。 | 監視のみ。SVA 生成は飽和領域だが、mutation を feedback に使う点とスキル再利用は G4 設計の比較対象として参照。 |
| B | [2612.13627](https://arxiv.org/abs/2612.13627) | **Blaze: Portable ML Compilation From Plain Loops for Humans and Agents** — Manjeet Singh / 2026-12-08 | 型付きループ言語＋宣言的スケジュール＋MLIR、6 バックエンド。23 フォーマットの量子化レジストリを持ち、**22 個の hash-anchored Lean 4 コンパイラ定理**・Z3 チェック・float64 shadow run の 4 段検証を備える。TensorLean と同じ「Lean 4＋量子化＋実行検証」の領域だが、証明対象はコンパイラ。 | 監視のみ。`MXFP8` / `BVDecideBridge` の外部ツール比較候補として記録。 |
| B | [2612.12488](https://arxiv.org/abs/2612.12488) | **XDOTP16: A Packed-INT16 Dot-Product Custom Instruction for a Five-Stage RISC-V Pipeline on a Zynq UltraScale+ FPGA** — Yu-Chen Chao, Chi-Chia Tseng, How-Rern Lin / 2026-12-08 | 2 つの signed INT16 ペアのドット積を 1 命令で実行し、5 段パイプラインへ統合。AXI4-Lite IP としてパッケージング。検証は独立 Python ISA モデル・12 directed testbench・riscv-arch-test・**mutation testing**・ボード上のサイクル単位トレース比較。SilicaMine のドット積 IP と AXI4-Lite リンク、独立モデルでの crosscheck に近い。 | 監視のみ。ドット積命令の機能等価・IP 統合の比較例として参照（形式証明なし）。 |
| C | [2612.12096](https://arxiv.org/abs/2612.12096) | **A Verifiable Agentic Shuttling-Based Quantum Compiler for Reconfigurable Atom Arrays with Neutral-Atom MLIR** — Khushbo Qayyum, Abhoy Kole, Muhammad Hassan, Rolf Drechsler / 2026-12-07 | LLM エージェントが原子的配置・移動・ゲートスケジュールを生成し、**deterministic verifier** が依存関係とハードウェア制約を検査して違反を再合成に戻す。G3 の verifier-feedback ループと同型だが対象は量子コンパイラ。 | 記録のみ。 |

**既知項目の更新（arXiv abs / HTML v2 で実照合）**:
- `2612.05355` **LeanHardware v2**（v1 12/03、v2 12/04）: 著者 14 名（Wenji Fang と Ziyi Yang が equal contribution、HKUST / HKUST-GZ / Microsoft Research）。329 設計で機能正解 98/98/94/91\%（VerilogEval / RTLLM / CVDP / ChipBench）、unbounded refinement 79.0\%（cycle）/92.1\%（transaction）。§3 の既知インデックス登録済みのため「新着」としては再報告しない。Paper 7 は Related Work に引用済み（bib の URL を v1 → v2 に更新し、4 点の境界を明記）；Paper 4 の Related Work にも「認証は $R \sqsubseteq S$ であって $S$ の正しさではない」という観点で追加。差別化 4 点: (i) 外部実 RTL と再利用可能 `∀ W` / `∀ N` ライブラリ、(ii) 定量サイクルコスト・WCET・定数シフト不可能性、(iii) 4-state / X-optimism と幅汎用 stateful X 検出、(iv) 事後の仕様監査（G4）。Strong LLM では仕様明確化が主で証明は certification という自らの結論は、Paper 4 の監査主張と補完関係にある。

- API 状況: OpenAlex はノイズ多めのため未使用。arXiv search（HTML）と abs ページで全候補を照合し、照合失敗なし。arXiv API は 429 回避のため未使用。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。

### 2026-12-11

- 検索: arXiv 4 系統（前日と同じ `formal verification` + Lean / hardware verification / theorem proving agent Lean / quantization error bound、いずれも告知日順）。新着の先頭は 12/9 投稿の `2612.15219` / `2612.14358`、12/8 投稿の `2612.14168`。
- **前回スキャン以降の新投稿 4 件**（A 2 / B 2）を記録。すべて arXiv abs ページで 2026-12-11 に実照合。前日追記済みの LeanHardware v2 は既知として再報告しない。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| A | [2612.15219](https://arxiv.org/abs/2612.15219) | **Diffo: Differential Auditing of Formalizations of Code** — Yifeng He, Yinzhe Zhao, Hao Chen / 2026-12-09 | 「Lean で検証済み」が元プログラムの正しさを意味しないという **transfer problem** を定式化。定理がモデルと元の不一致を排除する 3 条件と、証明と不一致が共存する 5 つの網羅的・最小理由を Lean で机械化。279 公開 Lean リポジトリのうち原文と実行可能モデルを共通入力で走らせていたのは 20 件（7.2%）のみ。Diffo は各実行可能 Lean 定義を対応物とペアにし、property-based differential testing で 34 モデル中 19 リポジトリの 148 件の誤りを検出。SilicaMine の G4 faithfulness／RTL↔Lean crosscheck／vacuity の核心に直撃。 | **最優先で G0 再確認**: 「Lean カーネルが受け入れた定理」と「RTL の正しさ」の移送を明示的に契約化する根拠として参照。既存の crosscheck スクリプトがモデルの意味を保っているか監査対象に含める。 |
| A | [2612.14168](https://arxiv.org/abs/2612.14168) | **LePallas: Lean-Assisted Formal Verification of TPU Pallas Kernels** — Tianle Liu, Zeyu Wang, Sihan Liu, Yiheng Duan, Chuan He, Liang Liu / 2026-12-09 | Mosaic MLIR を直接対象に、TPU grid / VMEM / 非同期 DMA の Lean 4 実行モデルでタイリング・オンチップメモリ規則・DMA race-free を証明。機能等価はカーネルと JAX 参照を**2 つの独立な翻訳器**で共通 Lean 値モデルへ写し、機能的・数値的に一致することを証明。202 カーネル中 138 認証、64 未認証中 26 件の違反を確認。TensorLean に続く「実カーネル×Lean 4×数値」の先行例。 | `MXFP8Systolic` / `SystolicArray` の G0 に追加。独立翻訳器による crosscheck と DMA/格子ルールの証明は既出として扱い、SilicaMine の差別化は MX ブロック共有指数と連続サイクル誤差に絞る。 |
| B | [2612.14358](https://arxiv.org/abs/2612.14358) | **What Does 100% Functional Coverage Guarantee? Measuring and Achieving Closure Soundness in RTL Verification** — Veni Mohan / 2026-12-09 | 「100% カバレッジ」がどのバグを検出保証するかを **closure soundness**（各 mutants を脱落させる revealing bin の割合）として定式化。2QBF robust-kill cube の kill-region partitioning で 92.3–100% を達成する一方、単純な 1D covergroup は `axi_addr` 系の未知 mutants を 1 つも保証しない。G4 mutant adequacy の「何をもって十分とするか」に直結。 | 監視のみ。mutant を「 kill された数」ではなく「どのクラスが kill されないか」で分類する根拠として参照。 |
| B | [2612.14014](https://arxiv.org/abs/2612.14014) | **BitExact LLM: Cross-Hardware Bit-Identical BF16 Inference with Cryptographic Execution Receipts** — Yu Mao / 2026-12-08 | BF16 重みを 3 本の signed INT8 limb＋sparse residual へビット単位分解し、オーバーフロー検査付き固定小数で演算。H100 Triton / cuBLAS / x86 CPU 間で 0-bit の logit・token 差を達成し、暗号学的 receipt を発行。形式証明はないが、ビット単位の再現性と独立検証レイヤは SilicaMine の crosscheck 思想と近い。 | 監視のみ。量子化誤差とは無関係（こちらは厳密再現）である点を明記したうえで参照。 |

- API 状況: OpenAlex はノイズ多めのため未使用。arXiv search（HTML）と abs ページで全候補を照合し、照合失敗なし。arXiv API は 429 回避のため未使用。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。
- **G0 再確認（issue #72）**: A `2612.15219` Diffo をトリアージし、API 裏取り済みの先行研究表・5 理由・crosscheck 監査（22 本、SHA+census は 5 本）・判定（既知先行研究として記録 / マイニングなし）を `research/tasks/diffo-transfer-g0/G0_novelty.md` に記録。ここでは上記 4 件を重複記載しない。
- **訂正（2026-12-12 再照合）**: `2612.17179` From Coverage to Checking（CheckmateRTL）は OpenAlex `W7250368044` に **INDEXED** となり、従前の `exists: false`（未インデックス）マーカーは stale。上表 4 件の重複記載なし・検索手順の変更なし。

### 2026-12-12

- **paper-search-pro 初回運用**: `arxiv_helper freshness --days 2` を 4 系統実行したが、2 系統は `export.arxiv.org` の ReadTimeout、残り 2 系統も空配列を返し、**主経路は失敗**。プロンプトの指示どおり arXiv search HTML + abs ページにフォールバックした。OpenAlex 補助（`agent_search`, `--year-min 2026`）は exit 0 だが 429 警告あり。
- **新着 3 件**（A 2 / B 1）を記録。いずれも arXiv abs で実照合し、`--verify-refs` でタイトル一致 1.00（OpenAlex）を確認。arXiv DOI（DataCite 発行）は OpenAlex の DOI 解決ではヒットしない点に注意（タイトルで存在確認済み）。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| A | [2612.16181](https://arxiv.org/abs/2612.16181) | **Vigil: Scalable Deductive Liveness Verification for RTL** — Jingyu Ke, Boxuan Liang, Jingyang Li, Guoqiang Li / 2026-12-10 | 完全 LTL の健全な証明計算（certificate calculus）に基づく RTL liveness 検証器。過去演算を決定論的 Boolean history に符号化して memoryless reactivity 正規形へ書き換え、SCC を bit-vector ranking function と単ステップ word-level SMT で排除。LLM 駆動の反例誘導ループで証明書を生成・洗練。340 SystemVerilog liveness ベンチ（OpenTitan / CVA6 / PULP 含む）で 338/340 解決、マルチモジュール 99/101。SilicaMine の #56 liveness／arbiter と、novelty ledger の「MC は safety のみと言わない」注意に直撃。 | **G0 再確認候補**: `arbiter-liveness` の先行研究に追加。ranking function＋単ステップ SMT による非有界 liveness 証明は既出として扱い、SilicaMine の差別化は外部 RTL pin と明示的 fairness 前提に絞る。 |
| A | [2612.16515](https://arxiv.org/abs/2612.16515) | **OptiLean: Trusted and Scalable Agentic Hardware Optimization under Formal Specifications** — Felix Arnold, Giulio Girelli, Ryan Amaudruz, Renzo Andri, Lukas Cavigelli / 2026-12-10 | LLM エージェントが実装と Lean 証明を提案し、**信頼された検証ゲート**が設計を Lean へ翻訳して固定仕様に対して証明を検査、検証済み候補だけを受理。構造的証明用の関数コンビネータと**階層的 contract 合成**を導入。compute-array ケーススタディで面積・完了時間を改善しつつ、機能と最悪完了時間の上限を形式検証。G1 contract／G4 gate／定量サイクルコストの主張と直接重なる。 | **G0 再確認候補**: `deadline-policy` / 契約設計の先行研究に追加。frozen spec＋信頼ゲート＋階層 contract＋WCET 界は既出として扱う。 |
| B | [2612.16166](https://arxiv.org/abs/2612.16166) | **Machine-Checked Proof Companions for a Quant Library: What Derived Limits Disclose, and What They Cost** — Ye Yang / 2026-12-10 | QuantLib の変更に、名前付き仮定の下で値・極限・境界を述べる **Lean の proof companion** を添付する実践。9 件中 8 件に companion。コードより後に定理を書くため「guide ではなく companion」と位置づけ、証明できないこと（浮動小数点挙動・early return・入力検証）を明示。mutation-harness 収量を項目別に報告。Diffo と同系統だが対象は金融ライブラリ。 | 監視のみ。G4 の「証明範囲の開示」と mutation adequacy の比較例として Diffo と併せて参照。 |

- **未検証（採用せず）**: `2612.17179` From Coverage to Checking（CheckmateRTL, 12/10, DATE 2027）は arXiv abs では実照合できたが、`--verify-refs` が `exists: false`（OpenAlex 未インデックス、token overlap 0.06）のため §3 には登録しない。インデックスされる次回以降に再評価する。
- API 状況: paper-search-pro / arXiv API はタイムアウト・空結果（4/4 失敗）。OpenAlex は 429 警告あり（3 件はタイトル照合で成功）。フォールバックの arXiv HTML/abs で全採用候補を照合。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。

### 2026-12-13

- **新着なし**（日曜のため arXiv の発表がなく、4 系統の先頭は 12/10 投稿の `2612.17179` / `2612.16515` / `2612.16181` で前日と同一）。ただし前日「未検証」として保留した 1 件が `--verify-refs` で `verified` に変わったため、本日採用する。
- paper-search-pro の `arxiv_helper freshness --days 2` は再び 4/4 空結果（3 件 ReadTimeout、1 件 silently empty）。フォールバックの arXiv HTML で全 4 系統を照合。

| 分類 | arXiv | タイトル / 著者 / 投稿日 | SilicaMine との関係 | 推奨アクション |
| --- | --- | --- | --- | --- |
| B | [2612.17179](https://arxiv.org/abs/2612.17179) | **From Coverage to Checking: A Post-Training Recipe for SystemVerilog Testbench Stimulus and Checking** — Cristian Gutierrez-Gomez, Arnau Ayguade, Bernat Homs, Emanuele Parisi, Razine Moundir Ghorab, Gokcen Kestor, Miquel Moreto, Dario Garcia-Gasulla / 2026-12-10 (DATE 2027) | ネットリストレベルの**隠れた変異体集団**を程序生成し、構文・刺激・checking の 6 種類の検証可能報酬で RLVR を行う SystemVerilog テストベンチ生成レシピ（CheckmateRTL）。27B モデルが CVDP で frontier を上回り、機能 checking で最大の改善。G4 の mutation adequacy と「テストが正しく mutant を kill しているか」の問題意識が近いが、形式的証明ではなくシミュレーション。 | 監視のみ。12/12 に arXiv abs で実照合済み。本日 `--verify-refs` が DOI 解決で `exists: true` に反転したため §3 に登録。mutant 生成と checking の報酬設計の比較例として参照。 |

- `--verify-refs`: **verified 1 / not_found 0**（`10.48550/arXiv.2612.17179` が OpenAlex で DOI 解決）。保留が解けたため重複カウントせず、新規 0 件として扱う。
- API 状況: paper-search-pro arXiv freshness 4/4 失敗（ReadTimeout / 空）。OpenAlex 補助なし（新着なしのため不要）。フォールバックの arXiv HTML で確認。
- 新規性の自動採用・論文投稿・commit / push は行わず。参考文献の監視のみ。
