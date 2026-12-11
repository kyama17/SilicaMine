# G0 再確認 — 論文レーダー 2026-12-11 A1 (issue #72): Diffo / transfer problem

- 日付: **2026-12-11**
- 対象: `docs/paper_radar.md` の 2026-12-11 追記 A `2612.15219`、および issue #72 の本文（Stage 1 survey comment は `gh issue view 72 --comments` で空配列を確認）。
- 作業域: `main` 上のドキュメントのみ。**Stage 3 マイニングなし**、contract.json / blueprint.md 不要、Lean 証明・定理数・ラベル・issue・PR・公開操作・arXiv/Zenodo 版は一切変更しない。`docs/novelty_ledger.md` は controller 所有のため触らない。
- 判定: **既知先行研究としての記録 / REFORMALIZATION のみ。DUPLICATE ではない（SilicaMine のタスクを否定するためではない）。新規性主張は追加しない。**

## 1. ライブ API 照合ログ（2026-12-11）

| URL | 目的 | 状態 |
| --- | --- | --- |
| `https://arxiv.org/abs/2612.15219` | Diffo の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Code | **VERIFIED** |
| `https://arxiv.org/html/2612.15219v1` | 5 理由（Table 1）、3 条件（Prop. 3.3）、7 harness checks（Fig. 5）、数値の本文確認 | **VERIFIED** |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.15219` | OpenAlex `W7250232024`、publication_date 2026-12-09、著者 3 名、DOI `10.48550/arXiv.2612.15219` | **VERIFIED** |
| `https://arxiv.org/abs/2610.17358` | claimcheck の書誌（Amster ら 6 名、2026-10-12、3,234 行、+8.2〜9.8 pt） | **VERIFIED** |
| `https://api.crossref.org/works/10.48550/arXiv.2610.17358` | Crossref 照合 | **UNVERIFIED（DataCite DOI のため 404 が期待値。未検証扱いではない；OpenAlex / abs で代替照合済み）** |
| `https://github.com/pae-labs/Diffo` | abs の Comments に記載された実装 URL | **UNVERIFIED（本タスクでは未フェッチ・未監査）** |
| `gh issue view 72 --comments` | Stage 1 survey comment の取得 | **EMPTY（comments: []）。本文は取得済み。下記の詳細は HTML 本文とスクリプト直接走査から再導出した** |

照合の整合性: arXiv abs の `citation_title` = OpenAlex `title` = HTML タイトル。著者順も Yifeng He → Yinzhe Zhao → Hao Chen で一致。OpenAlex `created_date` は 2026-12-11、`publication_date` は 2026-12-09（著者・日付の記憶依存を排除）。

## 2. 書誌ファクト（VERIFIED）

| 項目 | Diffo | claimcheck（比較用） |
| --- | --- | --- |
| arXiv | `2612.15219v1` [cs.SE; cs.AI; cs.LO; cs.PL] | `2610.17358v1` [cs.CL; cs.AI; cs.PL] |
| 正式タイトル | *Diffo: Differential Auditing of Formalizations of Code* | *claimcheck: Measuring and Improving Specification Faithfulness* |
| 著者 | Yifeng He, Yinzhe Zhao, Hao Chen（3 名、UC Davis / Zhejiang / HKU） | Martin Amster, One An, Holly Baker, Fernanda Graciolli, Simon Henniger, Nada Amin（6 名） |
| 投稿日 | 2026-12-09（v1, 16:06:50 UTC） | 2026-10-12 |
| OpenAlex | `W7250232024` | 既存 survey §5.2 の记录を維持（本日再照合は abs のみ） |
| DOI | `10.48550/arXiv.2612.15219`（DataCite、Crossref 404） | `10.48550/arXiv.2610.17358`（同） |
| 会場 | 確認できず → **「arXiv 2026」** とだけ記載（推測で会議名を補わない） | 確認できず → 「arXiv 2026」 |

本文・abs で確認した数値: 279 公開 Lean リポジトリのうち原文と実行可能モデルを共通入力で走らせたのは **20 件（7.2%）**; 34 モデルで **148 件の誤り**（モデル 138 / 元 10、19 リポジトリ、6 つの元に跨る）; **144 件報告 / 37 件修正 / 6 件確認済み**。hand-picked 14 + fixed-rule sample 20。55/66 faulty units に作者定理がなし。 Diffo コアは Rust 13,092 行。

## 3. Diffo の主張（HTML 本文から逐語照合）

**transfer problem**: 「A theorem about a model transfers to the original at an input if its statement holds of the original's outcome there.」Lean はモデルについてのみ定理を検査し、原文については検査しない。3 条件（Prop. 3.3）: (1) f(x) breaks no theorem of T、(2) m(x) breaks no theorem of T、(3) T determines the outcome at x。

**5 つの網羅的・最小理由（Table 1 逐語）**: `No theorem`（T is empty / Cond. 3 / Nothing was claimed）, `False of the original`（f(x) breaks a theorem of T / Cond. 1 / The claim fails on the original）, `Another copy`（m(x) breaks a theorem of T / Cond. 2 / The theorem is proved, but not about the tested definition）, `Leaves x out`（T is not empty, and P_t(x,m(x)) fails for every t∈T / Cond. 3 / The claims do not cover the model's outcome）, `Too weak`（P_t(x,m(x)) holds for some t∈T, and neither outcome breaks a theorem / Cond. 3 / The claims allow more than one outcome）。Prop. 3.4 で completeness / minimality を Lean 机械化。

**7 harness checks（Fig. 5 逐語）**: (1) both drivers build and respond, (2) round trip: a value comes back unchanged, (3) determinism: the same outcome again, in another order and in a fresh process, (4) upstream examples, (5) real targets: each driver calls f or m, not a copy or its own code, (6) real comparisons: both sides reach the function on a stated share of the inputs, (7) planted errors: a small error in a copy of the Lean side is reported。

**kill criterion（本タスクの判定基準）**: Diffo は harness を受理する前に planted mutation に対して **≥95%** の type-valid answer-changing 単一演算子・定数・分岐変異体を kill することを要求する（満たさなければ checks (4)–(6) を適用）。自前 crosscheck に同じ基準をそのまま課すのではなく、README §Writing one の「sabotage switch が検出されなければならない。失敗できない cross-check は decoration である」を最小 kill criterion として採用する。G4 側の既存基準は「全 mutant が非零終了すること」だが、audit_runner は終了コードしか見ない（Paper 4 §Threats に既記）。

## 4. 先行研究表（API 裏取り済み、新規性主張なし）

| 先行研究 | 裏取り | 既出の主張 | SilicaMine との重なり |
| --- | --- | --- | --- |
| **Diffo** `2612.15219` | abs + HTML + OpenAlex **VERIFIED** | transfer problem、5 理由の netlist を超えた網羅的 classification、copy-aware pairing、harness の silent agreement に対する 7 checks、property-based differential testing | G4 faithfulness、RTL↔Lean crosscheck、vacuity、mutant の「内部一致」限界に直撃 |
| claimcheck `2610.17358` | abs **VERIFIED** | 逆翻訳 + judge、compile ≠ faithful、8.2–9.8 pt macro recall | Paper 4 §Related Work に既載（§0 point 7） |
| Paper2Lean `2611.26272` | 既存 survey §5.6 **VERIFIED** | 「clean build は semantic fidelity ではない」 | G4 faithfulness の問題意識は既出 |
| ProofLoom `2609.34960` / Turing Agent `2611.21299` | 既存 survey §5.6 **VERIFIED** | frozen contract、独立 Judge、lemma memory、selective semantic review | プロトコル構造の新規性は既に撤回済み |
| LAIF `2612.01141` / SpecBridge `2612.01482` | 既存 survey §5.7 **VERIFIED** | independent referee / adversary / non-vacuity、soundness/coverage/multiplicity slot | 監査手続き自体は既出 |

## 5. G0 分類

**DUPLICATE ではない。** Diffo は SilicaMine の特定鉱脈（例: `mxfp8-block-dot`, `fifo-depth-harness`）を同じ定義で再証明したものではなく、外部から形式化を監査する手法・ツールである。したがって「既に採掘済み」としてタスクを中止する根拠にはならない。

しかし **NEW でもない**。本件は **既知先行研究としての記録 / REFORMALIZATION** である。Diffo は SilicaMine の audit-method 主張（「compile 成功 ≠ faithful」「transfer problem」「差分監査」「copy-aware pairing」「harness 検証」）に**先行**する。Paper 4 は「エージェント構成・監査アイデアを新規に導入した」とは主張できない（2026-12-06 / 12-07 の G0 再確認で既に撤回済みの領域をさらに狭める）。

**境界（維持）**: Paper 4 が保持するのは (a) **ハードウェア × 定量誤差仕様**（`∀ W` / `∀ t`、MXFP8 の共有指数、丸め・飽和、スケール誤差）という設定 と (b) **実行可能な G4 監査の実測** —— **39 tasks / 163 mutants（すべて kill）/ 42 件 reviewer-authored / 20 件の exact-arithmetic cross-check / 652,082 assertions** —— に限られる。数値は一切変更しない。「kill は内部一致しか示さず external faithfulness を示さない」という Paper 4 §Threats to Validity の限界は維持し、 Diffo の transfer problem を理由に強化も撤回もしない。

**kill criterion（再掲）**: crosscheck は sabotage で失敗しなければならない（失敗できないものは decoration）。mutant は非零終了で kill と数えるが、エラ本文の分類は未実装（Paper 4 §Threats 既記）。

## 6. 自前 crosscheck の監査（`scripts/crosscheck/*.py`, 22 本、`_common.py` は helper として除外）

全 22 本を走査し、契約の数値内容を独立再実装しているか、Diffo の 5 理由（特に copy / silent agreement / pairing）の観点で共有誤読がないかを点検した。**スクリプト自体は一切変更していない。**

| スクリプト | 再実装の対象 | SHA+census pin | Diffo 軸の所見 | リスク |
| --- | --- | --- | --- | --- |
| `arbiter-liveness.py` | N=4/8 `prim_arbiter_ppc` の closed form、sabotage + 3 mutant | なし | 整数モデルは独立。pins は adder のみで画像 SHA なし | MEDIUM-HIGH |
| `cdc-fifo-async.py` | Gray 変換 + 2 段 resolve の BFS、F2 verdict | なし | 非決定的 resolve の正直な verdict を記録（良い）。画像 SHA なし | MEDIUM-HIGH |
| `curiosity-blindspot.py` | 記録済み統計から score 算術を再計算 | なし | **記録済み `filtered/ranked/ports.json` を信頼**。モデルでも pair でもなく scorer の再計算。上流の誤読を共有し得る | **HIGH** |
| `deadline-policy.py` | `K = 2v log(2n/η)` と crossover の Decimal 再実装 | なし（数式のみ） | 数式の独立再実装。成果物 SHA の対象なし | MEDIUM |
| `fifo-depth-harness.py` | 3 つの Yosys JSON の bit-level 解釈 + SV 自作 + 生成 Lean テキスト | **なし** | **JSON をパスで読むだけ**。SHA/census 未 pin、Lean は部分文字列検査。Netlist の静かな変更を検出不能。harness の planted-error 感度検査なし | **HIGH** |
| `fp8-nan-bridge.py` | E4M3 surrogate vs FloatLib、sabotage | なし | 数値独立再実装・sabotage あり | MEDIUM |
| `model-reduce-bench.py` | 3 つの JSON の cell cone を自前評価、mutant + sabotage | **SHA のみ（census なし）** | 独立評価は強いが cell census 未検査 | MEDIUM |
| `opentitan-fifo.py` | 外部 FIFO netlist の全状態再生 | **SHA + census** | 最良類。copy の全網羅までは及ばない | LOW |
| `prim-arbiter-curiosity.py` | 適応 OpenTitan arbiter の整数モデル、3 mutant | **SHA + census** | 最良類 | LOW |
| `prim-arbiter-ppc-generic-n.py` | 一般 N の ppc closed form、sabotage + 3 mutant | なし | 数式独立。画像 SHA なし | MEDIUM-HIGH |
| `prim-arbiter-ppc.py` | `prim-arbiter-curiosity.py` への `runpy` alias | —（共有コード） | **独立実装ではない**。2 本目の crosscheck として数えられない | MEDIUM |
| `rtl-arbiter.py` | `rr_arbiter.sv` の整数モデル、first-request を pin | なし | 独立再実装。画像 SHA なし | MEDIUM-HIGH |
| `softmax-l1.py` | softmax / L1 の 60 桁 Decimal | なし（数式のみ） | 独立再実装・sharpness 反証あり | MEDIUM |
| `stateful-x-detector.py` | 全状態/input/select 列挙 + sabotage | なし | 網羅性と sabotage は良い。SHA なし | MEDIUM-HIGH |
| `sync-fifo-rtl.py` | wrap と cycle-exact RTL、短い全入力列 | なし | 独立。画像 SHA なし | MEDIUM-HIGH |
| `top2-mask.py` | 6 mask 全列挙、Fraction、sabotage | なし（数式のみ） | 独立再実装 | MEDIUM |
| `width-div.py` | closed form と error、Fraction | なし（数式のみ） | 独立再実装 | MEDIUM |
| `x-stateful-width.py` | W=2 成分の網羅 + sabotage | なし | 網羅性・sabotage は良い。SHA なし | MEDIUM-HIGH |
| `yosys-fifo-param.py` | 6 幅ファミリの member SHA + connection/param census、sabotage | **SHA + census** | 最良類 | LOW |
| `yosys-netlist-xshadow.py` | 3 JSON の SHA + census + Yosys 版/creator pin、sabotage | **SHA + census** | 最良類（ツール版まで pin） | LOW |
| `yosys-param.py` | 6 幅ファミリの structural uniformity | なし | census はあるが SHA なし | MEDIUM-HIGH |
| `yosys-translator.py` | JSON を cell-by-cell 評価、全 16×8 状態 | なし | 独立評価は強いが SHA/census なし | MEDIUM-HIGH |

**集計: SHA-256 を pin しているのは 5/22**（`model-reduce-bench`, `opentitan-fifo`, `prim-arbiter-curiosity`, `yosys-fifo-param`, `yosys-netlist-xshadow`）。うち明示的な cell/connection census も持つのは **4 本**、`model-reduce-bench.py` は SHA のみ。Survey の「5/22 pin SHA+census」はこの精緻化で記録する（SHA pin 5、census 併用 4）。

### 6.1 ギャップ（6 件、修正は本タスク範囲外）

1. **G1 / HIGH — `curiosity-blindspot.py` は上流統計の再計算に留まる。** `filtered.json` / `ranked.json` / `ports.json` / `past_mutants.json` を入力とし、netlist の mutant 実行結果そのものを再実行しない。作者側が「どの定義を copy とみなしたか」を誤読していれば、cross-check は同じ誤読を score 式の上で再生する（Diffo の `Another copy` / silent agreement）。データファイルの SHA も未 pin。
2. **G2 / HIGH — `fifo-depth-harness.py` は生成物を pin しない。** 3 つの `fifo_d{2,3,4}_w1.json` をパスで読み、SHA/census を検査しない。生成 Lean の確認も `% DEPTH` / reset-hold 等の部分文字列であり、意味的等価の独立再実装ではない（`SilicaMine/Spec/Gen/FifoD{2,3,4}.lean` の静かな変更が見落とせる）。harness そのものの planted-error 感度 checks (5)–(7) もない。
3. **G3 / MEDIUM — `prim-arbiter-ppc.py` は別実装ではない。** `runpy.run_path` で `prim-arbiter-curiosity.py` を呼ぶ alias であり、22 本の「独立検証」のうち 1 本は実質的に重複カウントである。
4. **G4 / MEDIUM-HIGH — 17/22 が成果物の SHA を pin しない。** contract が frozen definitions をパスでしか持たない既知の限界（Paper 4 §Threats の「Frozen definitions are recorded as paths, not hashes」）と同型。SilicaMine の「静かな再定義」検出不能は crosscheck 層でも解消されていない。SHA pin 5 本でも Lean 定理文や RTL 原文までは覆わない。
5. **G5 / MEDIUM — copy-aware pairing と harness validation がどのスクリプトにも無い。** Diffo §5.1 の「すべての executable definition（copy を含む）に status を付け、対応物と pair にする」、§5.2 の 7 checks（特に (5) real targets, (6) real comparisons, (7) planted errors）に相当する処理が無い。既存の `mutants` / `sabotage` は**モデルの感度**を測るもので、**harness が不一致を隠さないこと**を測るものではない。
6. **G6 / MEDIUM — transfer problem 自体はスクリプトの外。** `scripts/crosscheck/README.md` §Scope が明言する通り、cross-check は数値モデルの証拠であり Lean 定理文や原文の一致を調べない。未修正の原文とモデルを共通入力で走らせ、不一致を定理に起因分類する Diffo の step (i)/(ii) は未実装（Paper 4 の external faithfulness 未自動化と同じ穴）。

### 6.2 推奨アクション（記録のみ。スクリプト改変・issue 作成はしない）

- 全 crosscheck 入力（JSON / 記録済みデータ / 生成 Lean）に SHA-256 と cell census を pin し、contract の `definitions_frozen` にも hash を入れる（Paper 4 §Threats の既知問題を同時に解消）。
- `curiosity-blindspot.py` は記録済み score ではなく mutant 実行そのものを独立再計算するか、at least データ SHA を pin して「上流統計の再計算である」と明記する。
- `fifo-depth-harness.py` は 3 JSON の SHA + census を pin し、生成 Lean は部分文字列ではなく意味再実装で照合する。
- `prim-arbiter-ppc.py` は真の独立実装にするか、alias であることを crosscheck 数から明示的に除外する。
- Diffo §5.2 の planted-error kill（≥95%）を harness 受理条件に導入し、copy を含む definition census / pairing を G4 artifact に加える。別 issue として controller が起案すべき範囲（本タスクでは起案しない）。

## 7. UNVERIFIED / 注意

- `gh issue view 72 --comments` は空（`comments: []`）。Issue 本文と `docs/paper_radar.md` の 12/11 追記は全文読了済みだが、いわゆる Stage 1 survey comment は存在しない。5 理由の逐語・prior-art 表・crosscheck ギャップは、本次で Diffo HTML 本文と `scripts/crosscheck/*.py` を直接走査して再導出した。
- Crossref は arXiv DOI（DataCite）を収録せず 404 となる。これは未検証ではなく、abs `citation_*` + OpenAlex で代替照合済み（既存 survey 方針どおり）。
- 会場・出版社は確認できず、**「arXiv 2026」** のみ。NeurIPS / CAV 等の推測はしていない。
- 「37 fixed / 6 confirmed」は論文投稿時点（2026-12-09）のスナップショットであり、メンテナ状態のライブ再確認はしていない。
- Diffo の実装 repo は abs に記載があるが本タスクでは未監査。ツールの再現実験はしていない。
- 本 G0 はドキュメント再確認のみであり、新房館・新証明・新規性主張・数値変更を伴わない。

## 8. 判定（出口条件）

- **分類: 既知先行研究としての記録 / REFORMALIZATION。DUPLICATE ではない。新規性追加なし。**
- **アクション: マイニングなし（Stage 3 不要）。** 既存の Papers 4 / 7 / サーベイ / paper radar に Diffo を先行研究として追加し、境界を明記するのみ。
- `docs/novelty_ledger.md` は controller が追記する（本エージェントは未変更）。
- 検証コマンドと終了コードは §9 に記録する。

## 9. 検証（2026-12-11、main 上で実行）

| コマンド | 結果 | 終了コード |
| --- | --- | --- |
| `python3 papers/check_papers.py` | 全 9 paper + registry coverage PASS（`agent-audit` / `rtl-link` とも PASS、非零終了の error なし） | **0** |
| `python3 scripts/check_counts.py --strict` | PASS（corpus **915/1535/84**） | **0** |
| `python3 scripts/claims.py check` | `claims: 42` / PASS | **0** |
| `python3 scripts/claim_guard.py pr 71` | `claim_guard: 0 finding(s) in PR #71`。PR 71 は **MERGED**（`mergedAt` 2026-12-11T05:14:52Z） | **0** |
| `git diff --check` | 空白エラーなし | **0** |

`docs/novelty_ledger.md`、Lean 証明、定理数、registry、claims、artifact、issue ラベル、PR へのコメント／操作は未変更。commit / push / publish なし。
