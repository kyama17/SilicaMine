# G0 再確認 — 論文レーダー 2026-12-22 A 候補 (issue #134): Refuto / Machine-Checked PFV of Adders

- 日付: **2026-12-23 JST**（ライブ API 実行: 2026-12-22T20:00Z 前後 = 2026-12-23 05:00 JST）
- 対象: `docs/paper_radar.md` の 2026-12-22 追記 A 候補 `2612.29792`（Refuto）と保留候補 `2612.30879`（Adder BDD-Lean）。
- 作業域: `main` 上の文書・参考文献のみ。**Stage 3 マイニングなし**、`contract.json` / `blueprint.md` / Lean モジュール / 定理数 / registry / claims / artifact リリースは変更しない。#61 / #64 / #72 / #108 の前例に従い、主張境界の確定・台帳・サーベイ・関連論文の更新でクローズする。
- 判定:
  - **Refuto: 既知先行研究としての記録 / REFORMALIZATION**（新規性主張は追加せず、過大な主張を撤回・限定）。**DUPLICATE ではない**（SilicaMine の特定タスクの定理を同じ定義で再証明したものではない）。
  - **Adder BDD-Lean: 既知先行研究としての記録 / REFORMALIZATION**（同上）。**DUPLICATE ではない**。
  - 両件ともマイニング不要。12/22 の radar で「OpenAlex 未照合」だった `2612.30879` は、本日の再照合で **OpenAlex `W7253820267` に index 済み**であることを確認した（radar の保留理由は解消）。

## 1. ライブ API 照合ログ（2026-12-23 JST / 2026-12-22 UTC）

| URL | 目的 | 状態 |
| --- | --- | --- |
| `https://arxiv.org/abs/2612.29792` | Refuto の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments / DOI | **VERIFIED**（HTTP 200, 43,253 bytes） |
| `https://arxiv.org/html/2612.29792v1` | Refuto 本文（§1–§9、Table 1–8、理論・監査手順・評価・関連研究・限界）の確認 | **VERIFIED**（HTTP 200, 1,368,492 bytes） |
| `https://arxiv.org/pdf/2612.29792` | Refuto PDF の取得（本文確認は HTML と併用） | **VERIFIED**（HTTP 200, 3,024,191 bytes） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.29792` | Refuto の OpenAlex メタデータ | **VERIFIED**（HTTP 200、`W7253787087`、publication_date 2026-12-17、created_date 2026-12-21、updated_date 2026-12-22、著者 6 名、type preprint） |
| `https://api.openalex.org/works?search=Refuto%20Testing%20Formalized%20Mathematics%20by%20Interpretation&per-page=5` | Refuto のタイトル検索（DOI 解決の突合） | **VERIFIED**（HTTP 200、count 1、同 `W7253787087`） |
| `https://api.crossref.org/works/10.48550/arXiv.2612.29792` | Refuto の Crossref 照合 | **UNVERIFIED（DataCite DOI のため HTTP 404。未検証扱いではない；arXiv abs + OpenAlex で代替照合済み）** |
| `https://arxiv.org/abs/2612.30879` | Adder の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments / DOI | **VERIFIED**（HTTP 200, 41,731 bytes） |
| `https://arxiv.org/html/2612.30879v1` | Adder 本文（I–IX 節、Table I、Related Work、モデル、評価、Threats、LLM の役割）の確認 | **VERIFIED**（HTTP 200, 260,132 bytes） |
| `https://arxiv.org/pdf/2612.30879` | Adder PDF の取得（本文確認は HTML と併用） | **VERIFIED**（HTTP 200, 303,870 bytes） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.30879` | Adder の OpenAlex 再照合（12/22 は未インデックスだったため必須） | **VERIFIED**（HTTP 200、`W7253820267`、publication_date 2026-12-18、created_date 2026-12-22、updated_date 2026-12-22、著者 2 名、type preprint。**12/22 の `exists:false` / 未インデックスは stale**） |
| `https://api.openalex.org/works?filter=title.search:Machine-Checked%20Polynomial%20Formal%20Verification&per-page=5` | Adder のタイトル検索（DOI 解決の突合） | **VERIFIED**（HTTP 200、count 1、同 `W7253820267`） |
| `https://api.crossref.org/works/10.48550/arXiv.2612.30879` | Adder の Crossref 照合 | **UNVERIFIED（DataCite DOI のため HTTP 404。未検証扱いではない；arXiv abs + OpenAlex で代替照合済み）** |

照合の整合性:
- Refuto: arXiv abs の `citation_title` = OpenAlex `title` = HTML タイトル。著者順も Yifeng He, Xiaoyun Gong, Yinzhe Zhao, Jicheng Wang, Wenbo Chen, Hao Chen で一致。
- Adder: arXiv abs の `citation_title` = OpenAlex `title` = HTML タイトル。著者順も Luca Müller, Rolf Drechsler で一致。
- 両件とも会場・出版社は確認できないため「arXiv 2026」とだけ記載する（推測で CAV/DAC/NeurIPS 等を補わない）。
- 12/22 radar の `2612.30879` 保留理由「OpenAlex でタイトル一致 0.06（< 0.85）」は、当時の未インデックスによるもの。本日 DOI 直接解決とタイトル検索の両方で index 済みを確認した。

## 2. 書誌ファクト（VERIFIED）

| 項目 | Refuto | Adder BDD-Lean |
| --- | --- | --- |
| arXiv | `2612.29792v1` [cs.PL; cs.AI; cs.LO] | `2612.30879v1` [cs.LO; cs.AI; cs.AR] |
| 正式タイトル | *Refuto: Testing Formalized Mathematics by Interpretation* | *Machine-Checked Polynomial Formal Verification: Tighter Adder Bounds with AI-Written Lean Proofs* |
| 著者 | Yifeng He, Xiaoyun Gong, Yinzhe Zhao, Jicheng Wang, Wenbo Chen, Hao Chen（6 名） | Luca Müller, Rolf Drechsler（2 名） |
| 投稿日・版 | **2026-12-17**（v1, 23:50:55 UTC）、7,225 KB | **2026-12-18**（v1, 14:42:44 UTC）、6 pages, 1 figure, 1 table |
| OpenAlex | `W7253787087`（publication_date 2026-12-17、preprint） | `W7253820267`（publication_date 2026-12-18、preprint） |
| DOI | `10.48550/arXiv.2612.29792`（DataCite、Crossref 404） | `10.48550/arXiv.2612.30879`（DataCite、Crossref 404） |
| 会場 | 確認できず → **arXiv 2026** | 確認できず → **arXiv 2026** |
| リンク | abs の Comments: `https://github.com/pae-labs/Refuto`（本 G0 では未 clone・未監査） | abs の Comments: Lean proofs `https://github.com/lucamu/pfv-adders-lean`（本 G0 では未 clone・未監査） |

## 3. 本文から確認した主張・手法・スコープ

### 3.1 Refuto（arXiv abs + HTML 全文で確認）

- **問題 (formalization's reading)**: カーネルは形式文が仮定から従うことを検査するが、公開された主張と一致するかは検査しない。正しい定義でも証明済み定理が境界を拘束しないことがある。本文の例: 812 定理を持つ `formal-conjectures` の graph r-degeneracy モジュールで、r=0 で全グラフを受け入れるよう定義を改変しても 812 定理が文面不変で通った。原稿転記の reference との同値検査は、証明済み定理との同値が reference の証明に帰着するためギャップを検出しない（Proposition 5: equivalence collapses）。
- **方法 (interpretation)**: 証明器内部で記号を再解釈して、証明済み定理が定義について何を保証するかを検査する。
  - **protection proof**: 保持する定理の全モデルが reference を満たすことを示す。
  - **Padoa separation**: reference を破る許容可能な replacement を構成する（置換が定理群のモデルになる）。hereditary predicate＋monotone constraints では canonical candidate 1 個で、任意の許容 replacement が拒否する入力を拒否できる（Theorem 1）。
  - **限界**: interpretation は reading を反証できるが確認はできない。observation-based mutation では分離不能な場合がある（Corollary 6）。定理群の選択（main theorem / interface / full module）で何が守られるかが変わる。新しい公理を足すと分離は減る（Proposition 7）。
  - **3-step audit**: Step 1 は矛盾仮定・自明述語（常に真/偽、hypothesis の言い換え、opaque）を検出、Step 2 は定義/reference claim を検査（反証・証明文・companion prove）、Step 3 は開いた文の反証/証明と、証明済み文に対する refute / prove / separate（proof-preserving definition edit を作り、全定理が標準公理で再コンパイルされることを確認してから分離を探す）。
  - **信頼境界**: separation は fresh kernel で proof term を再検査する。`#print axioms` で `propext`, `Quot.sound`, `Classical.choice` の 3 標準公理のみを許可（`sorry`, custom axiom, `native_decide` は open 扱い）。エージェントは隔離され shell/filesystem なし。ホストが goal を規則で固定し、エージェントは証明探索のみ。body-blind reference を採用。
  - **メタ理論の形式化**: 抽象メタ理論（Lean kernel や elaborator 自体ではない）を 4 つの zero-import, sorry-free Lean 4 fragment で機械化。Proposition 1–10 と corollaries を含む。
- **評価（本文・Table 4–8 の記載）**:
  - **Corrigenda**: 144 scored real misformalizations（`formal-conjectures` の 220 PR から抽出、うち `sorry`/意味保存書換えを除外）。reference なしで **74/144** を検出（2 agent の union: Codex と Claude Code が各 65、うち自動 finding 50 + 確認済み review lead 24; 著者記載の内訳は abs では「50 automatically, 24 as confirmed leads」）。**ProofNet の偽命題 60/60** を反証（Codex）。mechanical baseline は Corrigenda 2、ProofNet 22。
  - **Errata**: 10 developments に植えた定義編集 69（evaluation split）と controls。body-blind reference（56 claims）で **instance-falsifying 51 件中 37 件**を検出、control への自動 false alarm **0**（8 unedited modules）。Codex と Claude Code は同じ 39/69 を検出（37 instance-falsifying + 2 relaxing edits）。zeta(s) 以外の 7 developments では残り 312/312 edit-claim pair を companion prove が証明し、未検出は検索ではなく reference の範囲に帰着。
  - **外部 audit**: 5 つの公開 Lean リポジトリで **21 defects** の kernel-checked evidence（11 件は HumanLean が散文で報告していた discrepancy を Lean counterexample 化、10 件は upstream 報告: 6 confirmed, 1 acknowledged; 6 件は `open-goat/pequalnp-proofs` の矛盾仮定ペア、ほか docstring 等）。
  - **false alarm / goal validity**: agent が自ら goal を選ぶと kernel-checked false alarm が出る（Direct Codex は faithful code へ 10 invalid alarms、control 2/8; Refuto は 0/8 controls）。Refuto はホスト固定 goal と fresh replay でこれを防ぐ。
- **スコープ・非主張**: 対象は Lean 4 の数学形式化・予想（conjecture）ライブラリ・公開 repo。ハードウェア RTL/プロトコル/定量誤差仕様、G4 の contract lint、vacuity witness のコンパイル検査、実装 mutant の kill 集計、exact-arithmetic crosscheck は対象・主張に含まれない。reference の忠実性と外部事実は人間 reviewer の判断（P3/P4 premises）。相互運用は Lean 4 のみ、他 prover は将来課題。

### 3.2 Adder BDD-Lean（arXiv abs + HTML 全文で確認）

- **問題**: 形式的検証の実行時間は一般に予測不能。Polynomial Formal Verification (PFV) は BDD 等で回路クラスの検証が多項式時間であることを示すが、既存の adder bounds は長い紙上 case analysis で、全入力幅について機械証明されていなかった。
- **形式モデル**: Lean 4 / Mathlib 上で reduced ordered BDD の**意味モデル**を定義（関数の cofactor から幅・サイズを定義）。BDD サイズは変数順序 `c_in, a_0, b_0, a_1, b_1, ...` の interleaved order。ITE cost model は 1 呼び出しあたり最大 `K * ||f|| * ||g|| * ||h||`（`||f|| = |f| + 2` で terminal 2 個を含む）。この per-call 上界 `K` は**仮定**で、実 BDD パッケージについて証明されていない。各 gate は 1 ITE 呼び出し。
- **証明した対象**: RCA、CoSA（`n = 2^k` のみ）、任意 prefix network 上の CLA（serial, Brent–Kung, Kogge–Stone, LF_r; CoSA/Brent–Kung/LF_r は `n=2^k`）。全幅 `n` の機能的正当性（`a+b+c_in`）と、正確な BDD サイズ（sum `3i+5`, carry `3i+4` 等）、検証コストの多項式上界を証明。出力だけでなくすべての中間 signal の BDD サイズを評価。
- **改善結果**: Kogge–Stone / LF_r を `O(n^4)` から `O(n^3)` へ。CoSA の leading constant を約 8.5 倍改善（`11.0 n^4` → `1.29 n^4`; carry-in なし `0.69 n^4`）。serial `80 n^2 + O(n)`、RCA `61.5 n^2 + O(n)` など。任意 prefix network については node 数 `m` に対して `O((n+m)n^2)` の上界。既存 paper の暗黙 step（XOR operand order で次数が変わる、中間サイズ等）を明示。
- **LLM の役割**: 著者が全 statement と convention を固定し、Claude Code (Claude Opus 5.5) が Lean proof を書き Mathlib を検索した。Lean kernel がすべての proof を検査し、`sorry` なし・標準公理のみ。開発は約 5,200 行の Lean。statement は index file にまとめ、tracing tactic で読みやすくした。著者による人間の guidance あり。
- **評価**: 14 adders（7 networks × carry-in あり/なし）を CUDD 3.0.0 (Python `dd` 0.6.0) と著者自作 reference package で `n = 4..1024` まで測定。bounds は実測ステップより常に上（K=1 で少なくとも 13 倍以上の余裕; CUDD は reference package より 1.0–2.0 倍少ないステップ）。CUDD は同じ出力 BDD を node-for-node 構築。leading constant は紙上 bounds と比較可能。
- **スコープ・非主張**: 名前は "Polynomial Formal Verification" だが対象は **組合せ加算器回路の BDD 検証コスト**であり、ハードウェアの近似誤差・数値予算・逐次回路・非有界サイクル・latency/deadline・確率的丸め・softmax・除算器・`sorry` なし程度の話ではない。BDD package とモデルのリンク、K の証明、`n=2^k` 以外の一般化は future work。CUDD の実測は bounds と整合するが、K の実パッケージへの証明ではない。

## 4. 先行研究表（API / 本文裏取り済み、新規性主張なし）

| 先行研究 | 裏取り | 既出の主張・手法 | SilicaMine との重なり |
| --- | --- | --- | --- |
| **Refuto** `2612.29792` | abs + HTML 全文 + PDF + OpenAlex `W7253787087` **VERIFIED** | formalization's reading 問題（kernel は public claim との一致を検査しない）、interpretation による定義・文の検査、protection proof、Padoa separation、hereditary predicate の canonical candidate、observation-based mutation 限界、host 規則で固定した obligation・隔離 LLM agent・fresh kernel の 3 標準公理 replay・body-blind reference、Corrigenda/Errata/ProofNet/5 public repo（21 defects） | **Paper 4 の G4 監査・記述的手続きに直撃**。特に「kernel 受理 ≠ 公開主張との一致」「証明保存の定義 mutator と生存（separation）」「矛盾仮定・自明述語の検査」「goal を規則で固定し隔離 agent に探索させ fresh kernel で再検査」「自己選択 goal の false alarm」は先行研究。Refuto は数学形式化・予想（conjecture）ライブラリが対象で、ハードウェア×定量誤差仕様・contract lint・vacuity witness コンパイル・実装 mutant kill 集計・exact-arithmetic crosscheck は持たない |
| **Adder BDD-Lean** `2612.30879` | abs + HTML 全文 + PDF + OpenAlex `W7253820267` **VERIFIED（12/22 の未インデックスから更新）** | BDD サイズと ITE コストの Lean 4 意味モデル、RCA/CoSA/任意 prefix network CLA の全幅機能的正当性と正確な BDD サイズ・多項式検証コスト。Kogge–Stone/LF_r の `O(n^3)` 改善、CoSA leading constant 8.5x、CUDD 実測、LLM agent が書いた Lean proof を kernel が検査（sorry/独自公理なし） | **Paper 2 の `RippleCarryAdder` / `PrefixAdder` 全幅機能的正当性と Lean 4 証明に直撃**。「Lean 4 で全幅の RCA/prefix adder 正しさを機械証明」「LLM が書く Lean proof を kernel が検査」は既出。Adder は近似 refinement・誤差予算・逐次回路・latency/anytime/SR・softmax sensitivity・truncated multiplier/divider・`bv_decide` hybrid bridge を持たない |
| TensorLean `2612.05654` / Kaufmann–Saccomani `2611.37210` / Ruff etc. / FloatLib | 既存サーベイ・G0 **VERIFIED** | PTX の inductive round-off bound、PAC+LRAT の証明書合成、FloatLib | Paper 2 / 1 の既知先行研究。Adder は BDD 検証コストであり、数値誤差・証明書合成・浮動小数点丸めの先行研究とは別軸 |
| Diffo `2612.15219` / claimcheck `2610.17358` / ProofLoom `2609.34960` / Turing Agent `2611.21299` / Paper2Lean `2611.26272` / LAIF `2612.01141` / SpecBridge `2612.01482` / VeriTile `2612.23724` / Axilicon `2612.18767` | 既存 G0・サーベイ **VERIFIED** | compile ≠ faithful、frozen statement、独立 checker、vacuity 監査、仕様 obligation、RTL→Lean など | Paper 4 の広い手続き主張は既に撤回済み。Refuto は reading の測試・Padoa separation と definition mutation を追加し、再狭窄化する。Adder の AI-written proof は VeriTile/Axilicon/CircuitProver/Rtl2lean の系譜に連なる |

## 5. Paper 別の影響・撤回すべき主張・残存差別化軸

### 5.1 Paper 4 `agent-audit`（G4 監査）

- **重なる点（撤回・限定する主張）**:
  - 「kernel が受理する証明は形式的文のみを保証し、公開主張との一致（reading/faithfulness）を保証しない」という問題設定自体は claimcheck/Diffo に続き Refuto が明確化済み。新規性にしない。
  - **定義を証明保存で書き換えて定理群を再コンパイルし、その edit がモデルになること（separation / survivor）を仕様ギャップの証拠にする**方法は Refuto Proposition 8/9 が先行（より一般に mCoq・IronSpec 等は Refuto 本文の Related Work が引用）。「mutant が通る／落ちるで仕様の弱さを診断する」という一般原理、observation-based mutation の限界（Corollary 6）、canonical candidate（定理 1）は Refuto の先行研究。Paper 4 は「実装 mutant を全数 kill した G4 の実測」を残し、mutation/separation 手法そのものを新規性にしない。
  - **矛盾仮定・自明述語の検査**（Step 1）や、**agent が自ら goal を選ぶと kernel-checked false alarm が出る**現象、**goal を規則で固定し、隔離 agent に探索させ、fresh kernel で 3 標準公理上 replay する**設計は Refuto が先行。Paper 4 の `audit_runner` は vacuity witness コンパイルと mutant 非零終了を見るだけで、Refuto のような reading/interpretation や fresh proof-term replay を実装していない。Paper 4 の G4 を「fresh kernel replay 付き」等と書かない。
  - **AI が Lean proof を書き kernel が検査する**ことも Adder（および既存 RTL agent 系）が先行。Paper 4 は proof-writing 自体の新規性を主張しない。
- **残存差別化（維持）**:
  - Paper 4 は **ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`, MXFP8 scale, rounding/saturation, systolic/approx datapath）**という設定と、**実行可能 G4 監査の実測**（60 tasks / 302 logged mutants all killed / 79 reviewer-authored in log / 41 exact-arithmetic cross-checks / 853,317 assertions）に限定する。Refuto は数学形式化・予想（conjecture）ライブラリが対象で、τ-limit 定量誤差仕様・contract lint・vacuity witness 必須コンパイル・実装 mutant kill 集計・exact-arithmetic crosscheck を持たない。数値は変更しない。
  - Refuto は reference 忠実性・外部事実を人間 reviewer の判断に残し、`P1–P4` premises を明示。Paper 4 の「外部 faithfulness は未自動化」という Threat は維持し、Refuto が interpretation で reading をテストする先行例であることを明記する。ただし「外部 faithfulness をテストする研究が存在しない」とは書かない。
  - **#74 `ClosureSoundness`** との関係: #74 は既存 `CostRefines` / `LatencyRefines` API に対する deadline-window gap witness と `DeadlineWitnessUnique` 仮定下の survivor 分類の kernel 検証済み定理（`costRefines_reveals_mutant`, `survivor_iff_no_witness`）である。Refuto の「生存 edit はモデル」（Proposition 8）と Padoa separation は**一般原理の先行研究**だが、#74 の特定の refinement witness 接続・deadline 窓一意性・`CostRefines`/`LatencyRefines` 語彙とは別物。Paper 4 の #74 言及では「survivor/mutation による仕様診断の一般原理は Refuto/mCoq/IronSpec が先行、残るのは `CostRefines`/`LatencyRefines` への kernel-checked witness 接続」と明記し、#74 の Lean 契約・定理・数値は変更しない。
- **更新するファイル**: `papers/agent-audit/main.tex`（Related Work に Refuto・Adder、Non-claims、Threats、#74 段落の限定）、`papers/agent-audit/references.bib`（`he2026refuto`, `muller2026adder`）、`papers/agent-audit/README.md`（Scope/non-claims）。

### 5.2 Paper 2 `approx-refinement`

- **重なる点（撤回・限定する主張）**:
  - **Lean 4 で全幅 `∀ W` の ripple-carry adder / prefix adder の機能的正当性を機械証明する**こと、および **AI/LLM が書いた Lean 4 proof を kernel が検査する**ことは Adder（`2612.30879`）が先行。Adder は RCA だけでなく CoSA・任意 prefix network（serial, Brent–Kung, Kogge–Stone, LF_r）を含む。Paper 2 の序盤・bridge 節で「width-generic induction は全幅の正しさを初めて示す」等と読める表現は撤回し、**加法器そのものは教科書的構成であり、その全幅正しさの Lean 4 機械証明も既出**と明記する。
  - BDD による多項式検証コスト・BDD サイズの証明は Adder が先行。Paper 2 の `bv_decide` ベンチマーク（固定幅 SAT/bit-blasting cost）と混同して「BDD/PFV の新規性」を主張しない。
  - 既存引用 `jha2024cav`（BDD による近似加算器検証）は Paper 2 の関連研究に既にあるが、Adder は**正確な加算器の PFV・全幅証明**であり、近似誤差を扱わない点で区別する。
- **残存差別化（維持）**:
  - **`ApproxRefines` / `LatencyRefines` の誤差添字付き合成計算**（reflexivity, symmetry, monotonicity, transitivity, parallel max/add, serial Lipschitz, accumulation linear in `t`, contractive feedback `ε/(1−α)`, pipeline latency）と、**truncated multiplier / width-literal divider feasible region / deadline-indexed anytime & stochastic rounding / softmax λ∞→λ1 sharp sensitivity**の定理群。Adder は誤差・近似・逐次回路・確率を一切扱わない。
  - **fixed-width `bv_decide` leaves と width-generic induction の regression pair を同一命題で組むハイブリッド bridge パターン**（`rca_bv_decide_16` vs `rca_at_16_via_induction` 等）とその G4 監査（vacuity witness + 2/5 mutant kill、2.83 s / 4.04 s）。Adder は width-generic induction をそのまま Lean で行い `bv_decide` や fixed-width oracle を持たないので、bridge のオラクル独立性・回帰ペアの主張は残る。ただし bridge の題材である adder 正しさ自体は Adder の先行により新規性ではない。
  - 数学的新規性なし（標準解析）という既存の Non-claim を維持。
- **更新するファイル**: `papers/approx-refinement/main.tex`（Related Work に Adder、Scope/non-claims、Limitations の Reformulation 段落）、`papers/approx-refinement/references.bib`（`muller2026adder`）、`papers/approx-refinement/README.md`（Scope/non-claims）。

### 5.3 他論文・タスクへの影響

- **Paper 1 `mxfp8-accelerator`**: Refuto の reading テストは数値誤差理論の先行研究ではない。Adder は正確な加算器の BDD 検証コストであり、MXFP8/E8M0/量子化誤差理論・SystolicArray の定量誤差とは重ならない。既存主張は変更しない（参考文献追加もしない）。
- **Paper 3 `protocol-library` / Paper 7 `rtl-link` / Paper 8 `xfree-semantics` / Paper 9 `silicon-boundary-x`**: Refuto は形式化数学の読みの監査、Adder は組合せ加算器の BDD 検証コストであり、プロトコル/RTL link/four-state X の主張とは独立。既存主張は変更しない。
- **#74 `ClosureSoundness`**: 上記 5.1 の通り。一般の survivor/mutation 診断原理は先行研究として明記するが、`ClosureSoundness` の rank/refinement witness 定理、Lean コード、contract、数値は変更しない。**#74 の Stage 2 成果物（`contract.json` / `blueprint.md` / `G0_novelty.md`）は触らない**。
- **#77 crosscheck audit**: Refuto は crosscheck の SHA/census/独立再実装の主張を直接置き換えない。Refuto の 21 defects・5 repos は mathematical formalization の audit 数値であり、SilicaMine の 22 crosscheck scripts / 41 crosschecks / 853,317 assertions とは別物。数値の混同をしない。

## 6. 分類・falsifier（確実な新規性）

### 分類

- **Refuto: 既知先行研究としての記録 / REFORMALIZATION。DUPLICATE ではない。** SilicaMine の特定タスク（例: `mxfp8-block-dot`, `width-div`, `axiom` 系の Lean 定理）を同じ定義で再証明したものではなく、外部から形式化を解釈テストする監査手法・ツールである。Paper 4 の「kernel 受理 ≠ faithful」「definition mutation separation」「fixed goals + isolated agent + fresh 3-axiom kernel replay」「vacuity/contradictory hypothesis/trivial predicate checks」は撤回・先行研究化し、残るのは hardware × quantitative-error 設定と G4 実測（60/302/79/41/853,317）に限定。
- **Adder BDD-Lean: 既知先行研究としての記録 / REFORMALIZATION。DUPLICATE ではない。** SilicaMine Paper 2 の `RippleCarryAdder` / `PrefixAdder` 定理を同じ定義で再証明したものではなく、より広い adder class（CoSA, CLA over any prefix network 等）の BDDサイズ・検証コストを Lean で形式化した研究。Paper 2 の「全幅 RCA/prefix adder の Lean 証明」という暗黙の新規性は撤回し、`ApproxRefines` 計算・truncated divider/softmax/anytime/SR 契約・`bv_decide` bridge 実測に限定。

### Falsifier（これを観測したら残存主張を格下げ・撤回する）

1. **Refuto / Paper 4**: Refuto またはその後継が、ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`, MXFP8 scale, rounding/saturation）に対して contract lint + コンパイル必須の vacuity witness + 全実装 semantic mutant kill + exact-arithmetic crosscheck を適用し、同種の 60-task 実測を報告した場合、Paper 4 の残存差別化は measurement scale / 設定の一部に縮小し、engineering note へ格下げする。また Paper 4 の G4 が実質 Refuto の Step 1–3 の wrapper に還元され、独立した `audit_runner` 実測（302/302, 79 indep, 41 crosschecks, 853,317 assertions）が新しい検証信号を生まない場合も格下げ。
2. **Refuto / Paper 4（逆方向）**: Paper 4 が「fresh three-axiom kernel replay」「isolated LLM agent」「host-fixed obligation」「proof-preserving definition mutation」を新規性として再主張した場合、Refuto の先行研究と矛盾するため撤回する。
3. **Adder / Paper 2**: Adder またはその後継が `ApproxRefines` / `LatencyRefines` のような誤差添字 refinement 計算、逐次回路の非有界サイクル誤差、latency/deadline/anytime/SR 契約、softmax sensitivity、truncated multiplier/divider feasible region、または `bv_decide` + width-generic induction の回帰ペア bridge を証明した場合、Paper 2 の残存差別化はさらに縮小する。また Paper 2 の adder 証明が Adder の亜種・同型再証明に還元され、bridge パターンが独立した oracle 回帰テスト・監査実測を生まない場合、engineering note に格下げ。
4. **Adder / Paper 2（逆方向）**: Paper 2 が「全幅 RCA/prefix adder の Lean 4 機能的正当性」を新規性として再主張した場合、Adder の先行研究と矛盾するため撤回する。
5. **#74 `ClosureSoundness`**: Refuto の Proposition 8/9 が `CostRefines`/`LatencyRefines` の deadline-window witness 接続や `DeadlineWitnessUnique` 下の survivor 分類定理を既に含む、または #74 の主張が Refuto の separation 定理の単純な再記述に還元される場合、#74 の表現をさらに限定する（現時点では別物で、Lean 契約・コードは変更しない）。

## 7. 推奨・実施する編集

- `docs/novelty_ledger.md`: issue #134 行を追加（Refuto / Adder の判定、照合、撤回・限定、残存主張、falsifier、参照ファイル）。
- `docs/survey_research_agents.md`: `[F18]` Refuto / `[F19]` Adder を §2.1 表・§2.2 に追加し、§2.7 G0 再確認、§5.12 実照合ログ、Cumulative 51 件へ更新。
- `docs/survey_llm_fv_and_approx.md`: §7.1 に P68 Refuto / P69 Adder、§11 に G0 再確認と新規性リスク評価を追加。
- `docs/survey_itp_hardware.md`: `[P19]` Adder / `[P20]` Refuto を §4.3・§8.1 に追加し、N=42 へ更新。
- `papers/agent-audit/main.tex` / `references.bib` / `README.md`: Related Work に Refuto・Adder の段落、Non-claims と Threats を限定、#74 段落の一般原理を先行研究化。
- `papers/approx-refinement/main.tex` / `references.bib` / `README.md`: Related Work に Adder、Scope/non-claims と Limitations の該当箇所を更新。
- **contract.json / blueprint.md は作成しない**（新規マイニングなしの G0 境界再確認。#61/#64/#72/#108 の前例）。Lean 定理・モジュール・registry・claims・数値は変更しない。

## 8. 検証（2026-12-23、main 上で実行）

| コマンド | 結果 | 終了コード |
| --- | --- | --- |
| `python3 papers/check_papers.py` | PASS（全 9 論文 + registry coverage） | **0** |
| `python3 scripts/check_counts.py --strict` | PASS（corpus 1283/2109/102） | **0** |
| `python3 scripts/claims.py check` | PASS（claims: 62） | **0** |
| `python3 scripts/claim_guard.py scan --strict` | PASS（0 findings） | **0** |
| `python3 scripts/audit_stats.py --check` | PASS（60 audited tasks / 302 mutants / 79 indep / 41 crosschecks / 853,317 assertions） | **0** |
| `git diff --check` | 空白エラーなし | **0** |

LaTeX ビルド（overfull hbox）は環境に pdflatex / latexmk / TeX Live が無いため未実行。LaTeX ソースは ASCII のみ、既存の長い `\lean{}` は分割可能な形を維持し、新たな overfull を生む長い URL/識別子は追加しない。commit / push は main 上で本タスクのファイルのみを対象とする。`docs/paper_radar.md`、`research/seeds.jsonl`、`research/logs/seed_digest.md`、`research/logs/auto_refill.jsonl`、`research/paper_drafts/silicon-boundary-x-motif-saturation.md` など他プロセスの dirty/untracked ファイルは触らない。

## 9. UNVERIFIED / 注意

- 両論文の会場・出版社は確認できないため「arXiv 2026」のみ記載（推測で会議名を補わない）。
- Crossref は arXiv DOI（DataCite）を収録しないため両件 404。未検証ではなく、arXiv abs の `citation_*` と OpenAlex `title` / `publication_date` / `authorships` / `ids` で代替照合済み。
- Refuto の実装 `github.com/pae-labs/Refuto` と Adder の Lean proof `github.com/lucamu/pfv-adders-lean` は本文/abs に記載があるが、本 G0 では clone・コード監査・再実行をしていない。論文の数値（74/144, 60/60, 37/51, 21 defects, 0 false alarms; O(n^3), 8.5x, CUDD up to 1024）は著者報告のスナップショットであり、独立再実行による検証はしていない。
- Refuto の GitHub/コードのライブ状態、Adder の proof repo のビルド状態、Zenodo/alphaXiv/arXiv の追加版は確認・変更していない。外部公開・artifact-v1.6/Zenodo/alphaXiv metadata は一切変更しない。
- `2612.30879` の 12/22 radar 保留は OpenAlex 未インデックスによるが、本日の DOI 直接解決・タイトル検索で `W7253820267` が indexed であることを確認。`docs/paper_radar.md` は他プロセス所有のため本タスクでは編集していない。
- 2026-12-23 時点の main 最新コミットは `ce87c41`（Paper 4 audit totals 60/302/79/41/853,317 と corpus counts 1283/2109/102, registry 84 targets を同期済み）。本 G0 は数値・Lean ソースを変更しない。
