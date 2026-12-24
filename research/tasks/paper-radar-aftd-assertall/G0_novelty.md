# G0 再確認 — 論文レーダー 2026-12-22〜24 A 候補 (issue #141): AFTD / AssertALL

- 日付: **2026-12-24 JST**（ライブ API 実行: 2026-12-24 23:11 JST = 14:11 UTC 前後）
- 対象: `docs/paper_radar.md` の 2026-12-22〜24 追記 A 候補 `2612.25922`（AFTD）と `2612.32439`（AssertALL）。
- 作業域: `main` 上の文書・参考文献のみ。**Stage 3 マイニングなし**、`contract.json` / `blueprint.md` / Lean モジュール / 定理数 / registry / claims / artifact リリースは変更しない。#61 / #64 / #72 / #108 / #134 の前例に従い、主張境界の確定・台帳・サーベイ・関連論文の更新でクローズする。
- 判定:
  - **AFTD: 既知先行研究としての記録 / REFORMALIZATION**（新規性主張は追加せず、過大な主張を撤回・限定）。**DUPLICATE ではない**（SilicaMine の或るタスクの定理を同じ定義で再証明したものではなく、自律形式化パイプラインと監査ゲートの先行研究）。
  - **AssertALL: 既知先行研究としての記録 / REFORMALIZATION**（同上）。**DUPLICATE ではない**（SilicaMine の RTL link 定理の同型再証明ではなく、Lean 仕様・モデル・refinement 証明 + 生成 SVA + モデル検査 + bridge theorem という別アーキテクチャの産業ケーススタディ）。
  - 両件ともマイニング不要。

## 1. ライブ API 照合ログ（2026-12-24 JST / 2026-12-24 UTC）

| URL | 目的 | 状態 |
| --- | --- | --- |
| `https://arxiv.org/abs/2612.25922` | AFTD の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments / DOI | **VERIFIED**（HTTP 200, 42,225 bytes） |
| `https://arxiv.org/html/2612.25922v1` | AFTD 本文（§1–§8、Appendix A–N、Table 1–14、数値・ゲート・faithfulness 監査・限界）の確認 | **VERIFIED**（HTTP 200, 1,028,911 bytes） |
| `https://arxiv.org/pdf/2612.25922` | AFTD PDF の取得（本文確認は HTML と併用） | **VERIFIED**（HTTP 200, 3,202,557 bytes） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.25922` | AFTD の OpenAlex メタデータ | **VERIFIED**（HTTP 200、`W7252632365`、publication_date 2026-12-16、created 2026-12-17、updated 2026-12-24、著者 5 名、type preprint） |
| `https://api.openalex.org/works?filter=doi:10.48550/arXiv.2612.25922` | AFTD の DOI フィルタ照合 | **UNVERIFIED (transient HTTP 504)**。直後の `works/https://doi.org/...` と exact-title 検索で `W7252632365` を再確認しており、未検証扱いではない |
| `https://api.openalex.org/works?filter=title.search:AFTD%20Open%20Programme%20Auto-Formalizing%20Theoretical%20Domains&per-page=3` | AFTD のタイトル検索（exact title） | **VERIFIED**（HTTP 200、count 1、同 `W7252632365`） |
| `https://api.openalex.org/works?search=AFTD%20An%20Open%20Programme%20for%20Auto-Formalizing%20Theoretical%20Domains&per-page=5` | AFTD の broad search（突合） | **VERIFIED**（HTTP 200、count 7、先頭が同 `W7252632365`、他 6 件は無関係） |
| `https://api.datacite.org/dois/10.48550/arXiv.2612.25922` | AFTD の DataCite 照合（Crossref 404 の代替） | **VERIFIED**（HTTP 200、title / creators 5 名 / publisher arXiv / created 2026-12-17、updated 2026-12-18、preprint） |
| `https://api.crossref.org/works/10.48550/arXiv.2612.25922` | AFTD の Crossref 照合 | **UNVERIFIED（DataCite DOI のため HTTP 404, 19 bytes。未検証扱いではない；arXiv abs + DataCite + OpenAlex で照合済み）** |
| `https://arxiv.org/abs/2612.32439` | AssertALL の `citation_title` / `citation_author` / `citation_date` / `citation_abstract` / Subjects / Submission history / Comments / DOI | **VERIFIED**（HTTP 200, 41,097 bytes） |
| `https://arxiv.org/html/2612.32439v1` | AssertALL HTML の取得試行 | **NOT AVAILABLE（HTTP 404, 6,399 bytes）**。代わりに PDF 全文（8 page）を取得 |
| `https://arxiv.org/pdf/2612.32439` | AssertALL PDF 全文（§I–§VII、Table I–IV、参考文献、Limitations）の確認 | **VERIFIED**（HTTP 200, 140,377 bytes、8 pages、PDF metadata Author = Yu Zeng, Todd Swanson、Title 一致、CreationDate 2026-12-19） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.32439` | AssertALL の OpenAlex メタデータ | **VERIFIED**（HTTP 200、`W7253982760`、publication_date 2026-12-19、created 2026-12-23、updated 2026-12-23、著者 2 名、type preprint） |
| `https://api.openalex.org/works?filter=doi:10.48550/arXiv.2612.32439` | AssertALL の DOI フィルタ照合 | **VERIFIED**（HTTP 200、count 1、同 `W7253982760`） |
| `https://api.openalex.org/works?filter=title.search:Compositional%20RTL%20Verification%20with%20Theorem%20Proving%20and%20Model%20Checking&per-page=3` | AssertALL のタイトル検索（exact title） | **VERIFIED**（HTTP 200、count 1、同 `W7253982760`） |
| `https://api.openalex.org/works?search=Compositional%20RTL%20Verification%20with%20Theorem%20Proving%20and%20Model%20Checking&per-page=5` | AssertALL の broad search（突合） | **VERIFIED**（HTTP 200、count 938、先頭が同 `W7253982760`、他は無関係。一般語のため broad search は非特異） |
| `https://api.datacite.org/dois/10.48550/arXiv.2612.32439` | AssertALL の DataCite 照合（Crossref 404 の代替） | **VERIFIED**（HTTP 200、title / creators 2 名 / publisher arXiv / created 2026-12-22、updated 2026-12-22、preprint） |
| `https://api.crossref.org/works/10.48550/arXiv.2612.32439` | AssertALL の Crossref 照合 | **UNVERIFIED（DataCite DOI のため HTTP 404, 19 bytes。未検証扱いではない；arXiv abs + DataCite + OpenAlex で照合済み）** |

照合の整合性:
- AFTD: arXiv abs の `citation_title` = OpenAlex `title` = DataCite `title` = HTML タイトル。著者順も Xinrun Wang, Chang Yang, Shiji Xing, Runsheng Yu, Bo Li（5 名）で一致（DataCite は姓・名形式 `Wang, Xinrun` 等）。OpenAlex の所属は Singapore Management University / Hong Kong Polytechnic University / Hong Kong University of Science and Technology で HTML 冒頭の所属と一致。会場は確認できないため「arXiv 2026」とだけ記載する。
- AssertALL: arXiv abs の `citation_title` = OpenAlex `title` = DataCite `title` = PDF タイトル。著者順も Yu Zeng, Todd Swanson（2 名、所属 Amazon）で一致。arXiv Comments と PDF 1 ページ目に **Accepted for presentation at DVCon U.S. 2027 / Preprint. Accepted for presentation at DVCon U.S. 2027** と明記。本文・abs に公開 artifact / コード URL は確認できない（`github` / `zenodo` 等の記載なし）。したがって Lean 定理・生成器・ケーススタディの公開物は本 G0 では確認していない。
- 12/22 radar の AssertALL 保留理由「OpenAlex でタイトル一致 0.44（< 0.85）」は、本日の DOI 直接解決・DOI filter・exact-title filter では再現しない。OpenAlex `W7253982760` は now indexed（created_date 2026-12-23）。broad title.search は一般語のため 938 件ヒットするので、現在の同定は DOI と exact-title filter（count 1）による。12/22 当時の index 遅延と整合するが、当時のスコア自体は再取得していない（**現在は解消済み**として扱う）。

## 2. 書誌ファクト（VERIFIED）

| 項目 | AFTD | AssertALL |
| --- | --- | --- |
| arXiv | `2612.25922v1` [cs.LO; cs.AI] | `2612.32439v1` [cs.LO; cs.AR] |
| 正式タイトル | *AFTD: An Open Programme for Auto-Formalizing Theoretical Domains* | *Compositional RTL Verification with Theorem Proving and Model Checking* |
| 著者 | Xinrun Wang, Chang Yang, Shiji Xing, Runsheng Yu, Bo Li（5 名） | Yu Zeng, Todd Swanson（2 名、Amazon） |
| 投稿日・版 | **2026-12-16**（v1, 16 Dec 2026）。abs Comments: 69 pages, 14 figures, 15 tables. Preliminary report | **2026-12-19**（v1, 19 Dec 2026）。8 pages。**Accepted for presentation at DVCon U.S. 2027** |
| OpenAlex | `W7252632365`（publication_date 2026-12-16、created 2026-12-17、updated 2026-12-24、preprint） | `W7253982760`（publication_date 2026-12-19、created 2026-12-23、updated 2026-12-23、preprint） |
| DataCite | `10.48550/arXiv.2612.25922`（created 2026-12-17、updated 2026-12-18） | `10.48550/arXiv.2612.32439`（created/updated 2026-12-22） |
| Crossref | HTTP 404（DataCite のため） | HTTP 404（DataCite のため） |
| 会場 | 確認できず → **arXiv 2026** | **DVCon U.S. 2027**（abs Comments + PDF 記載） |
| コード / artifact | HTML 冒頭に Code: `github.com/rainwangphy/aftd`、Website: `rainwangphy.github.io/aftd-platform/` の記載あり（本 G0 では未 clone・未監査） | abs / PDF に公開コード・artifact URL の記載なし（本 G0 では未取得） |

## 3. 本文から確認した主張・手法・スコープ

### 3.1 AFTD（arXiv abs + HTML 全文で確認）

- **システム**: 毎日新しい論文を読み（主に theoretical computer science と economics）、論文が提示する open problem を列挙し、自ら問いを立て、Lean 4 で述べ、証明できるものを証明し、Lean が受理したものを公開する自律エージェント。安価なモデルが終日働き、フロンティア coding agent（Claude Code / Codex）が判断を要する作業を担い、その間に決定的コードが入る。lightweight / frontier の二層と model の report を信じない write path が設計原理。
- **設計原理**: 「**no model's report decides what a proof assistant can decide**」。Lean は (i) 文が証明されたか反証されたか、(ii) 長期 campaign が進んでいるか（blueprint が名指しした bottleneck 文を Lean が証明したか）、(iii) システムが自 prover policy に加えた変更を採用するか（凍結 150 文ベンチマークを time-travel replay し Lean が証明数を判定、held-out split で悪化なし）を裁定する。abstract はこの 3 点を明示。
- **ゲートと faithfulness（inspection）**:
  - 書き込みは単一 write path を通り、ゲートはコード。Lean ゲートは clean offline `lake build` と `#print axioms`（`propext`, `Classical.choice`, `Quot.sound` のみ許可、`sorry`・独自 axiom 拒否）。インタラクティブ REPL で受理された 128 証明が offline build で拒否された。依存グラフは Lean が報告するものを使用（証明テキストから読むと 1,170 edges / 795 modules が誤りだった）。
  - **Faithfulness gate**（Appendix C）: Lean は signature に合う証明だけを検査し、signature が English/source の意味と一致するかは検査しない。blind な Lean→English 読みと English→Lean 再形式化の**双方向 round trip** を行い、可能な範囲で Lean probe（definitional tier / search tier + control）が同値を判定、判定不能ならモデルが判定。1,762 文を mismatch、50 文を vacuous として差し戻した。round trip 記録 10,036 件のうち Lean が同値を決めたのは 3,803 件、残りはほぼモデル判定。round trip は Lean と agent の English の一致を見るもので source との一致は見ず、上位結果は source と手で照合した。
  - その他の機械的検査: 矛盾/自明/重複の probe（`exact?` 等）、命名の嘘の機械拒否、memory（失敗の再試行抑止）、provenance ラベル（formalization / original / erratum / lemma / imported Lean）と commit pin + source 照合。基準線・axis・delta を必須にし、Referee が significance / novelty / depth / tractability を採点。significance は agent の評価 + 著者の監査で、分野の研究者による blind 評価は未実施。
- **数値（abstract / §7 / Table 3–7・HTML 本文で確認）**:
  - **2026-10-04 から 2026-12-15 の 73 reading days に、AFTD が述べた 10,754 定理を Lean が受理**（Codex 5,399、cheap tier 3,719、Claude Code 1,636）。これは abstract の記述と一致。ライブラリ全体は 2026-12-16 時点で **24,113 proved declarations / 136,975 dependency edges**、うち AFTD が述べたもの 17,052（**11,142 theorems** = 9,160 lemmas + 1,257 formalizations + 714 original results + 11 errata、ほか definitions/structures/inductive types）、外部 import 7,061。したがって「10,754」は期間内受理数、「11,142」は cutoff 時点の AFTD 由来 theorem 総数であり、矛盾ではない。
  - Open problem list は 3,736 entries。**論文が提示した open problem のうち 69 を Lean が決着**、**自ら提示した問題のうち 48 を決着**（合計 117 settled）。radar / issue の「69 open problems」は論文由来分のみで、48 の自問解決を落としている（誤りではないが不完全）。
  - approved short papers は 215 件（low 81 / medium 129 / top 5）。top の第 1 は Shukla の Vietoris–Rips complex の collapsibility 予想の解決。errata 11 件は 7 論文の誤りを反証。campaign は agent 自身の進捗判断では最初の 15 件が 0 達成、Lean が bottleneck 証明で判定し goal を一般文に限った後の 25 件中 14 件が解決。prover policy の自己編集は 1 件判定され、候補が開発 70 中 41 対 現行 44 で棄却（2 件目は void run）。memory は 62,976 attempts（38,368 は計算実験）。
- **スコープ・非主張（本文・Appendix N）**:
  - 対象領域は theoretical computer science, game theory and economics, physics, number theory, optimization, logic and foundations, probability and statistics。ハードウェア / RTL / SystemVerilog / 回路 / systolic / 数値誤差・近似仕様・丸め・飽和・燃料・WCET は扱わない（HTML 全文を hardware/RTL/Verilog/circuit/rounding/error bound 等で検索しても該当なし）。
  - faithfulness round trip は Lean と agent の English の一致であり source との一致は未自動化。Lean equivalence probe は shallow 文中心。round trip は frontier agent の初期文では未実施分が残る。blind field evaluation なし、二層・memory・campaign の ablation なし、cost per result 不明、tier の意義評価は agent + 著者で blind 研究者評価なし。
  - **AFTD が持たないもの**: SilicaMine G4 の contract lint、タスクごとのコンパイル必須 vacuity witness、実装 semantic mutant を全件 Lean で落とす集計、reviewer-authored independent mutants、41 件の exact-arithmetic crosscheck、ハードウェア×定量誤差仕様（`∀ W` / `∀ t`, MXFP8 scale, rounding/saturation）。ただし AFTD も faithfulness round trip 内で vacuous 判定を行い、`exact?` による triviality probe と矛盾仮定/自明述語の検査を持つ。**「vacuous/trivial の検査一般」や「kernel 受理 ≠ faithful」の提起自体は今回さらに先行研究化する**（Refuto と併せて）。

### 3.2 AssertALL（arXiv abs + PDF 全文で確認）

- **問題**: LLM が SystemVerilog Assertions (SVA) を速く大量に書くため、sign-off の「assertion は complete か」が難しくなった。既存の COI / formal-core coverage、bounded proof depth、mutation / bug hunt はすべて書かれた property set を事後評価するだけで complete を証明しない。
- **フロー**（§III, Fig. 1）:
  - LLM agent（**Claude Code with Claude Opus 5.5**）が Lean で (i) block の**functional specification**（入力履歴から許される出力履歴を返す pure function、clock / FIFO / timing なし）、(ii) RTL に沿う **design-faithful model**（RTL submodule ごとに 1 module、状態名は RTL register 名、action は condition / state update / output）、(iii) model が specification を refine する **Lean proof** を書く。Lean kernel が全 step を検査し、標準公理のみ・未証明なし。エンジニアは **specification と signal map のみ**をレビューする。
  - **design-independent generator** が proved model から per-clock SVA（register / output / action ごと）と covers を機械生成。設計固有の入力は signal map（RTL register と model state field、port handshake と event の対応）のみ。port event は port wire 上のみで定義。
  - commercial model checker（**Synopsys VC Formal**）が生成 SVA を shipping RTL 上で証明。
  - **bridge theorem**: Lean で一度だけ任意の design-faithful model と signal map に対して証明されるとされる。RTL の reset 後 state が model init と一致し、生成 SVA が全 clock で成り立てば、RTL の next state / output は model と一致し、したがって RTL の port behavior は specification に許される。局所な model-checking obligation 群を block-level guarantee に合成する（obligation と SVA は 1 対 1 ではない）。obligation に SVA がないと script が失敗。
  - **liveness**: design-independent no-hang theorem を Lean で一度証明し、neighbour fairness・RTL の progress SVA・model の progress measure の 3 条件から「accepted instruction は eventual に終わる」を導く。block では生成 liveness check が RTL 上で走り hang する historical bug を検出したが、**model 側の liveness 証明は still in progress**（本文明記）。
  - **link safeguards**（Table I）: obligation ledger（FV status を tool result から読み checker/RTL fingerprint に紐付け、bounded obligation は定理の named assumption に）、empty-box guard（assumption / port-event 定義が internal RTL signal を読まない）、port inventory（output 無検査 / input 未使用の検出）、over-constraint check（input assumptions のみで再証明 + active assumptions audit + traffic cover）、translation validation（生成 SystemVerilog と prover の評価を 6,000 input vectors で比較）。
- **ケーススタディ**（§IV–V）:
  - 対象は production tensor engine の **14-module data-routing block**（約 190 word-level registers、21 output ports、3 configurations）。既存の mature hand-written suite は 21 checker instances / **482 assertions**、生成 suite は **182 assertions**（180 correctness + 2 performance diagnostics）。同じ FV configuration に追加比較。VC Formal、2 licenses、1 時間 proof budget。
  - 結果は 1 configuration 中心（他 2 つは ±3 ポイント以内、historical bug は 3 configuration 合計）。
  - **bridge obligation 128 件**: proven 63、by construction 19、bounded (named assumption) 46、failed/missing 0。bounded のうち 44 が required depth を満たし、最深 2 FIFO は depth 16 対 required 17–22。SVA レベルでは 180 correctness assertions 中、proven 86、bounded 92、vacuous 2（performance diagnostics 2 は別）。
  - **formal core**: generated suite 65% vs hand-written 53%（functional registers、bounded cores depth 12）、combined 66%。assertions は半分未満。core 外の register は説明可能で「no register unexplained」。
  - **mutation / FTA**（VC Formal Formal Testbench Analyzer）: 2,640 RTL/connectivity faults から assertion/cover code の 497 を除外し **2,143 faults** を評価。**generated 91.8% vs hand-written 89.3%**、combined 91.9%（radar / issue の 92% / 89% は四捨五入）。generated の未検出 176 件は equivalent 108 + don't-care 5 + bound 外/unreachable 40 + 説明不能 23。23 件は手動で個別 formal 再実行し全件 11 clock / 70 秒以内に検出（既存環境では 14 件、残り 9 件は既存環境が生成しない入力）。「no unexplained miss」を主張。
  - **historical bug replay**: 2025-12 から 2026-10 に修正された 24 bug（21 fix commits）を逆注入し **23/24 を検出**。未検出 1 件は異なる parameter の連続 2 load が必要で bound より深く、正しい RTL で proven だった 6 assertion が証明不能になる間接痕のみ。
  - **新規発見**: counter overflow による hang、ISA document の矛盾、既存 testbench input model の欠陥、既存 environment の over-constraint、先行 RTL release の sub-unit bug。
- **限界・信頼境界（§VI, §V.F）**:
  - Bounded results が多い（既存環境で generated suite は 182 中 75 proven 対 hand-written 482 中 339 proven、182 は correctness 180 + perf 2 で本文の数え方に幅があるが PDF の記述をそのまま記録）。coverage は bounded cores。
  - Trusted parts: specification（**6 箇所で RTL 以外に独立した source がない**）、signal map、**generator（6,000 vectors で validated だが proved ではない）**、model checker。input assumptions は block-level では仮定のみ（cluster-level simulation でのみ検査）。reset は time 0 に一度だけ。
  - bridge theorem は「modelifies / SVA holds」の安全性合成であり、specification の忠実性・signal map の正しさ・generator の正しさ・model checker の正しさは仮定/信頼。liveness は model 側証明が未完了。公開 artifact / Lean 定理文 / generator のコードは paper / abs からは確認できない。
- **Radar / issue 記述との突合**:
  - 著者・投稿日・DVCon U.S. 2027・14-module tensor engine・「LLM agent が Lean で spec / faithful model / model satisfies spec の証明を書く」「design-independent generator が per-clock SVA を出力」「生成全 SVA が RTL で成り立てば RTL の port behavior は spec で許されるという machine-checked bridge theorem で局所モデル検査を block guarantee に合成」は abs / PDF と一致。
  - 数値「変異検出 92%（手書き 89%）」「formal core 65%（手書き 53%）」は四捨五入として一致。正確な値は **91.8% / 89.3%**、**65% / 53%**、assertions 182 vs 482。radar は「変異検出」と略記するが、本文は FTA による functional mutation / fault detection であり、formal core は functional registers の coverage。
  - 注意点: bridge theorem の「machine-checked」は Lean で証明されると本文が述べるが、論文には Lean 定理文・コード実体・公開 artifact はなく、SVA 自体の正しさは商用 model checker、generator は validated only、spec / signal map は人手レビュー、input assumptions / bounded proof / reset 前提がある。したがって **spec に対する相対的な SVA 網の完全性の主張**であり、spec の外部忠実性や RTL↔Lean semantic link の無条件証明ではない。Paper 4 / Paper 7 の主張境界はこの点まで含めて限定する。

## 4. 先行研究表（API / 本文裏取り済み、新規性主張なし）

| 先行研究 | 裏取り | 既出の主張・手法 | SilicaMine との重なり・差 |
| --- | --- | --- | --- |
| **AFTD** `2612.25922` | abs + HTML 全文 + PDF + OpenAlex `W7252632365` + DataCite **VERIFIED** | 論文を読み open problem を列挙・自問を生成し Lean 4 で述べ証明する継続自律エージェント。model report を信じず Lean が proof / refutation / campaign bottleneck progress / prover policy 自己編集（凍結 bench replay）を裁定。clean offline build + 3 標準公理 axiom check + Lean 報告依存グラフ + 漏洩防止の単一 write path。blind 双方向 Lean↔English faithfulness round trip + Lean equivalence probe（control 付き）+ vacuous/mismatch 差し戻し + triviality/duplicate probe + 命名検査 + provenance/commit pin + memory。10,754 定理（73 日）、24,113 declarations、open problem 69+48 解決、215 approved papers。 | **Paper 4 に直撃**。「自律パイプライン（発見と Lean ゲート）」「モデル報告ではなく Lean がプロセスを裁定」「kernel 受理 ≠ 公開主張の忠実性、faithfulness は検査」「blind 双方向 round trip + Lean 等価判定」「矛盾・自明・重複検査」「長期 memory / provenance / dependency DAG」「二層の役割分離」は先行研究。ハードウェア×定量誤差仕様・contract lint・コンパイル必須 vacuity witness・実装 mutant 全 kill 集計・exact-arithmetic crosscheck は持たない。数学形式化であり RTL / SVA / WCET なし |
| **AssertALL** `2612.32439` | abs + PDF 全文 + OpenAlex `W7253982760` + DataCite **VERIFIED** | LLM（Claude Code Opus 5.5）が Lean で functional spec・design-faithful model・model refines spec 証明を書き、generator が proved model から per-clock SVA + covers を生成、commercial model checker が shipping RTL 上で SVA を証明、Lean bridge theorem が「全生成 SVA が成り立てば RTL port behavior は spec に許される」を述べ局所 obligation を block guarantee に合成。14-module production tensor engine（3 config）、182 vs 482 assertions、formal core 65% vs 53%、FTA 2,143 faults 検出 91.8% vs 89.3%、historical 23/24、128 obligations（63 proven/19 by construction/46 bounded/0 failed）、5 safeguards、6,000-vector translation validation。 | **Paper 7 と Paper 4 に直撃**。Paper 7: LLM が書く Lean RTL refinement proof、「machine-checked bridge theorem」による RTL↔仕様接続、局所モデル検査結果の合成的な block 保証、SVA 生成と model checking、hardware functional coverage / mutation 評価が先行。Paper 4: mutation / fault detection と formal-core coverage による property suite 評価、SVA 網の completeness を bridge theorem で説明する設計、生成 SVA の非空虚性 cover、signal-map / generator / assumptions の TCB 明示は先行。AssertALL は Lean で RTL transition system を翻訳/記述して protocol library に転送せず、width-symbolic / external pinned RTL / cost / WCET / ∀t liveness 完備 / four-state X / exact-arithmetic crosscheck は持たない。Lean 定理・artifact は未公開 |
| Refuto `2612.29792` / Diffo `2612.15219` / claimcheck `2610.17358` / LAIF / SpecBridge / ProofLoom / Turing Agent / Paper2Lean / VeriTile / Axilicon / LeanHardware | 既存 G0・サーベイ **VERIFIED** | kernel 受理 ≠ faithful、reading 検査、transfer problem、差分監査、role separation、vacuity、RTL→Lean lean link、multi-level refinement、Yosys 等 | 既に Paper 4 / 7 / 3 / 8 の広い手続き主張は撤回済み。AFTD は「自律パイプライン + Lean をプロセスゲート + 双方向 faithfulness round trip + memory/provenance」を追加し、AssertALL は「LLM 仕様/モデル/refinement 証明 + 生成 SVA + Lean bridge theorem + model checking 合成 + mutation 評価」を追加する。冗長な新規性主張を残さない |
| 既存ハードウェア SVA / mutation / formal coverage 文献（AssertALL の [1]–[11]: Feng 2017, Anand 2021, Kim 2014, Tripathi 2016, Reid CAV 2016, Xing ICCAD 2022, Rtl2lean 2607.16855, Seligman DVCon 2024, 等） | AssertALL 本文引用（二次引用、本 G0 では個別再照合せず） | COI / formal-core coverage、bounded proof sign-off、mutation / break-the-testbench、intent/property generation、compositional verification、Rtl2lean | mutation / coverage / bounded sign-off は業界標準の既存評価軸。AssertALL の「machine-checked bridge」はその評価軸を置き換えるものではなく、spec 相対の completeness を主張する新形式。Paper 4 / 7 は「mutation 評価一般」を新規性にしない |

## 5. Paper 別の影響・撤回すべき主張・残存差別化軸

### 5.1 Paper 4 `agent-audit`（G4 監査・自律パイプライン）

- **重なる点（撤回・限定する主張）**:
  - **自律エージェントが継続的に問題を選び Lean で形式化・証明するパイプライン**、および **Lean を process の唯一の裁定者にする設計**（proof/refutation、campaign の bottleneck 進捗、prover 自己編集の採否を Lean 判定）は AFTD が先行。Paper 4 の「LLM が数学を自律的に発見するとは主張しない」という Non-claim は維持しつつ、introduction / Contributions の「this paper adds machinery...」「role and gate protocol」を新規性として読ませない。Lean kernel を evaluator にする生成/評価分離、単一 write path、offline build + 標準公理 axiom check は先行研究。
  - **kernel 受理 ≠ 公開主張との忠実性**、**faithfulness は proof ではなく inspection / check**、**blind 双方向 Lean↔English round trip + Lean equivalence probe（control 付き）+ vacuous/mismatch 差し戻し**、**矛盾仮定・自明述語・重複・triviality probe**、**モデル自己申告に頼らない依存関係**、**命名と内容の一致検査**は AFTD（および既存の Refuto / claimcheck 等）が先行。Paper 4 は faithfulness を自動化していないことを既に明記しているが、AFTD を「既存の二方向 round trip 実装」として Related Work / Threats に明記し、round trip の Lean 等価判定が shallow 中心で source 忠実性ではない AFTD 自身の限界も対比として書く。
  - **長期にわたる memory / 失敗記録 / provenance / dependency DAG / 外部 import の commit pin と source 照合**は AFTD が大規模に先行（62,976 attempts、24,113 declarations、136,975 edges、provenance ラベル）。Paper 4 の「durable-memory design」は memory / DAG / provenance という一般原理を新規性にせず、**contract / blueprint / skeleton / lemma index / proof_log という G0–G5 の具体ファイル束と G4 実測**に限定する。
  - **安価モデルとフロンティア agent の役割分担・決定論コードの介在**という二層/役割分離は、既存の ProofLoom / Turing Agent / Paper2Lean 等に加え AFTD でも明示。役割分離・tier 分け自体を新規性にしない。
  - **ハードウェア sign-off における mutation / fault detection と formal-core coverage、非空虚性 cover、SVA 網の完全性を bridge theorem で担保する設計**は AssertALL が先行。Paper 4 は「hardware の mutation / completeness を初めて機械検証した」等と読ませない。G4 の「semantic mutant が全件 Lean で落ちること」は AssertALL の FTA（商用 model checker が SVA で fault を検出）や formal-core coverage とは検査対象・手段が異なるが、**mutation による仕様評価・coverage 指標一般は既存の sign-off 実務**として引用する。
- **残存差別化（維持）**:
  - **ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`, MXFP8 共有指数, rounding/saturation, systolic/approx datapath）**という設定と、そのための **実行可能 G4 監査の実測**: 60 tasks、60/60 contract lint + 60/60 コンパイル必須 vacuity witness、302/302 logged semantic mutants killed、79 reviewer-authored in log（ディスク上 82 `indep_` ファイルの注記含む）、41 exact-arithmetic cross-checks（853,325 assertions）、vacuity wall 1.19–423.13 s。数値・Lean・contract は変更しない。
  - G4 は **契約ごとの vacuity witness コンパイル + 実装 mutant の Lean 拒否 + exact-arithmetic crosscheck** の三点セットであり、AFTD の数学形式化向け round-trip/triviality 検査や AssertALL の商用 model checker による SVA 網とは対象も実行体も別。ただし一般手法（mutation / separation / vacuity 検査 / faithfulness round trip）の新規性は主張しない。
  - **外部 faithfulness は未自動化**という Threat は維持。AFTD の round trip は Lean と agent の English の一致に留まり source 忠実性ではなく、Lean equivalence は 10,036 件中 3,803 件どまりで残りはモデル判定、blind field 評価も未実施という AFTD 自身の限界を引く。Paper 4 の「faithfulness を自動化していない」は相対的にさらに明確になる。
- **更新するファイル**: `papers/agent-audit/main.tex`（Non-claims、Contributions の限定、Related Work に AFTD / AssertALL の段落、Threats の faithfulness 節に AFTD の二方向 round trip の事実と限界）、`papers/agent-audit/references.bib`（`wang2026aftd`, `zeng2026assertall`）、`papers/agent-audit/README.md`（Scope/non-claims）。

### 5.2 Paper 7 `rtl-link`（machine-checked RTL link / SVA 合成 / コスト）

- **重なる点（撤回・限定する主張）**:
  - **LLM が Lean で RTL の spec・design-faithful model・model refines spec の証明を書くこと**、**proved model から per-clock SVA を生成し commercial model checker が RTL 上で証明すること**、**Lean の machine-checked bridge theorem が局所モデル検査結果を block-level の RTL port behavior 保証へ合成すること**、**生成 SVA の非空虚性 cover と mutation / formal-core coverage で property suite を評価すること**は AssertALL が先行。Paper 7 は「machine-checked RTL link」「RTL と仕様の橋渡しを Lean で証明」「LLM に Lean RTL/refinement 証明を書かせる」「局所検証の合成的 guaranteed completeness」を一般形で新規性にしない。
  - 特に Paper 7 の「Differentiation」と「Related Work」で、AssertALL を **LeanHardware と並ぶ近い隣接研究**として明記する。AssertALL は実運用の production tensor engine 14 modules、hand-written suite 482 assertions との比較、FTA 2,143 faults、historical 23/24、bridge 128 obligations を持つ産業ケーススタディであり、Paper 7 より大きい block を扱う。したがって「LLM を使った大規模 RTL の Lean 仕様化」「model checking と定理証明の合成」を Paper 7 の新規性として書かない。
  - Paper 7 の `spec_blindspot`（Shallow mutation → survivor → 新規 kernel-checked protocol theorem の反復ループ）についても、AssertALL が FTA mutation で未検出 fault を分類・説明し 23 件を個別 formal 再実行で検証しているため、「mutation を使って仕様の穴を探す」という一般原理は既存。Paper 7 の差別化は **生存 mutant を Lean の抽象 protocol 定理へ変換し、kernel で受け入れられるまで閉じるループ**と、その具体的な `rtl-link` モジュール（既存 `spec_blindspot` の記述も「mutation による blind-spot 探索一般」ではなく Lean 定理合成閉ループに限定する）に絞る。
- **残存差別化（維持）**:
  - **Lean ネイティブの shallow RTL transition system (`Rtl`) と、手書き転写または Yosys 生成ネットリスト（`YosysSkid`, `YosysFifoParamLink`, `YosysArbiter`, `PpcArbiterGeneric`, 外部 OpenTitan `prim_fifo_sync`, `prim_arbiter_ppc`, `prim_fifo_async`）からの machine-checked link**。AssertALL は RTL を Lean に翻訳せず、SVA の model-checking obligation + bridge theorem で接続し、generator は 6,000 vectors で validated only、spec の 6 箇所は RTL 以外に独立 source なし、signal map は人手、model checker と input assumptions を信頼する。Paper 7 は Lean 内のモデル・出力・不変条件・trace 定理と、公開 artifact / 実コミット pin、OpenTitan shim、Yosys 画像 SHA を明示する。
  - **幅・深さ・requester 数のパラメータ化（∀W / ∀N、symbolic width lift、sampled depth schema、∀N kernel API）と抽象 protocol library への転送**。AssertALL は 1 block の functional spec/model ごとの proof と SVA 生成で、再利用可能な抽象 protocol library への転送や ∀W/∀N の Lean 定理を持たない。Paper 7 の protocol invariant / liveness / starvation transfer、∀N `PpcArbiterGeneric`、width-symbolic generation は残る。
  - **定量 cost 層**: exact AXI4-Lite write cost `1 + skew`、sharp WCET 2、`axi_write_no_const_latency` の不可能性、`CostRefines` / `LatencyRefines` の分離。AssertALL はサイクルコスト・WCET・latency 関係を一切扱わない（pure functional spec は clock を持たず、model の refinement と SVA completeness が主眼）。
  - **four-state / X 境界・pinned external RTL の実装詳細・Yosys emitter の拒否規則**は AssertALL になく、既存 Paper 8/9 と合わせて残る。Paper 7 は **Lean kernel が唯一の受け入れゲート**で、SVA の正しさを商用 model checker に委ねる AssertALL と TCB の形が異なる（ただし Paper 7 も Yosys・転写・shim を信頼する）。
- **更新するファイル**: `papers/rtl-link/main.tex`（Differentiation に AssertALL 追記、Related Work に AssertALL 段落と Paper 7 の差分、必要なら Scope/Limitations の境界文言）、`papers/rtl-link/references.bib`（`zeng2026assertall`）、`papers/rtl-link/README.md`（Scope/non-claims）。

### 5.3 他論文・タスクへの影響

- **Paper 1 `mxfp8-accelerator` / Paper 2 `approx-refinement` / Paper 5 `mx-scale-gap`**: AFTD は数学形式化の自律パイプライン、AssertALL は RTL functional verification の SVA/bridge であり、MXFP8 共有指数・量子化誤差理論・近似回路の誤差限界・softmax / truncated divider の主張とは直接重ならない。既存主張は変更しない（参考文献追加もしない）。
- **Paper 3 `protocol-library`**: AssertALL の functional specification は block ごとの pure function であり、再利用可能な `∀ N` / `∀ AddrW DataW` protocol library、bounded-gap latency、CDC、four-state X ではない。Paper 3 の protocol 定理群と拡張主張は直接置き換えない。既存主張は変更しない（AssertALL は Paper 7 の Related Work 経由で参照）。
- **Paper 8 `xfree-semantics` / Paper 9 `silicon-boundary-x`**: AssertALL は two-state / functional spec + SVA model checking で X/Z・four-state・reset sequence を扱わず（reset は time 0 一度）、AFTD は形式数学。既存主張は変更しない。
- **#74 `ClosureSoundness` / #77 crosscheck audit**: AFTD / AssertALL は `CostRefines` / `LatencyRefines` の deadline-window witness 接続や crosscheck の SHA/census を置き換えない。数値の混同をしない（AFTD の 10,754 / 24,113 と SilicaMine の 1283/2109/102、AssertALL の 2,143 faults / 182 assertions と SilicaMine の 302 mutants / 853,325 assertions は別物）。

## 6. 分類・falsifier（確実な新規性）

### 分類

- **AFTD: 既知先行研究としての記録 / REFORMALIZATION。DUPLICATE ではない。** SilicaMine の特定タスクの定理を同じ定義で再証明したものではなく、自律形式化・Lean プロセスゲート・二方向 faithfulness round trip・memory/provenance の先行システム。Paper 4 の手続き・自律性・faithfulness 検査・durable memory の新規性を広く限定し、残るのは hardware × quantitative-error 設定と G4 の実行可能監査実測。
- **AssertALL: 既知先行研究としての記録 / REFORMALIZATION。DUPLICATE ではない。** SilicaMine Paper 7 の `rtl*` / `yosys*` 定理を同じ定義で再証明したものではなく、LLM 製 Lean spec/model/refinement proof + 生成 SVA + commercial model checking + Lean bridge theorem の産業フロー。Paper 7 の「machine-checked RTL link / LLM Lean proof / SVA 合成 / mutation 評価」の一般主張を限定し、Paper 4 の「mutation / coverage による property suite 評価」の一般主張を限定する。残る差別化は上記 5.1 / 5.2 の通り。

### Falsifier（これを観測したら残存主張を格下げ・撤回する）

1. **AFTD / Paper 4**: AFTD またはその後継が、ハードウェア × 定量誤差仕様（`∀ W` / `∀ t`, MXFP8 scale, rounding/saturation）に対して contract lint + コンパイル必須の vacuity witness + 全実装 semantic mutant kill + exact-arithmetic crosscheck を適用し、同種の 60-task 実測を報告した場合、Paper 4 の残存差別化は measurement scale / 設定の一部に縮小し、engineering note へ格下げする。また Paper 4 の G4 が実質 AFTD の faithfulness/triviality 検査 + 既存 mutation 実務の wrapper に還元され、独立した `audit_runner` 実測（302/302, 79 indep, 41 crosschecks, 853,325 assertions）が新しい検証信号を生まない場合も格下げ。
2. **AFTD / Paper 4（逆方向）**: Paper 4 が「自律形式化パイプライン」「Lean を process の裁定者にする設計」「blind 双方向 Lean↔English round trip + Lean 等価判定」「矛盾・自明・重複検査」「長期 memory/provenance/DAG」「二層・役割分離」を新規性として再主張した場合、AFTD（＋Refuto / claimcheck / ProofLoom / Turing Agent / Paper2Lean）の先行研究と矛盾するため撤回する。
3. **AssertALL / Paper 7**: AssertALL またはその後継が、公開 artifact と Lean 定理文を伴って、RTL から Lean への実際のモデル/意味論リンク・幅/パラメータ汎用定理・抽象 protocol library への transfer・exact cycle cost / WCET / deadline refinement・four-state X のいずれかを証明し、Paper 7 の残存差別化を置き換えた場合、Paper 7 はさらに縮小し、必要なら engineering note / artifact report へ格下げする。また Paper 7 の `spec_blindspot` 閉ループが、AssertALL 型の mutation 分析や既存 bridge の単純な再記述に還元される場合も格下げ。
4. **AssertALL / Paper 7（逆方向）**: Paper 7 が「machine-checked RTL link」「LLM が書く Lean RTL refinement proof」「生成 SVA + model checking + bridge theorem による合成的 completeness」「LLM 支援ハードウェア検証」を一般形で新規性として再主張した場合、AssertALL（＋LeanHardware / Rtl2lean / Axilicon / eXpect 等）の先行研究と矛盾するため撤回する。
5. **AssertALL / Paper 4**: Paper 4 が「mutation による仕様評価」「formal coverage / fault detection 指標」「SVA / property suite の completeness を proof で担保する設計」を新規性として再主張した場合、AssertALL および既存 sign-off 文献と矛盾するため撤回する。逆に Paper 4 の G4 が「spec 相対の SVA 網の完全性」や商用 model checker の完全性主張と混同された場合も撤回し、Lean contract の vacuity witness + mutant kill 実測に限定する。

## 7. 推奨・実施する編集

- `research/tasks/paper-radar-aftd-assertall/G0_novelty.md`: 本ファイル（照合ログ、事実、先行研究表、Paper 4/7 の撤回・限定・残存差別化、falsifier、非マイニング結論）。
- `docs/novelty_ledger.md`: issue #141 行を追加（AFTD / AssertALL の判定、照合、撤回・限定、残存主張、falsifier、参照ファイル）。
- `docs/survey_research_agents.md`: `[F20]` AFTD / `[F21]` AssertALL を §2.1 表・§2.2 に追加し、§2.8 G0 再確認、§5.13 実照合ログ、Cumulative 53 件（論文 37 + repo 16）へ更新。
- `docs/survey_llm_fv_and_approx.md`: §11.2 に P70 AFTD / P71 AssertALL、§11.3 新規性リスク評価、Cumulative 80 件（論文 71 + repo 9）へ更新。既存 P1–P69 は維持。
- `docs/survey_itp_hardware.md`: `[P21]` AFTD / `[P22]` AssertALL を §4.3 外部証拠（または該当節）・§8.1 文献表に追加し、N=44（論文 22 + repo 22）へ更新。
- `papers/agent-audit/main.tex` / `references.bib` / `README.md`: Non-claims、Contributions の限定、Related Work に AFTD・AssertALL 段落、Threats の faithfulness 節、参考文献、README Scope/non-claims。
- `papers/rtl-link/main.tex` / `references.bib` / `README.md`: Differentiation に AssertALL、Related Work に AssertALL 段落、Scope/Limitations の境界、参考文献、README Scope/non-claims。
- **contract.json / blueprint.md は作成しない**（新規マイニングなしの G0 境界再確認。#61/#64/#72/#108/#134 の前例）。Lean 定理・モジュール・registry・claims・定理数・artifact は変更しない。

## 8. 検証（2026-12-24、main 上で実行）

| コマンド | 結果 | 終了コード |
| --- | --- | --- |
| `python3 papers/check_papers.py` | PASS（全 9 論文 + registry coverage、citations/references/environments/Lean names/counts 整合） | **0** |
| `python3 scripts/check_counts.py --strict` | PASS（corpus 1283/2109/102、不変） | **0** |
| `python3 scripts/claims.py check` | PASS（claims: 62、不変） | **0** |
| `python3 scripts/claim_guard.py scan --strict` | PASS（0 findings、606 files scanned） | **0** |
| `python3 scripts/audit_stats.py --check` | PASS（60 audited tasks of 62; 302/302 mutants killed; 79/79 independent; 41 cross-checks; 853,325 assertions; 2539.7 s vacuity time） | **0** |
| `git diff --check` | 空白エラーなし | **0** |
| `.tex` / `.bib` ASCII 検査 | `papers/agent-audit/{main.tex,references.bib}` と `papers/rtl-link/{main.tex,references.bib}` すべて non-ASCII 0 | **0** |

- 数値の注記: 定理数・モジュール数・registry（1283/2109/102、90 targets）と Paper 4 の 60 tasks / 302 mutants / 79 reviewer-authored / 41 cross-checks は不変。crosscheck assertions は #134 時点の 853,317 から **853,325** に変わっており、これは HEAD `16e1c94`（issue #137 / #140、`yosys-netlist-xshadow` の netlist pin metadata erratum に伴う crosscheck checks 55→63 の +8）を `scripts/audit_stats.py` が反映したもの。Paper 4 本文・表・README と本 G0 の 853,325 は現行 `proof_log.jsonl` / `claims.jsonl` に同期した（旧 #134 行・旧サーベイ節の 853,317 は当時の履歴として維持）。

LaTeX ビルド（overfull hbox）は環境に pdflatex / latexmk / TeX Live が無いため未実行。LaTeX ソースは ASCII のみ、既存の長い `\lean{}` / URL は分割可能な形を維持し、新たな overfull を生む長い URL / 識別子は追加しない（bib の URL は既存 `\url{}` 形式）。`papers/latex_overflow_baseline.json` の Paper 4 / Paper 7 の baseline は 0。commit / push は main 上で本タスクのファイルのみを対象とする。`docs/paper_radar.md`、`research/seeds.jsonl`、`research/logs/seed_digest.md`、`research/logs/auto_refill.jsonl`、`research/paper_drafts/silicon-boundary-x-motif-saturation.md` など他プロセスの dirty/untracked ファイルは触らない。

## 9. UNVERIFIED / 注意

- AFTD の会場・出版社は確認できないため「arXiv 2026」のみ記載（推測で会議名を補わない）。AssertALL は abs Comments と PDF に **DVCon U.S. 2027 accepted** と明記されているためそのまま記載する。
- Crossref は両件とも arXiv DOI（DataCite）を収録しないため 404。未検証ではなく、arXiv abs の `citation_*`、DataCite API、OpenAlex `title` / `publication_date` / `authorships` / `ids` で代替照合済み。
- OpenAlex `works?filter=doi:...25922` は HTTP 504 を 1 回返した。同じ DOI の `works/https://doi.org/...`、exact-title filter、DataCite で `W7252632365` を確認している。AssertALL の 12/22 radar の「タイトル一致 0.44」は現在の API で再現せず、現在は DOI / exact-title filter で一意に解決する（12/22 時点のスコアは未取得、現在の index 済みは確認）。
- AFTD の実装 `github.com/rainwangphy/aftd`、website、AssertALL の Lean 証明・generator・ケーススタディのコードは本 G0 では clone・ビルド・監査していない。AssertALL は paper / abs に公開 artifact URL 自体が確認できない。両論文の数値（AFTD: 10,754 / 24,113 / 69+48 / 215 等、AssertALL: 128 obligations / 182 vs 482 assertions / 65% vs 53% / 2,143 faults 91.8% vs 89.3% / 23/24 / 6,000 vectors 等）は著者報告のスナップショットであり、独立再実行による検証はしていない。
- 外部公開・artifact-v1.6/Zenodo/alphaXiv メタデータ変更は一切行わない。AFTD / AssertALL の arXiv 追加版・コードのライブ状態・OpenAlex の将来の更新も確認・変更していない。
- 2026-12-24 時点の main 最新コミットは `16e1c94`（#70 W=2 pin metadata erratum）。#137 / #140 により `yosys-netlist-xshadow` の crosscheck checks が 55→63 となり、`scripts/audit_stats.py` の合計 assertions は 853,317→853,325（+8）になっている。本 G0 はその現行値を Paper 4 / README / 本 G0 の新規記載に反映したが、定理数・モジュール数・registry・claims・Lean ソース・contract は変更しない。`docs/paper_radar.md` は他プロセス所有のため本タスクでは編集していない。
