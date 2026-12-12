# G0 / scope freeze — issue #77: crosscheck 是正（tooling）

- **日付**: 2026-12-13
- **対象**: issue #77（crosscheck audit remediation）。Stage 1 survey は `gh issue view 77 --comments` の全文を読了（22 本インベントリ、挿入点、5 理由対応、API 照合、verdict を収録）。
- **作業域**: `main` 上の**調査・ドキュメントのみ**。Stage 3 実装、commit / push、ラベル・issue・PR 操作、公開操作、arXiv / Zenodo 版は一切行わない。`docs/novelty_ledger.md` は controller 所有のため触らない。Lean 証明・frozen definition・定理数・corpus・paper text・公開数値は一切変更しない。
- **判定**: **tooling / REFORMALIZATION。新規性主張なし。DUPLICATE ではない。**

## 0. 一文スコープ（freeze）

既存 22 本の `scripts/crosscheck/*.py` に対して、成果物入力の SHA-256 + census pin と **report-only の `discrepancy_class` 追加キー**を後方互換に導入し、audit のゲート判定・定理数・corpus・公開数値を一切変えずに「共有誤読・静かな再定義」の検出可能性を高めるツール改修である。

## 1. クエリログ（URL / status）

Stage 1（#77 comment）の API 照合を再確認し、新規クエリを追記した。

| URL / コマンド | 目的 | 状態 |
| --- | --- | --- |
| `gh issue view 77 --comments` | Stage 1 survey 全文取得 | **VERIFIED**（22 本表・挿入点・5 理由・API・verdict を全文読了） |
| `https://arxiv.org/abs/2612.15219` | Diffo 書誌（v1 2026-12-09 16:06:50 UTC、He / Zhao / Chen、DataCite DOI） | **VERIFIED**（本日再フェッチで `citation_title` / 提出日 / 抄録一致） |
| `https://arxiv.org/html/2612.15219v1` | 5 理由（Table 1）、3 条件（Prop. 3.3）、7 harness checks（Fig. 5）、数値 | **VERIFIED**（Stage 1 通过、本タスクでは再フェッチせず Stage 1 記録を採用） |
| `https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.15219` | OpenAlex `W7250232024` | **VERIFIED**（Stage 1 記録を採用、本日再照合なし） |
| `https://arxiv.org/abs/2610.17358` | claimcheck 書誌（v1 2026-10-12、Amster ら 6 名、3,234 行、+8.2〜9.8 pt） | **VERIFIED**（本日再フェッチで著者・日付・抄録一致） |
| `https://api.crossref.org/works/10.48550/arXiv.2610.17358` | Crossref 照合 | **UNVERIFIED（期待値 404）**: DataCite DOI は Crossref に収録されない。abs + OpenAlex で代替照合済みのため「未検証扱いではない」。 |
| `https://github.com/pae-labs/Diffo` | abs Comments の実装 URL | **UNVERIFIED**: 本タスクでは未フェッチ・未監査（ツール再現実験はしない）。 |
| `PYTHONPATH=$PSP $PY -m scripts.arxiv_helper search "crosscheck formalization auditing" --limit 20` | 新規クエリ（crosscheck × formalization audit の直接先行） | **VERIFIED: 0 hit**（`[]`、exit 0）。零命中は完全性証明ではなく探索範囲内の消極証拠。 |
| `PYTHONPATH=$PSP $PY -m scripts.arxiv_helper search "differential auditing formalization" --limit 20` | 新規クエリ（diffo 系統の再発見） | **VERIFIED: 20 hit、#1 = `2612.15219`**（exit 0）。crosscheck 新規性を主張できないことを裏付け。 |
| OpenAlex `agent_search` / Semantic Scholar | 補助検索 | **注意維持**: OpenAlex は 429 が出ることがある（本日は未実行）、S2 は API key なし（`E_CONFIG`）。代替として arXiv abs / arxiv_helper を使用。 |

（`PSP = $HOME/.config/opencode/skills/paper-search-pro`, `PY = $HOME/.paper-search-pro/venv/bin/python`）

## 2. 先行研究表（API 裏取り済み、新規性主張なし）

| 先行研究 | 裏取り | 既出の主張 | 本件との重なり / 差 |
| --- | --- | --- | --- |
| **Diffo** `2612.15219` | abs + HTML + OpenAlex **VERIFIED** | transfer problem、5 理由の網羅的・最小分類、copy-aware pairing、harness の silent agreement に対する 7 checks、property-based differential testing、34 モデル / 148 errors | 本件はその**外側**にある自前 crosscheck の入力 pin と不一致分類キーの整備であり、外部監査手法の新規性は主張しない。`No theorem` / `Leaves x out` は本件の対象外（§4）。 |
| claimcheck `2610.17358` | abs **VERIFIED** | 逆翻訳 + judge、compile ≠ faithful、3,234 行、8.2–9.8 pt macro recall | Paper 4 §Related Work に既載。外部 faithfulness の問題意識は #72 が所管（§5）。 |
| Paper2Lean `2611.26272` / ProofLoom `2609.34960` / Turing Agent `2611.21299` / LAIF `2612.01141` / SpecBridge `2612.01482` | 既存 survey / G0 #72 **VERIFIED** | clean build ≠ fidelity、frozen contract、independent referee / non-vacuity | 監査手続き・プロトコル構造の新規性は既に撤回済み。 |

## 3. 分類

**DUPLICATE ではない**（外部の形式化監査ツールが SilicaMine の 22 本をそのまま再実装したものではない）。しかし **NEW でもない**。これは **tooling / REFORMALIZATION** であり、既存の `scripts/crosscheck/` 基盤（`Checker`, `audit_runner`）に対する後方互換の補強にすぎない。**新規数学・新規監査原理・新規ベンチマークの主張は追加しない。** Stage 1 verdict「前進可（TOOLING / REFORMALIZATION）」を継承する。

## 4. Diffo 5 理由の対応範囲（Stage 1 の five-reason mapping）

`No theorem` / `False of the original` / `Another copy` / `Leaves x out` / `Too weak` のうち、数値 crosscheck（frozen contract + Python モデルのみ、Lean / 原文なし）で表現可能なのは次に限る。

- **`False of the original`**: 内部 contract 違反としての sabotage 検出。
- **`Too weak`**: 数値 verdict が pin される場合（pin された成果物が弱い verdict を許すことの検出）。
- **`Another copy`**: 記録済み JSON の pin 不一致（「どの定義を copy とみなしたか」の共有誤読を SHA で露呈）。

**表現不可（本件の対象外）**: `No theorem` と `Leaves x out` は原文とモデルの共通入力実行が必要であり、crosscheck のスコープ外（#72 / Diffo 側）。**外部 oracle も RTL transfer も主張しない。**

## 5. 境界

- **vs issue #72（Diffo / transfer problem）**: #72 は **external faithfulness**（原文 vs モデルの共通入力実行、Lean 定理文の逆翻訳、transfer 条件、5 理由の分類）を所管し、既に G0 再確認済み（`research/tasks/diffo-transfer-g0/G0_novelty.md`）。本件 #77 はその**内側**のツール hygiene（入力 pin・report-only キー・alias 明示）のみを扱う。#72 の結論・数値・「kill は内部一致しか示さない」という限界は変更しない。
- **vs frozen artifact**: Lean 証明、frozen definition、`SilicaMine/Spec/Gen/*.lean`、RTL 原文、`research/memory/lemma_index.json` の定理数、paper text、公開数値（**42 定理 / corpus 915/1535/84**）は一切変更しない。SHA は「読取専用の参照」としてのみ凍結し、pin 追加は checker 側の挙動変更であって成果物側の変更ではない。

## 6. kill criteria（Stage 1 の 4 条件、いずれかで中止）

- **K1**: SHA + census を必須化しても **sabotage が 1 本も detect されない**場合（失敗できない crosscheck は decoration であり意味がない）。
- **K2**: 既存ゲートが壊れる場合（いずれかの `audit_runner.py <task>` が非零、または `crosscheck_ok` が回帰）。
- **K3**: frozen definition / 生成 Lean / RTL 原文が変わる場合。
- **K4**: **42 定理** または corpus **915/1535/84** が変わる場合。

追加ガード（Stage 1 挿入点）: `audit_runner.run_crosscheck()` は `checks/failures/pass` しか読まないため、新キー `discrepancy_class` は **report-only** で伝播させ、`crosscheck_ok` のゲートには使わない。6 本の非 `Checker` スクリプトは既定 `[]`。

## 7. 22 本の完全インベントリ（Stage 1 表を全文複写）

S = SHA pin、C = census、Sb = sabotage、F = `Checker.finish()` 経由。

| script | inputs | S/C | Sb | F |
| --- | --- | --- | --- | --- |
| `arbiter-liveness.py` | なし（整数閉形式） | ✗/✗ | ✓ | ✗ |
| `cdc-fifo-async.py` | なし（contract から BFS） | ✗/✗ | ✓ | ✗ |
| `curiosity-blindspot.py` | data/{filtered,ranked,ports,past_mutants}.json（記録済み） | ✗/✗ | ✗ | ✓ |
| `deadline-policy.py` | なし（Decimal 式） | ✗/✗ | refutation | ✓ |
| `fifo-depth-harness.py` | data/fifo_d{2,3,4}_w1.json を**パスで**＋生成 Lean `FifoD{2,3,4}.lean` を**部分文字列照合** | ✗/✗ | ✓(5) | ✗ |
| `fp8-nan-bridge.py` | なし（code enumeration） | ✗/✗ | ✓ | ✓ |
| `model-reduce-bench.py` | 3 netlist JSON | **S only**/✗ | ✓ | ✗ |
| `opentitan-fifo.py` | data/prim_fifo_d2_w8.json | **S+C** | ✗ | ✓ |
| `prim-arbiter-curiosity.py` | data/prim_arbiter_ppc_n4_edp0.json | **S+C** | 3 mutants | ✓ |
| `prim-arbiter-ppc-generic-n.py` | なし（閉形式） | ✗/✗ | ✓ | ✗ |
| `prim-arbiter-ppc.py` | **`runpy.run_path` alias** → curiosity | shared | inherited | ✗ |
| `rtl-arbiter.py` | なし（SV 転写） | ✗/✗ | ✗ | ✓ |
| `softmax-l1.py` / `top2-mask.py` / `width-div.py` | なし（Decimal / Fraction） | ✗/✗ | refutation | ✓ |
| `stateful-x-detector.py` / `x-stateful-width.py` | なし（全探索） | ✗/✗ | ✓ | ✓ |
| `sync-fifo-rtl.py` | なし（cycle-exact） | ✗/✗ | ✗ | ✓ |
| `yosys-fifo-param.py` | manifest + 6 member JSON | **S+C** | ✓ | ✓ |
| `yosys-netlist-xshadow.py` | skid_dw1/w2/w0 JSON + manifest | **S+C**（+version） | ✓ | ✓ |
| `yosys-param.py` | manifest + member JSON | ✗/uniformity | ✗ | ✓ |
| `yosys-translator.py` | data/skid_dw1.json | ✗/✗ | ✗ | ✓ |

**集計**: S = 5（census 併用 4）、F = 16、非 F = 6。全 22 本が `contract.json` を実行時に読まず定数直書き（Stage 1 確認）。`prim-arbiter-ppc.py` は `runpy.run_path` alias のため独立カウントできない（実質 21 本 + 1 alias）。

## 8. 検証済み HIGH リスク所見（Stage 1 → 本日直接走査で再確認）

- **G1 / HIGH — `curiosity-blindspot.py` は上流統計の再計算に留まる。** `filtered.json` / `ranked.json` / `ports.json` を入力とし、netlist の mutant 実行そのものを再実行しない。作者側が「どの定義を copy とみなしたか」を誤読していれば crosscheck は同じ誤読を score 式の上で再生する（Diffo の `Another copy` / silent agreement）。データファイルの SHA も未 pin。**本日の直接確認**: コードは `past_mutants.json` を optional で読むが、実ファイルは存在しない（`past = []` 固定）。実在するのは `mutants.json`（17 件、各 `sha256` 付き）/**`survivors.json`** 等であり、pin 対象の選定は Stage 3 で明示すること。
- **G2 / HIGH — `fifo-depth-harness.py` は生成物を pin しない。** `data/fifo_d{2,3,4}_w1.json` をパスで読み SHA / census を検査しない。生成 Lean の確認は `% DEPTH` / reset-hold 等の**部分文字列**であり意味的等価の独立再実装ではない（`SilicaMine/Spec/Gen/FifoD{2,3,4}.lean` の静かな変更が見落とせる）。harness 自身の planted-error 感度 checks (5)–(7) もない。5 個の saboteur は SV モデル側であり harness 自身の入力感度ではない。
- これら 2 本を **Phase C の最初の移行対象**とする（blueprint §参照）。

## 9. out-of-scope（明示的非主張）

- 外部 oracle を TCB に追加しない（Diffo の原文実行・reverse translation judge 等は導入しない）。
- RTL / original-program への transfer 主張をしない（#72 が所管、本件は内部一致のみ）。
- 出版・公開なし（arXiv / Zenodo 版作成、venue 投稿、DOI 取得はしない）。
- Lean 証明・定理・frozen definition・corpus・paper text・公開数値の変更なし。
- `research/memory/lemma_index.json` の定理数変更なし。
- commit / push / ラベル / issue / PR 操作なし。Stage 3 実装は別エージェントが担当。

## 10. UNVERIFIED / 注意

- Stage 1 の HTML 本文・OpenAlex 詳細は本タスクで再フェッチせず Stage 1 記録を採用（abs は本日再確認済み）。
- `past_mutants.json` は存在しない（optional read のため実行は通る）。pin 対象を `mutants.json` に置くかは Stage 3 判断に委ねる。
- `git issue view 77` の Stage 1 comment に列挙された入力パスの一部は実ファイル名と異なる可能性がある（上記 `past_mutants.json`）。全 SHA は本日 `hashlib` で実ファイルから算出し `contract.json` に記録した。
- Zero-hit クエリは探索範囲内の消極証拠であり、新規性の完全否定ではない。

## 11. 出口条件

- **分類: tooling / REFORMALIZATION、新規性主張なし、DUPLICATE ではない。**
- **アクション: Stage 3 実装可（tooling 用にスコープを絞る）。** `contract.json` / `blueprint.md` を freeze し、Lean skeleton は作らない。
- 本 G0 はドキュメントのみ。commit / push / publish / ラベル変更 / ledger 変更なし。
