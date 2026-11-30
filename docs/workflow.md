# SilicaMine workflow v3: issue-label state machine

このドキュメントは、SilicaMine の作業を **GitHub issue / PR のラベル**で
状態管理し、各状態の作業をエージェントに割り当てる運用を定義する。
証明パイプライン（G0–G5）は [`AGENTS.md`](../AGENTS.md) のまま使う。

> 用語: このリポジトリの remote は GitHub なので、ここでの「MR」は
> **Pull Request (PR)** を指す。GitLab 風に読み替えてよい。

---

## 1. 原則（森畑研メモの運用への落とし込み）

[研究とは何か](https://www.graco.c.u-tokyo.ac.jp/labs/morihata/research_memo.htm)
の要点を、そのままゲート条件にする。

| 原則 | 運用 |
| --- | --- |
| 研究 = **新規性のある結果を公知にする** | issue が「公知にしたい主張」を 1 文で持たない限り Stage 1 を通過させない |
| 価値は新規性の**大きさ**より**確実さ** | Stage 2 で「何が分かれば新規でないと判断するか（falsifier）」を必ず書く |
| 技術的課題 ↔ 新規性 | Stage 1 の issue は「背景 → 技術的課題 → 着想 → 先行研究」の順で埋める |
| 先行研究は必須ではないが、関連研究は新規性の傍証 | Stage 4 で関連研究の網羅性を確認する |
| イントロダクションに全てを書く | PR 本文と論文節に「背景・課題・着想・結果・新規性」を明記 |
| 八割は解け、最後の一歩に着想が要る課題を選ぶ | Stage 1 で `first_lemma`（1 週間で型検査できる最小定理）を必須にする |

---

## 2. 状態（ラベル）

### 2.1 ステージ

| ラベル | 意味 | 出口条件 |
| --- | --- | --- |
| `stage:0-direction` | 方向性・背景の検討 | 候補 3–5 件（各 `first_lemma` 付き） |
| `stage:1-survey` | テーマ候補調査・issue 登録 | テンプレートが埋まり、先行研究が API で裏取り済み |
| `stage:2-novelty` | 新規性確認（G0） | `G0_novelty.md`、分類、falsifier、`contract.json`、`blueprint.md`、`docs/novelty_ledger.md` の更新 |
| `stage:3-mining` | G0–G5 実施 | `verify.sh` 0、G4 3/3、PR 作成 |
| `stage:4-review` | 独立査読 | レビュー承認 + マージ |
| `stage:done` | 完了 | issue クローズ |

### 2.2 補助ラベル

| ラベル | 用途 |
| --- | --- |
| `status:blocked` | 自動ディスパッチを止める |
| `status:needs-human` | 人間の判断待ち |
| `status:in-progress` | エージェントが着手済み。監視の二重ディスパッチを防ぐ（`claim`/`release`） |
| `kind:theme` / `kind:task` | issue 種別 |
| `area:core` / `area:arith` / `area:protocol` / `area:approx` / `area:spec` / `area:tooling` | 領域 |
| `priority:high` / `priority:normal` / `priority:low` | 優先度 |

### 2.3 遷移

```mermaid
stateDiagram-v2
    [*] --> S0: issue 起票
    S0 --> S1: 候補を issue 化
    S1 --> S2: テーマ採用
    S2 --> S3: 契約 lint PASS
    S2 --> S1: DUPLICATE / 再スコープ
    S3 --> S4: PR 作成
    S4 --> S3: 変更要求
    S4 --> done: 承認 + マージ
    S3 --> blocked: 3 回連続で進まない
    S2 --> blocked: 先行研究で崩れる
```

ラベルの付け替えは **必ず 1 つの `stage:*` だけ**にする。スクリプトは
既存の `stage:*` を外してから新しいものを付ける。

---

## 3. エージェントへの割り当て

| Stage | エージェント | やること |
| --- | --- | --- |
| 0 | `general` | 背景・課題・着想の候補出し。文献の当たりを付ける |
| 1 | `explore` → `general` | 文献調査（arXiv/OpenAlex/Crossref/registry）→ issue 登録 |
| 2 | `general` | G0 レポート、契約、blueprint、kill criterion の判定 |
| 3 | `general` | worktree/ブランチで G0–G5、PR 作成。**凍結定義を変更しない** |
| 4 | `general`（独立コンテキスト） | 証明を編集せず、契約・監査・論文・イントロを査読 |

Stage 3 の実装は既存の `AGENTS.md` の役割（Geologist / Foreman / Miner /
Auditor / Scribe）に従う。Stage 4 のレビュアは **Miner と同じセッションで
やらない**（独立性の確保）。

**Git hygiene**: Stage 0–2 の調査・文書コミットは `main` で行い、他のタスクの
PR ブランチにコミットしない。Stage 3 は `task/<id>` ブランチを使う。

---

## 4. 監視とディスパッチ

`scripts/workflow.py` が GitHub の issue / PR を読み、次に処理すべき 1 件を
選ぶ。ラベルが状態の唯一の情報源。

```bash
python3 scripts/workflow.py board       # ステージごとの一覧
python3 scripts/workflow.py next        # 次の 1 件 + エージェント用プロンプト
python3 scripts/workflow.py tick        # next を research/workflow/next.json に保存
python3 scripts/workflow.py dispatch 12 # issue #12 のプロンプトを表示
python3 scripts/workflow.py set 12 3    # #12 を stage:3-mining に移動（in-progress も解除）
python3 scripts/workflow.py claim 12    # 着手宣言（status:in-progress）
python3 scripts/workflow.py release 12  # 着手取り消し
python3 scripts/workflow.py check anytime-refinement  # タスクのゲート検査
```

`tick` は以下を優先して 1 件選ぶ:

1. `status:blocked` / `status:needs-human` / `status:in-progress` を除外
2. **`priority:high` → `priority:normal` → `priority:low`**
3. 同じ priority 内では **issue 番号が小さいもの**
4. 最後にステージ（同点時のみ。stage 0 は最下位）
5. issue がなければ `stage:4-review` の PR

#### 検証の逃げ道（Colab）

ローカルがスワップで詰まったときは、CI か Colab で `verify.sh` を回せる:

```bash
colab run --timeout 900 scripts/colab_verify.py <branch>
```

コールド状態から約 9 分（キャッシュ取得 3 分＋ビルド 5.5 分）。手順と実測値は
[`colab_lean.md`](colab_lean.md)。証明の反復には使わない（2 vCPU・使い捨て）。

#### WIP 上限（ホスト保護）

`stage:3-mining` / `stage:4-review` で `status:in-progress` の件数が
`SILICAMINE_WIP_LIMIT`（既定 **2**）以上なら、`tick` は `idle: true` を返す。
1 件ごとに `lake build` が走るため、2 本を超えると参照ホスト（7.7 GB / 4 コア）は
スワップが埋まり、Mathlib import が 1 時間かかったり OOM で落ちたりする。
`status:blocked` の項目は件数に数えない。上限を外すには `-1` を設定する。

`next.json` の `wip` に現在の件数と上限が出るので、`idle` の理由が
「作業なし」なのか「上限到達」なのかを区別できる。

### 自動監視（OpenCode automation）

`scripts/workflow.py tick` を定期実行し、項目があればこのセッションに
プロンプトを送る automation を登録できる（`automation` ツール）。

- 名前: `SilicaMine workflow monitor`
- 間隔: 30 分（cron `*/30 * * * *`）
- 動作: `tick` → `next.json` が `idle: false` なら `claim` してから
  その stage のエージェントを起動する。`idle: true` なら 1 行で終了。
  ステージ移動時に `set` が `status:in-progress` を外す。
- 停止: automation を削除するか、issue に `status:blocked` を付ける。

> 監視は **読み取りだけならトークン不要**（公開リポジトリ）。ラベル変更・
> issue 作成・PR 作成には `GITHUB_TOKEN`（repo スコープ）が必要。

---

## 5. セットアップ

### 5.1 トークン

```bash
export GITHUB_TOKEN=ghp_...        # repo スコープ
# または GH_TOKEN
```

`gh` CLI は不要。`scripts/workflow.py` は REST API を直接使う。

### 5.2 ラベルの作成

```bash
python3 scripts/workflow.py labels --dry-run   # 何が作られるか確認
python3 scripts/workflow.py labels             # 作成/更新（要トークン）
```

### 5.3 issue の起票

GitHub の UI で「テーマ候補」テンプレートを選ぶか、CLI で:

```bash
python3 scripts/workflow.py create \
  --title "[theme] ONFI 6.0 の multi-plane 利得定理" \
  --body-file /tmp/theme.md \
  --label kind:theme --label stage:1-survey
```

### 5.4 PR の作成（Stage 3 → 4）

```bash
git switch -c task/<id>
# ... G0–G5 ...
git push -u origin task/<id>
# GitHub の PR テンプレートに G0–G5 の証拠を貼る
python3 scripts/claims.py sync                    # claims ledger を更新
python3 scripts/claim_guard.py pr <number>       # over-claim を確認
python3 scripts/workflow.py set <issue-number> 4
```

---

## 5.5 論文化の判断（G5）

新しい結果を既存論文に入れるか、別論文にするかは **都度** 判断し、
`papers/README.md` の roadmap に記録する。

1. **fold-in**: 既存論文と同じ問いに答え、読者層も同じ（例: softmax の感度は
   近似精錬の応用なので paper 2）
2. **新論文**: 読者層が違う（tool/artifact と metatheory）、または独立した
   headline claim があり節に埋もれる
3. **再評価**: 1 本の定理数が他より約 1.5 倍を超える、または 1 節が 5 ページを
   超えたら分割を優先する
4. **分割の手順**: モジュール、registry target、`papers/check_papers.py` の
   `EXPECTED`、`papers/README.md`、原稿を **同一コミット**で移し、
   `python3 scripts/mine_map.py render` を再実行する

---

## 6. レビュー基準（Stage 4）

レビュアは次を確認する。1 つでも欠ければ `stage:3-mining` に戻す。

1. **契約**: `contract.json` の `nl_spec` と定理文が一致し、弱化がない
2. **凍結定義**: `definitions_frozen` が変更されていない
3. **ビルド**: `lake build` と `verify.sh` が 0、`sorry`/`admit`/独自公理なし。
   CI を見るときは **PR head の最新 run の全ステップ**（`Claims ledger and wording
   guard` と crosscheck を含む）を確認する。ビルドのジョブ名だけ見て緑と判断しない
4. **監査**: vacuity が通り、mutant が全数 kill され、`indep_*.lean` が 1 つ以上ある
   （`--require-independent-mutants 1`）。`scripts/crosscheck/<id>.py` があれば
   `crosscheck` が PASS している
5. **論文**: 主張した定理数・モジュール数が `lemma_index` と一致
6. **イントロテスト**（メモ）: 背景 → 技術的課題 → 先行研究 → 着想 → 結果 →
   新規性、が PR 本文と論文節で辿れる
7. **関連研究**: 新規性の傍証として妥当な範囲が挙げられている
8. **非主張**: モデル化していないもの（RTL、確率、wrap-around 等）が明記されている
9. **台帳**: `docs/novelty_ledger.md` に判定と残った隙間が追記されている
10. **Claims / wording**: `python3 scripts/claims.py check` が PASS し、
    `python3 scripts/claim_guard.py pr <n>` に over-claim がない

### 6.1 監査の実行

```bash
python3 scripts/audit_runner.py research/tasks/<task_id> --require-independent-mutants 1
```

- `audit/mutants/indep_*.lean` は Stage 4 のレビュアが **契約だけ** を見て書く
  mutant。実装者と同じ誤解を共有しないための独立標本で、`indep_` 接頭辞で
  区別され、`--require-independent-mutants` で本数を要求できる
- `scripts/crosscheck/<task_id>.py` があれば Independent Verifier が走り、
  G4 の合否に含まれる（数値の独立再実装。`scripts/crosscheck/README.md`）
- 既存タスクは crosscheck を後から足せる。足した時点で直近の G4 ログに
  PASS が記録されるまで `claims.py check` は落ちる（再監査を強制する）

---

## 7. G0–G5 との対応

| ラベル | G ゲート | 主な成果物 |
| --- | --- | --- |
| `stage:1-survey` | （G0 の前段） | issue、先行研究リスト |
| `stage:2-novelty` | G0 | `G0_novelty.md`、`contract.json`、`blueprint.md` |
| `stage:3-mining` | G1–G5 | `Skeleton.lean`、実装、`audit/`、registry、論文、`claims.jsonl` |
| `stage:4-review` | G5 の後 | レビュー記録、マージ |

`stage:3-mining` の内部で G1（契約）→ G2（Skeleton）→ G3（実装）→
G4（監査）→ G5（統合）を順に進める。G4 が落ちたら `status:blocked` を付け、
原因を issue にコメントする。

---

## 8. 運用例

1. 方向性の議論で候補が 3 つ出る → `kind:theme` の issue を 3 つ起票
2. `workflow.py tick` が #12（stage 1）を選ぶ → `explore` が文献調査
3. 採用が決まった #12 を `set 12 2` → `general` が G0
4. G0 が通り `set 12 3` → ブランチ `task/nand-planes` で G0–G5、PR
5. PR に `stage:4-review` → 独立レビュアが査読、承認してマージ
6. `set 12 done` → issue クローズ

## 9. 既知の制約

- `gh` は未導入。`workflow.py` は REST API を直接使う。
- トークンがない環境では **読み取りのみ**。ラベル変更・issue 作成は失敗する。
- 監視 automation はこのセッションにプロンプトを送る。長期間使う場合は
  専用セッションに移すか、cron の間隔を調整する。
- `research/workflow/next.json` は生成物なので git 管理しない。
