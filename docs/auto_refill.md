# 自律探索ループ（薄い 4 レイヤー実装）

既存の `docs/novelty_ledger.md` / `docs/paper_radar.md` / GitHub Issues / `scripts/workflow.py`
に薄く載せるだけで動く。新規フレームワーク・新規サービスは導入しない。

## レイヤー 1: 構造化シード生成（`research/seeds.jsonl`）

`python3 scripts/seeds.py build --limit 8 --write`

シード生成の入力を 3 つのリポジトリ内シグナルに**固定**する（#79–#82 のように
LLM に「次のテーマを考えて」と投げない）。

| シグナル | 入力 | 抽出物 |
| --- | --- | --- |
| Negative Frontier | `novelty_ledger.md` の KILL/DUPLICATE 行 | 除外ドメイン／`prior-art-saturated`・`simp-collapse`・`one-step-re-skin`・`vacuous-premise` タグ |
| Winning Motif | #73/#85/#87 の成功定理構造 × `seed_config.json` のハードウェア境界タクソノミ | 「物理境界 × 4 値 `.x` × refinement 破綻」テンプレート |
| Assumption Mining | `paper_radar.md` の仮定（`2-state` / `one clock` / `no X/Z` 等） | 仮定を外した境界（見つからない場合は `config-fallback` と明記） |

スキーマは `research/seeds.schema.json`。各レコードは
`boundary` / `nontriviality`（なぜ simp で潰れないか）/
`state_separation`（**最低 2 状態変数**、多サイクル持続、入力量化）/
`prior_art` / `assumption` / `reject_tags` / `first_lemma` を固定フォーマットで持つ。
`lean_probe` は既定 `null`（Stage 0 が `first_lemma` から埋める。埋まらない場合は
prefilter が `SKIPPED` と記録し、黙って通過させない）。

## レイヤー 2: 低コスト Pre-Filter ＋ WIP 自動補充

`python3 scripts/seeds.py refill --emit --budget-min 30`（`--emit` を外せば dry-run）。
`--emit` 実行時は同じサイクルの最後にレイヤー 3 の `mode` 判定も自動実行し、
閾値に達したクラスタの人間ゲート（RFC / Paper 収束）を冪等に起票する。

1. 最初に**モチーフ／クラスタ飽和ストッパー**（後述）を判定する。飽和していれば
   `action: "MOTIF_SATURATED"` で即停止し、`build` / `prefilter` / `emit` を実行せず
   `board_active_count()` も呼ばない（dry-run はローカル判定だけで終了）。
2. `board_active_count()` が Stage 1–3 の件数を数え、閾値（既定 2）未満なら補充。
3. `build` が 5–10 件を `seeds.jsonl` に追記（ID 重複排除）。飽和したモチーフ／
   クラスタに属するタクソノミは生成せず、`created: 0` を返す。
4. `prefilter` が各候補に 3 段の足切り:

   | 段 | 内容 | 結果 |
   | --- | --- | --- |
   | 台帳照合 | KILL ドメインとのテキスト一致 | `filtered` / `killed` |
   | 認証付き GitHub code search | `gh api search/code`（未認証の 401 は使わない） | ヒットはスコア減＋「Stage 1 で本文確認」フラグ。403/タイムアウトは `parked` |
   | 最小 G0 simp プローブ | `lake env lean` に 5 分上限（`lean_probe` がある場合のみ） | `simp` が閉じれば `simp-collapse` で KILL、上限超過は `timeout` |

5. 生き残った上位 1–2 件だけを Stage 1 issue 化（`kind:theme,stage:1-survey,area:spec`）。
   飽和したモチーフ／クラスタの surviving シードは `emit` でもスキップする。
6. 時間超過は `TIMEOUT` / `PARKED` として `research/logs/auto_refill.jsonl` に逃がす。

定時実行: 平日 10:00 JST の OpenCode automation（`SilicaMine seed auto-refill`）と
`.github/workflows/auto-refill.yml`（10:07 JST = 01:07 UTC、top-of-hour 混雑を回避）。
论文レーダー 09:00 の後に置いてある。GitHub Actions 側は `workflow_dispatch` の
`dry_run=true` で issue を作らず手動検証できる。

## レイヤー 3: モード切替（`python3 scripts/seeds.py mode`）

クラスタ単位（`seed_config.json` の `clusters`）で判定する。

| モード | 条件 | 動作 |
| --- | --- | --- |
| モチーフ飽和（停止） | クラスタ／モチーフが `status: "saturated"`・`explore: false`、または連続 KILL 閾値到達 | 自動補充を停止し、`status:needs-human` の「Motif 飽和アラート / 新 RFC 要求」を冪等起票（dry-run は本文だけ返す） |
| 探索 | 同一クラスタの独立定理 < 3 | シード生成と Stage 1–4 を継続 |
| モデル拡張トリガー | `unprovable-under-frozen-model` の KILL が 2 件以上 | 凍結モデル拡張 RFC を `status:needs-human` で起票（**人間ゲート 1**） |
| 論文収束 | 独立レビュー済み定理が 3 件以上 | `research/paper_drafts/` に構成案＋`claims` 差分ドラフトを置き、`status:needs-human` で起票（**人間ゲート 2**。同じタイトルの issue が既にあれば再起票しない） |

飽和判定は探索・モデル拡張・論文収束より優先する。`silicon-boundary-x`
（`physical-boundary-x-refinement`）は 7 タクソノミ 9 境界を掘り切った後に
`one-step-re-skin` / `prior-art-saturated` の Stage 1 KILL が 4 連続（#103〜#106）
したため、`research/seed_config.json` でクラスタ・モチーフ双方を
`"status": "saturated", "explore": false` に凍結済み。再開には人間が新 RFC
（Stage 0 direction）または別モチーフの追加を判断し、config を更新する。

## レイヤー 4: 人間の介入は 3 箇所だけ

Stage 0–4 の実行・KILL・台帳更新・ブランチ掃除は自律。人間が見るのは次だけ。
モチーフ飽和アラートは新しい自動処理レーンを増やさず、既存の RFC 判断に接続する
`status:needs-human` の「新 RFC 要求」として同じ人間ゲートに集約する。

1. **凍結モデル／公理ベースの拡張承認**（RFC issue の `status:needs-human`。
   モチーフ飽和による新 RFC 要求もここに含む）
2. **クラスタの Paper 化判断**（もう 1 本掘る／書き始める）
3. **週次ダイジェストのレビュー**（`python3 scripts/seeds.py digest` →
   `research/logs/seed_digest.md`。KILL 傾向と勝ち筋を見てシード生成の重みだけ微調整）

## モチーフ飽和ストッパーの仕様

`research/seed_config.json`:

- フラグ: クラスタ（`clusters[]`）とモチーフ（`winning_motifs[]`）に
  `"status": "saturated"` / `"explore": false`（後方互換のためフラグ無しは
  探索継続、`"saturated": true` も可）を置ける。クラスタは `motif_id`、
  `taxonomy_ids`、`issue_ids` でモチーフ・タクソノミ・フィードバック issue を
  関連付ける。
- 閾値: `thresholds.consecutive_kill_threshold`（既定 `3`）と
  `thresholds.saturation_kill_patterns`（既定
  `["one-step-re-skin", "prior-art-saturated"]`）。

連続 KILL の決定的な数え方（`saturation_report()`、ネットワーク不要）:

1. 入力は `research/logs/seed_feedback.jsonl` の追記順（時系列）。
2. `verdict == "KILL"` かつ `avoid_patterns` が
   `saturation_kill_patterns` と交差する行だけを飽和 KILL とみなす。
3. 行の帰属は `cluster_id` / `cluster_ids`・`motif_id` / `motif_ids`、
   なければ `task_id`（`#103` 等）と `clusters[].task_ids` /
   `clusters[].issue_ids`、`contract.json` の issue 番号、`seeds.jsonl` の
   emit イベント URL の順で解決する。新規 feedback 行には解決済みの
   `cluster_ids` / `motif_ids` を追記する（既存行は `issue_ids` で後方互換）。
4. 飽和 KILL は帰属先クラスタ／モチーフの連続数を +1、それ以外の結果
   （`MERGED`、または飽和パターンを含まない `KILL`）は連続数を 0 に戻し
   `recent_kills` を空にする。
5. 連続数が閾値以上、または config のフラグが立っていれば飽和。クラスタは
   自身の連続数に加え、紐づくモチーフの飽和でも停止する。

各コマンドの挙動:

- `build`: 飽和モチーフのタクソノミ／仮定シードを生成せず `created: 0`、
  `saturated: true` を返す（`--write` でも追記しない）。クラスタが凍結されて
  いれば所属タクソノミを生成しない。
- `emit`: 飽和モチーフ／クラスタの surviving シードをスキップする。
- `refill`: 冒頭で飽和を検出し `action: "MOTIF_SATURATED"` で停止（dry-run は
  書き込みなし、`--emit` 時のみ `mode` 経由でアラートを冪等起票）。
- `mode`: 該当クラスタを `MOTIF_SATURATED` と判定し、
  `[alert] Motif 飽和アラート / 新 RFC 要求: <cluster label> (<cluster id>)` を
  `kind:task,stage:1-survey,status:needs-human` で起票する。同じタイトルの
  issue が既にあれば再起票しない。dry-run は本文と `alert_title` を返し
  draft も書かない。

## KILL フィードバックの自動化

`python3 scripts/seeds.py feedback --task-id <id> --verdict KILL|MERGED`

- `scripts/workflow.py set <n> stage:done` の最後に best-effort で呼ばれる
  （`SILICAMINE_SEED_FEEDBACK=0` で無効化。失敗してもラベル移動は壊れない）。
- `research/logs/seed_feedback.jsonl` に `avoid_patterns` と
  `model_expansion_trigger`、解決できた場合は `cluster_ids` / `motif_ids` を
  構造化追記。
- `research/memory/seed_prompt_context.md` を再生成し、次回の種出しプロンプトに
  自動注入される（必須構造チェックリストもここに固定）。

## 既知の限界（正直な注記）

- `paper_radar.md` は「仮定」を明示的に書かない日がある。その場合は
  `config-fallback` の仮定を使い、`radar_source: config-fallback` と記録する。
- シードの `lean_probe` が空の間、simp プローブは `SKIPPED` で、真の
  「simp で潰れるか」判定は Stage 0 が `first_lemma` を埋めた後に実行される。
- GitHub code search のヒット件数は bounded negative evidence であり、
  本文一致の証明ではない（Stage 1 で必ず内容確認）。
- 台帳は controller-owned。`seeds.py` は `novelty_ledger.md` を読むだけで書き込まない。
- 連続 KILL の順序は `seed_feedback.jsonl` の追記順に依存する。行を並べ替えると
  連続数・飽和判定が変わるため、追記専用として扱う。
