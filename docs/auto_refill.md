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

1. `board_active_count()` が Stage 1–3 の件数を数え、閾値（既定 2）未満なら補充。
2. `build` が 5–10 件を `seeds.jsonl` に追記（ID 重複排除）。
3. `prefilter` が各候補に 3 段の足切り:

   | 段 | 内容 | 結果 |
   | --- | --- | --- |
   | 台帳照合 | KILL ドメインとのテキスト一致 | `filtered` / `killed` |
   | 認証付き GitHub code search | `gh api search/code`（未認証の 401 は使わない） | ヒットはスコア減＋「Stage 1 で本文確認」フラグ。403/タイムアウトは `parked` |
   | 最小 G0 simp プローブ | `lake env lean` に 5 分上限（`lean_probe` がある場合のみ） | `simp` が閉じれば `simp-collapse` で KILL、上限超過は `timeout` |

4. 生き残った上位 1–2 件だけを Stage 1 issue 化（`kind:theme,stage:1-survey,area:spec`）。
5. 時間超過は `TIMEOUT` / `PARKED` として `research/logs/auto_refill.jsonl` に逃がす。

定時実行: 平日 10:00 JST の OpenCode automation（`SilicaMine seed auto-refill`）と
`.github/workflows/auto-refill.yml`（10:07 JST = 01:07 UTC、top-of-hour 混雑を回避）。
论文レーダー 09:00 の後に置いてある。GitHub Actions 側は `workflow_dispatch` の
`dry_run=true` で issue を作らず手動検証できる。

## レイヤー 3: モード切替（`python3 scripts/seeds.py mode`）

クラスタ単位（`seed_config.json` の `clusters`）で判定する。

| モード | 条件 | 動作 |
| --- | --- | --- |
| 探索 | 同一クラスタの独立定理 < 3 | シード生成と Stage 1–4 を継続 |
| モデル拡張トリガー | `unprovable-under-frozen-model` の KILL が 2 件以上 | 凍結モデル拡張 RFC を `status:needs-human` で起票（**人間ゲート 1**） |
| 論文収束 | 独立レビュー済み定理が 3 件以上 | `research/paper_drafts/` に構成案＋`claims` 差分ドラフトを置き、`status:needs-human` で起票（**人間ゲート 2**。同じタイトルの issue が既にあれば再起票しない） |

## レイヤー 4: 人間の介入は 3 箇所だけ

Stage 0–4 の実行・KILL・台帳更新・ブランチ掃除は自律。人間が見るのは次だけ。

1. **凍結モデル／公理ベースの拡張承認**（RFC issue の `status:needs-human`）
2. **クラスタの Paper 化判断**（もう 1 本掘る／書き始める）
3. **週次ダイジェストのレビュー**（`python3 scripts/seeds.py digest` →
   `research/logs/seed_digest.md`。KILL 傾向と勝ち筋を見てシード生成の重みだけ微調整）

## KILL フィードバックの自動化

`python3 scripts/seeds.py feedback --task-id <id> --verdict KILL|MERGED`

- `scripts/workflow.py set <n> stage:done` の最後に best-effort で呼ばれる
  （`SILICAMINE_SEED_FEEDBACK=0` で無効化。失敗してもラベル移動は壊れない）。
- `research/logs/seed_feedback.jsonl` に `avoid_patterns` と
  `model_expansion_trigger` を構造化追記。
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
