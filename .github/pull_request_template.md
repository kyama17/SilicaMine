<!-- SilicaMine PR / MR template (Stage 3 → Stage 4) -->

## 何をしたか

<!-- 1–3 文。技術的課題と着想を明示する（森畑研メモのイントロダクション原則）。 -->

- task_id:
- module:
- issue: #

## G0–G5 エビデンス

- [ ] **G0** `research/tasks/<id>/G0_novelty.md`（API 裏取り・falsifier・分類）
- [ ] **G1** `contract.json` / `blueprint.md`（凍結定義）
- [ ] **G2** `lake env lean research/tasks/<id>/sketches/Skeleton.lean`
- [ ] **G3** `lake build` と `bash scripts/verify.sh` が exit 0
- [ ] **G4** `python3 scripts/audit_runner.py research/tasks/<id>` が PASS（vacuity + 3/3）
- [ ] **G5** registry / `lemma_index` / 論文 / dashboard を更新

## 数値

- 定理数 / 宣言数:
- mutant kill:
- 論文への反映:

## スコープと非主張

<!-- 何をモデル化していないか。RTL 接続、確率、wrap-around など。 -->

## レビューで見てほしい点

<!-- 特に不安な補題、契約の弱さ、既存モジュールとの差分。 -->
