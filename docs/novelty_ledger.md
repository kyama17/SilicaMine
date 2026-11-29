# Novelty ledger（調査で溜まった「どこに新規性が残るか」の記録）

- **更新**: 2026-11-29
- **目的**: Stage 1/2 の調査結果を 1 行ずつ蓄積し、次のテーマ選定と G0 の判断に使う。
- **運用**: Stage 1 の調査コメントが出たら 1 行追加し、Stage 2 の G0 で判定を確定する。
  issue / PR のリンクを必ず付ける。

---

## 1. 判定済み

| Theme | 判定 | 最も近い先行研究 | 残っている隙間 / 教訓 |
| --- | --- | --- | --- |
| C01 `sat-tree` | REFORMALIZATION（一部 candidate） | Papadantonakis et al., FPT 2005（飽和加算の非結合性） | 「最終 clamp が最適」は形式化されていなかった。**単一ブロックの不等式**は既出だが、**木全体の最適性**は残る |
| C05 `cdc-fifo` | engineering | Cummings, SNUG 2002（Gray pointer） | 任意 interleaving の Lean モデル。**教科書的**なので主張は artifact に限定 |
| C07 `mx-scale` | REFORMALIZATION（一部 candidate） | arXiv 2610.09005（二重丸めの Lean 4 形式化） | 二重丸め自体は既出。**MX のスケール選択ポリシー**と block-dot 合成が残る |
| C12 `latency-refinement` | REFORMALIZATION | Carloni et al., CAV 1999（LID） | ε 付き遅延合成は形式化が見つからない。**潜時と誤差の添字**が隙間 |
| C15 `nand-onfi` | REFORMALIZATION / engineering | Tripathy ICCD 2019（ONFI 3.2 の LTL）、Yoo TC 2012（FTL の parametric WCET）、CoqDRAM 2024 | **タイミングを定理にした** ONFI モデル。パラメトリック上界と単調性が隙間 |
| C16 `anytime-refinement` | REFORMALIZATION + candidate | ApproxRefines / LatencyRefines、anytime NN（実測） | **データ依存の停止則**と a posteriori 証明。合成契約は未確認 |
| #1 stochastic tail | **DUPLICATE**（kill） | **FloatLib** `Numerics/Quantization/Stochastic/Tail.lean`（Lean 4, arXiv:2609.19352）、Higham–Mary 2019、Ipsen–Zhou 2020 | 裾上界・逐次 SR・限定ビット・MGF まで既出。**単独の集中不等式はもう新規ではない** |
| #2 softmax | REFORMALIZATION（re-scope） | `fxeqxmulfx/transformer` の `causalAttnWeights_l1_le`（未発表）、TorchLean / tx-verify | 既存の `2δ` は **sharp でない**（数値探索で最良定数 1）。**sharp 定数 1** と **MXFP8 内積誤差との合成**が残る |

## 2. 調査中

| Theme | 状態 | 最初に見るべき点 |
| --- | --- | --- |
| #3 近似除算器 | Stage 1 | FARAD / 整数平方根の形式化との差分。任意幅の Lean 4 実装が残るか |
| #4 2:4 sparsity | Stage 1 | mask 最適性の形式化が見つかるか。タイブレークの扱い |
| #5 SR × latency | Stage 1 | FloatLib の tail bound を仮定した**期限契約**が既存か。PROSA との差分 |

## 3. 現時点の一般則（テーマ選定に使う）

1. **単独の不等式・解析は飽和している**。集中不等式、softmax の Lipschitz、WCET、DRAM タイミングは既に形式化がある。
2. 新規性が残りやすいのは次の 4 種類:
   - **層をまたぐ合成**（tail × latency、誤差 × 飽和、タイミング × プロトコル、RTL × コスト）
   - **sharp constant**（緩い定数を締める。ただし数値探索で sharp 性を先に確認する）
   - **ハードウェア意味論への接続**（bit-level / RTL / ラップアラウンド）
   - **公開仕様に固定した artifact**（ONFI のように、仕様の版と表を明示できるもの）
3. **「Lean 4 でやった」は新規性ではない**。FloatLib のような大規模ライブラリが既にある。
4. **Falsifier を先に書く**と kill が早い（#1 は 1 時間で kill できた）。
5. **主張する定数は数値探索で確認してから** issue に書く（#2 の `2δ` は 2 倍緩かった）。

## 4. 次の候補（調査待ち）

- #3 近似除算器（S–M、REFORMALIZATION 見込み）
- #4 2:4 mask 最適性（S、未確認）
- #5 SR × latency 期限契約（M、candidate）
- 追加候補: ラップアラウンド再飽和の補正（#1 の代替案）、FloatLib と RTL の接続
