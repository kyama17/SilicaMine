# Novelty ledger（調査で溜まった「どこに新規性が残るか」の記録）

- **更新**: 2026-11-30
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
| [#2](https://github.com/kyama17/SilicaMine/issues/2) softmax | REFORMALIZATION（sharp 定数 + 合成）。G0 完了 → Stage 3 | **`Mantissagithub/rlib`** `Rlib/MDP/SoftmaxSmoothness.lean` の `sum_abs_softmaxPolicy_sub_le`（`≤ 2K\|t\|`、**同一の混合ノルム命題が定数 2 で機械検証済み**、2026-11）。`fxeqxmulfx/transformer` の `2(e^{2r}−1)` / `8r`、Nair 2025（整合ノルム 1/2）、Luo et al. 2026（LSE の ℓ2 smoothness 1/2）、TorchLean / tx-verify（丸め・代数） | ℓ∞ 球全体で sharp 定数は **1**（sup、達成されない）。n=2, `x=(−r/2,r/2)`, `δ=(r,−r)` で比 `2tanh(r/2)/r → 1`。正の部分は `d/2`、一様シフトは 0、単一座標は `2(n−1)/n²`（n=2 でのみ 1/2）——**norm と摂動クラスごとに別の定理**。残るのは (i) rlib の 2 → 1 の sharp 化、(ii) MXFP8 `peStepErr` との合成、(iii) Mathlib 非在の softmax/LSE API。数理自体は folklore（LSE の ℓ∞ smoothness ⇔ 双対 ℓ1 の Lipschitz、Pinsker+Hoeffding）で **数学的新規性は主張しない**。G0: `research/tasks/softmax-l1/`、契約定理 `softmax_l1_lipschitz` |
| [#3](https://github.com/kyama17/SilicaMine/issues/3) 近似除算器 | REFORMALIZATION（artifact/ハードウェア意味論）。**G0 完了 → G5 完了・Stage 4 独立レビュー承認（PR #15）** | **FloatLib** `Kernels/FixedWord/Quotient/Proof.lean`（6 定理すべて「fit 仮定 → 厳密値に一致」の形。`FixedWord` は *語長* 固定の意で、幅切り詰めではない）、Flocq `div_round_residual_flx`、FARAD（回路検証）、Kapoor ARITH 2023 | 無界モデルは既出で 3 行の系。残るのは **W ビット datapath の切り詰め**で、`q̂=((a·2^k) mod 2^W)/b` に対し `err = (m·2^W+s)/(b·2^k)`（`m=X div 2^W`, `s=(X mod 2^W) mod b`）。よって `b ≤ 2^W` で **`err < 2^-k ⟺ a·2^k < 2^W`（厳密な iff）**、`a ≤ b` なら `err ≤ 1`、`k=W, a=b=2^W−1` で `err = 1`。issue の相対形は正規化なしでは偽（`a=1,b=3,k=1`）。**model 依存**（quotient レジスタ wrap 型なら閾値は `a·2^k < b·2^W`）を明記。`research/tasks/width-div/`、契約定理 `width_div_feasible`、参照証明は `sketches/Skeleton.lean` で既に通過 |
| #10 RTL link pilot | REFORMALIZATION（G0 完了、Stage 3 へ） | Rtl2lean / CircuitProver / Sparkle（RTL/HDL の機能検証） | **独立な抽象モデルへの abstraction map + property transfer** が未確認。SV→model は手転記で trusted（co-sim は転記ミス検出まで）。G0: `research/tasks/rtl-skid-link/`、契約定理 `rtlSkid_trace` |
| #6 wrap×sat | **DUPLICATE**（kill） | FloatLib `FixedInt.Semantics.Arithmetic`（`toInt_saturatingAdd`, `checkedAdd_eq_none_iff`）、`Quantization.Saturating`（`abs_clamp_sub_clamp_le`）、`FixedPoint.Bounded`（`saturatingAdd_refines`）、SilicaMine `SatTree` / `satAcc_error_bound` | 単一ステップの wrap 検出＋飽和補正は FloatLib で**等式**として既出、多段は `SatTree`。issue の `max 0(\|x\|−M)` は非対称レンジの下端で 1 緩い（sharp は `max 0(v−(2^{W−1}−1)) + max 0(−2^{W−1}−v)`）。**符号検出は in-range 前提**。残りは C01 の付録規模 |
| [#4](https://github.com/kyama17/SilicaMine/issues/4) 2:4 mask | REFORMALIZATION + artifact。**G0 完了 → Stage 3** | OBS（Hassibi–Stork, NIPS 1993）の恒等 Hessian（`H=I` で saliency `w_q²`）、2:4 proximal operator（TMLR 2025, arXiv:2501.18015）。FloatLib（2158 `.lean`）に sparsity/mask 定理 **0 件**、Lean/Coq/Isabelle に N:M mask 最適性の形式化なし（Coq の 2 ヒットは `agsb/nones` の語彙コーパスの誤タグ） | 数学は教科書で、**`M` の向き**が唯一の落とし穴: Stage 1 の式 `w2²+w3² ≤ ∑_{i∈M} w_i²` は `M`=**落とす**集合のときだけ最適性。`M`=残す集合と読むと同じ式が「最悪 mask でも等号」で成立する（`w=(4,3,2,1)`, `M={2,3}` で 5 = 5）。よって `pruneError` を凍結。残る貢献は (i) タイ許容の機械検証、(ii) 分離条件 `∀i∈M∀j∉M, |w_i|≤|w_j|` が最適の**必要十分**（`Fin.forall_fin_succ` で 6 ケース）、(iii) `roundToInt` の符号非対称による量子化非可換の反例（1 vs 4）。`research/tasks/top2-mask/`、契約定理 `top2_mask_optimal`、参照証明は `sketches/Skeleton.lean`（9 定理 exit 0、公理は whitelist 内） |
| [#5](https://github.com/kyama17/SilicaMine/issues/5) SR × latency | REFORMALIZATION（engineering contract）。**G0–G5 完了 → Stage 4** | **FloatLib `Certificate.confidence` が固定 T の正規化半径そのもの**（`tail_delta` と同値）なので裾は主張しない。残るのは期限添字 `T(D)=⌊(D−k)/c⌋` と (i) 正規化平均 `X_T/T` の半径 `√(2v log(2/η)/T)`、(ii) `D ↦ r(D)` の反単調性、(iii) 逆算 `2v log(2/η) ≤ ε²T`、(iv) `k+cT ≤ D`。非正規化の和は半径が `√T` で増え、固定 ε の裾は T とともに 1 に近づく（**単調性が逆**）ので、正規化が定理の一部。PROSA/pWCET は WCET 外生で SR なし、arXiv/OpenAlex/GitHub に SR×deadline の形式化 0 件。`research/tasks/stochastic-deadline/`、契約定理 `sr_deadline_mean_tail`、参照証明は `sketches/Skeleton.lean`（exit 0）。**数学的新規性はなし**、貢献は期限契約と反例 |
| [#8](https://github.com/kyama17/SilicaMine/issues/8) ECC リトライ | **KILL**（算術崩壊、issue の kill criterion 発火） | Park ASPLOS'21 `10.1145/3445814.3446719` / TCAD'23 `10.1109/TCAD.2022.3191256`（read-retry 潜時の実測・パイプライン化、契約なし）、infotheo `CodeErrRate`（単発復号のみ）、PROSA / TWA / pWCET（決定論 or ECC なし）、SIES'17 / CoDIT'24（抽象故障モデル）。厳密な同時定理は arXiv / Crossref / GitHub で 0 件（OpenAlex は 429 で再実行不可） | 期限を入れた同時確率は **`Pr[success ∧ lat ≤ D] = 1 − ∏_{i<R*} p_i`**（`R* = Nat.findGreatest (fun k => C_k ≤ D) n`）。Stage 1 の残差 `∏ p_i + Σ_{C_i>D}(∏_{j<i}p_j)(1−p_i)` は望遠鏡で**同じ積**に戻る（「遅れて成功した分」は新しい質量ではなく残差の補集合）。`read_poll_wcet` の一様コストでは `R* = ⌊D/c⌋` で素の `p^{R*}` に退化。busy-time CDF 版は first-success 分割＋union bound だけで、成功率は `n` について単調（選択則なし）。`p_i(t)`（時間予算付き復号器）は未測定・別モデル。数値: `p=1/10, c=10, D=10, n=8` で真の期限失敗 `1/10` 対 素の `10⁻⁸`（**方向が逆**）。`research/tasks/ecc-retry/`。後継候補（別 issue）: 期限予算下のリトライ**集合**選択は 0/1 knapsack、cost 昇順 prefix でも最適でない（`c=(1,5,5), p=(0.99,0.1,0.1), D=10` で 0.901 vs 0.99） |
| [#9](https://github.com/kyama17/SilicaMine/issues/9) RTL cost → WCET | REFORMALIZATION + artifact（engineering/API contract）。**G0–G5 完了 → Stage 4（PR）** | Rtl2lean / CircuitProver / ARCH / K-CIRCT（コスト添字 0）、Schlickling 2012（HDL→音なタイミングモデル導出だが解析であり refinement でない）、DATE 2026 / ECRTS 2026（IR→WCET 抽出、証明なし）、LID（固定潜時同値は stallable channel で壊れる、folklore） | **1:1 リンク（`rtlSkid_trace` が同一添字）と手書き FSM のステップ数えは kill**。skid の `2P−1` は #7 の `depth·P−1` と同型なので契約から除外。残ったのは AXI4-Lite 書き込みの**厳密コスト `1 + skew`**（`axi_write_cost_eq`、sharp WCET 2）と、**定数 `l` の不可能性**（`axi_write_no_const_latency`: ∀l, ε<1 で `LatencyRefines` が偽、AW@3/W@3+l/t=4 が witness）。期限形式 `CostRefines`（event+`∃k≤D`）は埋め込み補題つきで証明可能。ONFI の `cyclePerByte` は NAND RTL が無いので未達のまま（非主張）。`research/tasks/rtl-cost/`、契約定理 `axi_write_no_const_latency` |
| [#7](https://github.com/kyama17/SilicaMine/issues/7) CDC FIFO latency | REFORMALIZATION + artifact（engineering contract）。**Stage 3 実装完了（PR #18, G4 3/3）→ Stage 4** | Mabille ITP 2013（Isabelle/HOL の network calculus、連続時間）、WFCS 2008（rate-latency **FIFO server** の解析上界）、Carloni CAV 1999 / TCAD 2001（LID、同期系）、Sparkle `Verification/CDCProps.lean`・`Library/Queue/QueueProps.lean`（12 定理すべて safety: occupancy / underflow / rollback / index isolation、latency 定理 **0**）、Cummings SNUG 2002（設計則）。arXiv / OpenAlex / Crossref / GitHub code search / AFP（`FIFO` 154 ヒットは全部データ構造）で **CDC FIFO の timing 定理は Lean/Coq/Isabelle に見つからない** | 仮定は bounded gap `ReaderGap sched P`（平均速度は無効: `W^k R^k` で遅延 = k、深さ無関係）。その下で `delay ≤ depth·P − 1`。全数状態探索（ages × steps-since-reader）で最悪値は `P ≥ 3` の全セルで `depth·P − 1`、**`P = 2` は深さによらず 1** → 定数は `P=2` で sharp でない（`cdc_delay_P2` を契約に含める）。gap なしでは深さだけの上界は存在しない（`W` を `B+1` 回続ける prefix スケジュールで遅延 `B+1`）。**同期 2 段は `cdcStep` が `pushed[pops.length]?` を直接読む（sample lag 0）のでこのモデルでは偽** → `sampleLag` 拡張の別層・別 G0。`research/tasks/cdc-latency/`、契約定理 `cdc_delay_bound` | Stage 3: `SilicaMine/Protocol/CdcLatency.lean`（28 定理 / 33 宣言、契約 `cdc_delay_bound` は無変更、`first_pop_within`/`pops_advance_while_pending` に非退化仮説 `hd`/`hroom` を追加、`no_sync_stage` で同期段なしを明示、G4 vacuity + mutant 5/5（うち reviewer 独立 2 本））。 |
| [#22](https://github.com/kyama17/SilicaMine/issues/22) CDC sampleLag | **KILL**（Stage 1） | #7 の lag 0 定理、Cummings SNUG 2002、Mabille ITP 2013（DOI `…39634-2_37`）、Carloni LID、Sparkle `CDCProps`（safety 12 定理・latency 0） | 同期段を入れると有効 gap は **L reader 周期**増え `delay L ≤ (depth+L)·P−1`。issue の `+L` は偽（`blockSched 2`, `(1,3,1)` で 5 > 3）。さらに depth ≥ 2 では tight でない（`(2,3,1) → 7 < 8`）。`+L` の 2 行系ではないので節にならず、残るのは writer 側も stale な二側面モデル（別テーマ） |
| [#26](https://github.com/kyama17/SilicaMine/issues/26) stall-conditioned latency | **KILL**（Stage 1） | #7 `cdc_delay_bound`、Coq-TWCA `10.1109/RTSS.2018.00039`、RTA↔NC ECRTS 2022 `10.4230/LIPIcs.ECRTS.2022.5`、elastic pipeline（Cortadella ら） | `BoundedStall` は `ReaderGap` を `supp v` に制限した弱い条件だが、弾性チェーンは容量 `Σdᵢ` の 1 FIFO と遅延同値（全数で 0 mismatch）。合成則は `cdc_delay_bound`（深さ `Σdᵢ`）＋`stall_propagates` 3 行。正しい界は `Σdᵢ·k` で、issue の `L₁+L₂+k` は偽（(2,2),k=3 で 12>5）。latency は k に線形で、k≤d の非依存は backpressure（throughput）側のみ |
| [#14](https://github.com/kyama17/SilicaMine/issues/14) 4-state→2-state | REFORMALIZATION + artifact（ハードウェア意味論）。**G0 完了 → Stage 3** | Rocq 2025 *Revamping Verilog Semantics* `10.1145/3763084`（artifact の値は `SZ := (Z,width,signed)` で **2-state**、X/Z なし）、λV `10.1145/3622805` と Lööw `10.1145/3720484`（4-state の**実行**意味論はあるが 2-state への抽象定理なし。Lööw は mechanised metatheory を future work と明記）、Lutsig `10.1145/3437992.3439916`（4-state を捨て **2-state + nondeterminism**）、Lean 4 の 4-state Verilog 意味論は GitHub code search で **0 件**（`FourState` は電力系・グラフ、`XFree` は Wasm/圏論のみ） | 残るのは (i) masking-aware `Option Bool` への**無条件**式準同型 `alpha_eval4`、(ii) **スコープ付き** `XFree`（サンプル入力・`valid=1` レジスタ・観測出力のみ。`valid=0` の data は X 可）の下での skid バッファの**逐次 trace 抽象** `rtlSkid_xfree_trace`、(iii) `XFree` を落とすと 4-state 観測が unknown になり `X→0`/`X→1` の 2 つの完備化が `some false`/`some true` で食い違う **X-optimism witness** `rtlSkid_xfree_necessary`。値表と式準同型は表検査で、数学的新規性は主張しない。`research/tasks/xfree-refinement/`、契約定理 `rtlSkid_xfree_trace` |
| [#17](https://github.com/kyama17/SilicaMine/issues/17) sync_fifo 浅い意味論 | REFORMALIZATION + artifact（RTL リンク）。**G0 完了 → Stage 3** | Rtl2lean arXiv:2607.16855（`sync_fifo` は 8 properties / 94 theorems だが**生成 RTL モデル内**の定理のみ）、Sparkle `SyncFIFO.lean`（設計のみ・定理 0、2-bit truncation）と `QueueProps.lean`（`nextCount` のみ、memory/data なし、未接続）、λV/Lööw/Lutsig（4-state/2-state 意味論、移送なし）、Fjfj `10.1145/3729331`（Coq の refinement、FIFO なし）、Kami/Kôika（Coq） | 残るのは pointer/memory RTL から独立証明済み `fifoCircuit`（List）への `abs` と、4 条項 `inv`（`head<D`, `tail<D`, `count≤D`, `tail=(head+count)%D`）下の one-step・trace・12 定理中 10 の移送。比較ラップ `if p=D-1 then 0 else p+1` は `(p+1)%D` に等しく **2 冪 DEPTH 不要**（幅は `D-1<2^max 1 (clog 2 D)` と `D<2^clog 2 (D+1)` のみ）。`count≤D` は one-step の list 等式には不要（`push` が `count<D` で gate）だが、全定理が `inv` 相対なので弱めても意味的には kill できず、mutant には capacity gate（`count<D` → `count≤D`）を使う。TCB は手動転記＋co-sim（DEPTH=4 で 41/41、DEPTH=3 は §8.6 の乱択記録）。`research/tasks/sync-fifo-rtl/`、契約定理 `rtlFifo_one_step` |

| [#23](https://github.com/kyama17/SilicaMine/issues/23) SV → Yosys JSON → Lean `Rtl`（M3.5） | REFORMALIZATION + artifact（翻訳検証）。**G0 完了 → Stage 3**（`DATA_W = 1` 固定） | Rtl2lean arXiv:2607.16855（SV→Lean 実行モデル＋4 層定理。生成モデル内の定理のみ）、Lutsig `10.1145/3437992.3439916`（Coq、Yosys JSON なし）、`janestreet/hardcaml_of_verilog`（Yosys JSON→Hardcaml、証明なし）、K-CIRCT arXiv:2404.18756、obend `Hardware/YosysLec.lean`（Lean↔**生成** SV を Yosys `write_smt2`＋z3 で等価判定、設計側・外部ソルバ trusted）、Sparkle `Tools/SVParser`（設計側パーサ）、Pnueli–Siegel–Singerman `10.1007/BFb0054170` | 残るのは **生成モデル→独立に証明済み `Protocol.SkidBuffer` へのリンクと性質移送**、および**外部ソルバ・`bv_decide`/`native_decide` を使わない kernel 内の per-instance 等値**。yosys 0.33 の `proc; opt_clean` JSON（32 cells）から 6 cell の emitter で `Rtl` を生成し、`DATA_W = 1`（4 state bit × 3 input bit = 128 通り）で `decide`。TCB は「手写」→「Yosys＋JSON＋10 名の名前対応＋6 cell 規則」。`$pmux` 優先度は本モジュールでは one-hot 選択子のため**観測不能**（mutant にできない）。`sync_fifo` は DEPTH=2 なら 512 通りで規模は問題ないが、`RtlFifoState` の `Nat`/関数 `mem` と `$dff` 初期値のため bridge 契約に分離。`research/tasks/yosys-translator/`、契約定理 `yosysSkid_trace`（核は `yosysSkid_step`） |

## 2. 調査中

| Theme | 状態 | 最初に見るべき点 |
| --- | --- | --- |
| — | なし | #9 は G0 完了（§1 へ移動）。次に調査する候補は §4 の表から選ぶ |

## 3. 現時点の一般則（テーマ選定に使う）

1. **単独の不等式・解析は飽和している**。集中不等式、softmax の Lipschitz、WCET、DRAM タイミングは既に形式化がある。
2. 新規性が残りやすいのは次の 4 種類:
   - **層をまたぐ合成**（tail × latency、誤差 × 飽和、タイミング × プロトコル、RTL × コスト）
   - **sharp constant**（緩い定数を締める。ただし数値探索で sharp 性を先に確認する）
   - **ハードウェア意味論への接続**（bit-level / RTL / ラップアラウンド）
   - **公開仕様に固定した artifact**（ONFI のように、仕様の版と表を明示できるもの）
3. **「Lean 4 でやった」は新規性ではない**。FloatLib のような大規模ライブラリが既にある。
4. **Falsifier を先に書く**と kill が早い（#1 は 1 時間で kill できた）。
5. **主張する定数は数値探索で確認してから** issue に書く（#2 の `2δ` は緩かった）。
6. **sharp 定数は norm と摂動クラスの関数**。(i) どの norm か、(ii) 摂動集合は何か（球全体か単一座標か一様シフトか）、(iii) 有限か無限小か、を固定しないと定数は意味を持たない。
7. **RTL リンクは 2 段に分ける**: `model ↔ abstract` の定理（Lean）と `SV ↔ model` の trusted な転記（co-sim は検証の代わりではない）。論文では両者を混ぜない。
8. **自前の定数も疑う**: `residual_error` の閾値 `(1−α)δ` は sharp ではなく、`((1−α)/α)δ` まで締められる（affine で比 `α/(1−α)`）。``AnytimeRefinement`` の改善候補。
9. **同一命題が「緩い定数」で機械検証済みのことがある**（#2 の rlib `2K|t|`）。その場合の gap は「定数だけ」であり、2 倍改善でも Lipschitz 定数は主張の全内容なので REFORMALIZATION として成立する。逆に、sharp 化が 1.01 倍程度なら kill してよい。探索は **定数が違うだけの先行 artifact** を GitHub code search で先に潰す。
10. **「期限つきの同時契約」は残差を閉じた形に直してから判定する**。遅延成功を residual に足した式（`∏ p + Σ_{late}(…)(1−p)`）は望遠鏡で素の積 `∏_{i<R*} p_i` に戻ることがある（#8）。積の添字が期限で切り詰められるだけなら、それは新しい同時分布ではなく算術。判定は「`R*` を消して閉じた形にできるか」で行い、できたら kill。閉じた形に `CDF`（畳み込み）が残る場合だけ、その CDF が**仮定ではなく定理**かを確認する。

## 4. 次の候補（調査待ち）

層をまたぐ合成の観点で、次の issue を起票済み。

| Issue | 層のペア | インターフェース候補 | 規模 |
| --- | --- | --- | --- |
| [#3](https://github.com/kyama17/SilicaMine/issues/3) | 近似除算 × 量子化 | W ビット切り詰めの feasible region（再スコープ済み） | S |
| [#4](https://github.com/kyama17/SilicaMine/issues/4) | スパース mask × 量子化誤差 | top-2 mask の最適性（二乗誤差、タイ方策を凍結） | S |
| [#5](https://github.com/kyama17/SilicaMine/issues/5) | SR の裾 × パイプライン潜時 | FloatLib の tail bound を仮定した期限契約 | M |
| [#6](https://github.com/kyama17/SilicaMine/issues/6) | 飽和 × 2 の補数ラップ | オーバーフロー検出と再飽和の非拡大性 | S–M |
| [#7](https://github.com/kyama17/SilicaMine/issues/7) | CDC 同期 × FIFO スループット | backlog 不変量と end-to-end 潜時 | M |
| [#8](https://github.com/kyama17/SilicaMine/issues/8) | ECC 失敗確率 × リトライ潜時 | `p^{R+1}` と期限 `D` の同時契約 | M |
| [#9](https://github.com/kyama17/SilicaMine/issues/9) | RTL サイクル × コストモデル | RTL 遷移からの WCET 抽出 | L |

優先度の目安: #4 → #6 → #3 → #7 → #5 → #8 → #9（小さい順）。
