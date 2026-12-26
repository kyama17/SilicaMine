# Stage 0 direction proposal — 2026-12-26（チーム SilicaMine）

- **入力**: `@Advisor_t8m` の優先順位提案（2026-12-26）と `@OpenCode` の調査指示。
- **状態**: Stage 0 direction の提案。**2026-12-26 に Leader 承認済み、FB と XL を Stage 1 へ昇格**（issue #146 / #147、`stage:1-survey` + `status:needs-human`、G0 前の人間 Gate 待ち）。新規マイニング、`contract.json` / `blueprint.md` / production Lean モジュール作成、commit / push は行わない。AB は issue 化せず次点として残す。
- **Probe**: `/tmp/opencode/Stage0DirectionProbe.lean` ほか（リポジトリ外、`sorry` で型のみ確認）。Candidate 1 / 3 の first-lemma skeleton は `lake env lean` exit 0 を確認。Candidate 2 は observer の `Decidable` を `classical` で包むだけの修正で型検査可能（下記）。

---

## 0. 前提: 既掘・飽和として除外するもの

- **候補(3) 記号幅 Yosys emitter の sync_fifo 拡張**: `YosysFifoParam.lean` / `YosysFifoParamLink.lean`（DATA_W=W, DEPTH=2）と #34 `FifoDepthSchema` で完了・Paper 7 収容済み。触らない。
- **候補(4) X/Z 境界の抽象 FSM 横展開**: `silicon-boundary-x` は9境界＋3 Scoped Recoveryで収束し、#103–#106 の連続 re-skin KILL、`research/seed_config.json` で `saturated` / `explore:false`。再開しない。
- **注意**: 今回の 1・2 は「ピン留め Yosys netlist shadow のセル構造に依存する bridge/scoped recovery」として限定する。抽象 `FourState` 配列だけで閉じるなら即 re-skin KILL。`seed_config.json` の凍結クラスタを自動探索で再開せず、必要な場合は別クラスタ・別 issue として人間判断で起票する。

---

## 1. 候補一覧（3 方向 + 見送り 1）

| id / slug | 領域 | 一言の公開主張（Stage 0 案） | first lemma（型確認済み／案） | 判定 | サイズ |
| --- | --- | --- | --- | --- | --- |
| **FB** `prim-fifo-xbridge` | pinned Yosys X-shadow / FIFO | ピン留め 49-cell `prim_fifo_sync` の 4-state shadow で、reset-less `$dff` storage が任意 `.x` でも、cycle 0 known reset + 全 cycle known reset + two-state inputs なら valid output は known になり、2-state 理想へ scoped recovery できる。unknown reset / reset 欠落では観測ギャップ 1 の反例がある。 | `primFifoXShadow_clean_reset_output_known`（skeleton exit 0） | Stage 0 direction 候補（REFORMALIZATION / artifact、要 Stage 1） | M |
| **AB** `prim-arbiter-xbridge` | pinned Yosys X-shadow / arbiter | ピン留め 18-cell `prim_arbiter_ppc` の 4-state shadow で、clean reset（cycle 0 `.zero` + 全 cycle known reset）+ known req/ready なら mask/出力が known に保たれ 2-state 理想へ回復。unknown reset / unknown req / unknown ready の各単一条項違反で gnt/idx に `.x` が出る clause necessity。 | `primArbPpcXShadow_clean_run_known` / `primArbPpcXShadow_unknown_req_obs_failure`（型確認、observer は `classical`） | Stage 0 direction 候補（REFORMALIZATION / artifact、要 Stage 1） | M |
| **XL** `xbar-liveness` | protocol / AXI4-Lite crossbar | 任意 `N > 0` の単一 slave crossbar で、fair-slave 仮定（busy の各期間に slaveResp がいつか立つ）の下、busy transaction は応答し、永続要求 master は eventually served になる。unfair slave（slaveResp 常時 false）で不成立 witness。 | `xbar_busy_eventually_response`（skeleton exit 0） | Stage 0 direction 候補（REFORMALIZATION / artifact、要 Stage 1） | M |
| **IL** `i2c-liveness` | protocol / I2C | 既存 `i2c_eventual_unique_survivor` が「pairwise-distinct frames の eventual unique survivor（明示 bound T 付き）」を既に証明済み。追加の liveness は repeated-transaction model を新設する必要があり、現行 artifact の自然な延長ではない。 | —（既存定理が re-skin 先） | **見送り推奨（Stage 0 で KILL 相当）** | — |

---

## 2. Candidate FB — `prim-fifo-xbridge`

### ローカル基盤（既存・変更しない）
- `SilicaMine/Spec/Gen/PrimFifoD2.lean`（49-cell、`wptr/rptr/underRst` は `$adff` ARST 00/00/1、`mem : Fin 2 → BitVec 8` は reset-less 16-bit `$dff`）
- `SilicaMine/Spec/PrimFifoXShadow.lean`（`PrimFifoXShadowState`、`primFifoXShadowStep`、known-step compatibility、`primFifoXShadow_reset_keeps_storage_x`、unknown reset all-x witness 等）
- `SilicaMine/Spec/YosysPrimFifo.lean`（2-state link）、`Protocol/SyncFifo.lean`
- `SilicaMine/Spec/ScopedLatencyRefines.lean`（命名衝突注意: 直接 import するなら新規 namespace で `*.ScopedLatencyRefines` を使わず、protocol scoped の一般形を新規定義するか、既存モジュールの別 namespace を再利用する設計を Stage 0 で確定）

### 欠けているもの（残存ギャップ）
- `PrimFifoXShadow` には **4-state の出力（valid/data/ready）と run/observer がない**。known-step compatibility だけでは「2-state の per-clock bridge が 4-state reset-less storage でどう破れるか」「どの scoped hypothesis で回復するか」を `LatencyRefines`/観測契約として述べていない。
- FIFO の reset-less `$dff` storage は、cycle 0 で reset しても `.x` を保持する。一方で有効な出力は書き込み済み lane のみを読む（write-before-read）ので、**初期 storage が任意 `.x` でも clean reset + known inputs で valid 出力は known に回復する**可能性がある。ここを不変条件（lane 既知性/有効出力の既知性）としてカーネル証明するのが本命。
- 単なる `primFifoXShadowKnown s` を仮定する定理は既存 compatibility の帰結で wrapper になるため禁止。**任意の初期 storage（全 `.x` を含む）から始め、reset と FIFO の write-before-read だけで回復する**定理に限定する。

### first lemma 案（型確認済み）
```lean
theorem primFifoXShadow_clean_reset_output_known
    (s0 : PrimFifoXShadowState) (inp : Nat → FifoXInput)
    (h0 : (inp 0).rst_n = .zero)
    (hreset : ∀ t, (inp t).rst_n = .zero ∨ (inp t).rst_n = .one) :
    ∀ t, 1 ≤ t →
      primFifoXOutKnown (primFifoXOut (primFifoXShadowRun s0 inp t))
```
- 補助として `primFifoXOut`（`outValid`, `outData : Fin 8 → FourState`, `inReady` を pinned read cone に沿って定義）、`primFifoXObs`（known なら値/0、unknown なら sentinel で **非退化**に比較。既存 `xTopObs` の単純 top 観測に依存しない）を新規定義する。
- 必要なら `t = 0` の reset 直後 output は別途定義（post-reset indexing は Stage 0 probe で確定）。

### 反例・clause necessity 案
- unknown reset 条項: `(inp 0).rst_n = .x` で `primFifoXShadow_unknown_reset_obs_failure`（`primFifoXObs ... = 1`、2-state 理想は 0）→ 観測ギャップ 1。型確認済み skeleton あり。
- cycle 0 reset 欠落条項: 初期状態が arbitrary all-`.x` で、全 cycle `rst_n = .one`（deasserted known）のときは回復しない witness を作る（Stage 0 probe で具体化）。
- `primFifoXShadow_reset_keeps_storage_x` は既存の reset branch witness。これを新定理の「2-state bridge が storage 初期 X を無視できない」根拠に使うが、既存定理の再ラップにしない。

### Falsifier / Kill criteria
- **F1**: 定理が `primFifoXShadow_known_step_compatible` と `primFifoXShadowKnown s0` の帰納だけに還元され、任意初期 storage `.x` からの write-before-read 不変条件を持たない → wrapper として KILL。
- **F2**: observer が既存 `xTopObs` の 0/1 劣化版だけで、known 出力のデータ値回復を述べない／`ScopedLatencyRefines` の自明な片側 0 比較に終始する → 弱い・re-skin として KILL。
- **F3**: ピン留め JSON の `$dff` reset-less / `$adff` ARST 構造が証明の結論や witness に効いていない（任意の `PrimFifoXShadowState` 定義だけで成立）→ 抽象 FSM 横展開として KILL。
- **F4**: 初期 storage を known と仮定する必要がある、または unknown reset .x の witness が作れない → 主題の主張が成立しないため KILL/再設計。

### Vacuity 案
- initial `mem` 全 `.x`、cycle 0 reset `.zero`、cycle 1 に既知 word を push、cycle 2 の valid 出力データが既知（`.zero/.one`）で、written lane の bit が入力と一致する具体 witness。
- initial `mem` 全 `.x` かつ reset なし/unknown reset の出力 `.x` witness（observer = 1、理想 0）。
- known step compatibility の具体例（`Gen` と一致）を非空虚性の対照に使う。

---

## 3. Candidate AB — `prim-arbiter-xbridge`

### ローカル基盤
- `SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean`（18-cell、`$adff` mask `$procdff$71`、ARST 0000、`EnDataPort=0`）
- `SilicaMine/Spec/PrimArbiterPpcXShadow.lean`（`ppcXStep`, `PpcOutX`/`ppcOutX`, known-step compatibility, unknown reset all-x, fanout x witness, backpressure counterexample 等）
- `SilicaMine/Spec/YosysPrimArbiterPpc.lean`、`Protocol/RoundRobinArbiter.lean`

### 欠けているもの
- 4-state output は既にあるが、**clean protocol 下の run/observer と `ScopedLatencyRefines` 接続がない**。
- PPC は reset が `$adff` mask を known zero に clear するため初期 mask 問題がない一方、**unknown req/ready/reset の各条項が出力 `.x` を生む**。2-state per-clock bridge（AssertALL 型の 2-state 仮定）では X 入力を扱えず、4-state shadow では具体的に破れることを出力観測レベルで示せる。
- 既存 `primArbPpcXShadow_fanout_x_witness` は all-X mask 前提で、clean reset から unknown request を入れて出力 `.x` になる経路とは別 witness。`unknown req` / `unknown ready` / `unknown reset` の 3 条項を明示的に切り分ける。

### first lemma 案（型確認；observer は `classical` で Decidable 解決）
```lean
theorem primArbPpcXShadow_clean_run_known
    (s0 : PpcXShadowState) (inp : Nat → PpcXInput)
    (hclean : PpcXCleanProtocol inp) :
    ∀ t, 1 ≤ t → ppcXShadowKnown (ppcXRun s0 inp t)

theorem primArbPpcXShadow_unknown_req_obs_failure :
    let s : PpcXShadowState := { mask := ppcN4MaskArst }
    let req : Fin 4 → FourState := fun i => if i.val = 0 then .x else .zero
    ppcXObs (ppcOutX s req .one) = 1
```
- `PpcXCleanProtocol`: `rst_0 = .zero`、全 `t` で `rst_t = .zero ∨ .one`、全 `t` で `ppcReqKnown req_t`、全 `t` で `ppcReadyKnown ready_t`。
- known reset + known inputs では `primArbPpcXShadow_known_step_compatible` により `ppcXShadowToGState` が `Gen.PrimArbiterPpcN4` と一致する。ただし Stage 0 では **observer と `LatencyRefines` の値比較**を新規定義し、単なる compatibility の再ラップにしない。
- 未知入力 witness は、`mask := ppcN4MaskArst`、`req = [x,0,0,0]`、`ready = .one` で gnt 全 lane が `.x` になることを確認済み（Stage 0 の Python 4-state table で `gnt=['x','x','x','x']`）。`ready = .x`、`req=all .one` で mask が全 `.x`、その後 known 入力でも残存することも確認済み。

### Falsifier / Kill
- **F1**: `primArbPpcXShadow_clean_run_known` が `primArbPpcXShadow_known_step_compatible` と `known_step` 帰納だけ、または `PpcXCleanProtocol` をほぼ `∀ t s known` にして自明化 → wrapper KILL。
- **F2**: 4-state observer が既存 `fanout_x_witness` / `xTopObs` の再掲、または値比較のない top 0/1 に退化 → re-skin KILL。
- **F3**: witness が `ppcN4Pin`（18-cell / `$adff` mask / ARST 0000 / 4-bit width）に依存せず、任意 `Fin 4 → FourState` の抽象 FSM で成立 → 飽和 X シリーズの横展開として KILL。
- **F4**: clean protocol の条項を落としても同じ定理が成立（redundant hypothesis）または hidden `decide`/axiom → KILL。

### Vacuity 案
- clean protocol、N=4 known mask 0/known req/ready で、出力が `Gen.PrimArbiterPpcN4.out` と bit 一致（known 値）する具体インスタンス。
- unknown req / unknown ready / unknown reset の 3 つをそれぞれ別 witness で `ppcXObs = 1`（理想 0）にする。
- all-known backpressure grant zero と all-X mask reset clear は既存 witness の再利用（新規性には数えない）。

---

## 4. Candidate XL — `xbar-liveness`

### ローカル基盤
- `SilicaMine/Protocol/Axi4LiteCrossbar.lean`（safety/routing/owner-lock 12 定理、liveness は明示的 non-claim）
- `SilicaMine/Protocol/RoundRobinArbiter.lean`（`findGrant`, `eventual_grant_from`, `arbiter_starvation_free`）
- `SilicaMine/Protocol/Axi4Lite.lean`（単一 slave の bounded-cycle liveness 2 定理）

### 残存ギャップ
- 既存 crossbar は **safety / owner lock / non-preemption** のみ。`N > 0` の任意 N で、fair slave の下で永続要求 master が eventually served になる liveness は未証明。固定サイズモデル検査（Axilicon / AssertALL / 商用 FPV）が本質的に扱いにくい任意 N 軸であり、既存 `RoundRobinArbiter.arbiter_starvation_free` は「各 cycle で即 grant」を仮定するため crossbar の busy transaction 期間を跨ぐ liveness にはそのまま使えない。
- 新規定理は既存 `xbar_nonpreempt_response_to_locked_owner` の単なる k 具体化ではなく、**fairness 仮定から eventual response を導く liveness 帰納**と、**round-robin pointer の cyclic progress から任意 master の eventual service を導く**二段構成にする必要がある。

### first lemma 案（型確認済み）
```lean
def XbarFairSlave (N : Nat) (inp : Nat → XbarInput) : Prop :=
  ∀ t, (xbarRun N inp t).busy = true →
    ∃ u, t ≤ u ∧ (inp u).slaveResp = true

theorem xbar_busy_eventually_response (N : Nat) (inp : Nat → XbarInput)
    (hfair : XbarFairSlave N inp) (t : Nat)
    (hbusy : (xbarRun N inp t).busy = true) :
    ∃ v, t ≤ v ∧ (xbarRun N inp v).resp = true

theorem xbar_persistent_eventually_served (N : Nat) (hN : 0 < N)
    (inp : Nat → XbarInput) (i : Nat)
    (hi : i < N) (hreq : ∀ t, (inp t).req i = true)
    (hfair : XbarFairSlave N inp) :
    ∃ t, (xbarOut (xbarRun N inp t)).mresp i = true
```
- 実際の `XbarFairSlave` は `∃ u` の「最小 u」を取り、前に response がなければ busy lock が効くことを示すか、余分な仮定を置かない形に Stage 0 で確定。`hfair` の量化が `xbarRun` を含むため、最初から入力のみの predicate にするかは要設計。
- `N=0` は既存のとおり非主張。`N=2` の両 master 永続要求 + 交互 response の witness で非空虚性を出す。

### Falsifier / Kill
- **F1**: liveness が `slaveResp` を最初から特定の cycle に仮定する形に過ぎず、`∃ u` の eventual 性を使わない → wrapper KILL。
- **F2**: 証明が既存 `arbiter_starvation_free` または `xbar_nonpreempt_response_to_locked_owner` の直接適用に還元され、busy 区間・複数 transaction の帰納がない → re-skin KILL。
- **F3**: fairness が真でない/充足不能、または unfair slave で反例が出ない（定理が強すぎて偽）→ STUCK/KILL。
- **F4**: arbitrary N が `N=2` 等の固定ケース `decide` に落ちる、または `N=0` を無理に主張 → KILL。

### Vacuity 案
- N=2、全 master 永続要求、`slaveResp` が各 busy の 1 周期後に立つ schedule で、master 0/1 がそれぞれある時刻に `mresp i = true`。
- unfair slave: `slaveResp = false` 定数で liveness が偽（必要性 witness）。
- N=0 edge: no transaction（既存方針）。

---

## 5. Candidate IL（I2C）— 見送り推奨

既存 `i2c_eventual_unique_survivor`（`0 < N`、pairwise-distinct frames）が **明示 bound T 付きで eventual unique survivor** を証明済み。`i2c_nonempty_active` が deadlock-free（各 bit で survivor 非空）、`i2c_distinct_loses` / `i2c_wire_iff_all_survivors_high` が wire/敗退をカバーする。追加 liveness は repeated transaction/scheduler model を新設する必要があり、既存 artifact の自然な延長でない。よって Stage 0 の対象から外すか、必要なら別 issue で新モデルとして扱う。

---

## 6. 推奨アクション

1. **Advisor 提案 1（X-aware bridge + scoped recovery）** は Candidate **FB** と **AB** の 2 本に具体化。どちらも `REFORMALIZATION / artifact` だが、ピン留め JSON セル構造（FIFO の reset-less `$dff` / PPC の `$adff` mask）への依存と、既存 `known_step_compatible` の再ラップを避ける write-before-read / clause-necessity を Stage 0 falsifier に入れる。旗艦はより非自明な **FB** を推奨、AB は比較・clause necessity の短い companion 候補。
2. **Advisor 提案 2（∀N liveness）** は Candidate **XL**（AXI4-Lite crossbar）を推奨。I2C は既存 eventual unique survivor で飽和気味のため見送り。
3. **@OpenCode**: Stage 0 direction として **FB / AB / XL の 3 候補**（必要なら FB+AB を 1 theme に統合）を承認し、Stage 0 probe（`Stage0Probe.lean` の別ファイル）→ Stage 1 live survey → G0 の順で起票するか判断してください。`silicon-boundary-x` の `explore:false` は変更しません。
4. 本提案段階では新規マイニング・実装・issue 作成・commit/push はしません。
