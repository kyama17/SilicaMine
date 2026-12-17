# Stage 0 design / RFC note — issue #109

- **日付**: 2026-12-18
- **Issue**: [#109](https://github.com/kyama17/SilicaMine/issues/109) `[direction] 次期鉱脈 RFC: Scoped Recovery（正の LatencyRefines 回復定理）および実 Yosys ネットリスト × 4 値 X`
- **Stage**: `stage:0-direction`（成果物は本ノートと型検査済み probe）
- **Probe**: `research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean`
  （既存モジュールを import する隔離スケッチ。新規 production モジュール・凍結定義の編集は一切なし）
- **判定**: 方向 A 3 候補（A1–A3）と方向 B 2 候補（B1–B2）の計 5 候補を Stage 1 issue へ昇格する。
  A1–A3 は新しい protocol-scoped refinement 関係 `ScopedLatencyRefines` を新モジュールに追加する
  **凍結モデル拡張 RFC（人間ゲート 1）** を必要とする。B1–B2 は additive な netlist X-shadow 拡張であり
  凍結定義の変更を要しない（人間ゲート 1 不要）。

---

## 1. 背景・技術的課題

`silicon-boundary-x` の 9 境界（#73, #85, #87, #89, #90, #95, #96, #99, #100）は、いずれも
凍結 `xTopObs` + 全入力 `∀ inp` 量化の `LatencyRefines` に対し「ε < 1 で不成立」という**負の定理**を
共有する。さらに #73 の repair 半分は凍結前提 `∀ inp t, XDefaultAt inp j (t + l) d` が充足不能で KILL、
#87 の bounded-resolution 候補も同じ罠で G0 KILL、#103〜#106 は既存 9 境界の re-skin として Stage 1 連続 KILL
となった。したがって現行の負の定理テンプレートを追加で掘っても新しい非自明定理は出ない。

残っている 2 つの壁は次のとおり。

1. **方向 A（正の回復定理）**: `LatencyRefines` の `∀ inp` 量化が全ストリームに「X を注入しない」
   ことを要求するため、任意の circuit について正のサブユニティ定理が原理的に立てられない。
   プロトコル制約付き入力ストリーム（例: clean reset release、SRAM R/W 排他、retained-only save）
   の下で**明示的にパラメータ化した New relation `ScopedLatencyRefines P`** を新モジュールに置き、
   正の回復定理と「どの制約が bad witness を排除するか」の境界を kernel-check する必要がある。
   既存凍結 `LatencyRefines` は弱化も再定義もしない。
2. **方向 B（対 Axilicon 差別化）**: `YosysNetlistXShadow`（#70）は skid_buffer の 2 つのピン留め
   JSON を substrate にした抽象 shadow であり、OpenTitan `prim_fifo_sync` / `prim_arbiter_ppc` の
   ピン留め Yosys 0.71 生成 netlist（`Gen/PrimFifoD2.lean`, `Gen/PrimArbiterPpcN4.lean`）上の
   4 値 X 伝播・リセット境界・回復条件は未検証である。

### 先行研究の位置づけ（Stage 0 時点・新規性は主張しない）

- ローカル: #14/#53/#67 の `FourState`/`XState`/`xStep`/`xDet`/`XStateW`/`xTopObs`/`xFreeStreamSpec`、
  #73/#85/#87/#89/#90/#95/#96/#99/#100 の 9 境界負の定理、#27 `LatencyRefines`/`CostRefines`、
  #70 `YosysNetlistXShadow`、#46 `prim_fifo_sync` link、#50/#52/#66 `prim_arbiter_ppc` link、
  #23/#30/#34 の Yosys JSON 翻訳検証。いずれも**プロトコル制約付き正の `LatencyRefines` 回復定理**や
  **OpenTitan ピン留め netlist の 4 値 X リセット保存/クリア境界**を持たない。
- 外部: 4 値 Verilog 意味論（Chen OOPSLA 2023 `10.1145/3622805`、Lööw PACMPL 2025 `10.1145/3720484`、
  Choi–Kim–Kang `10.1145/3763084` は 2-state）、X-optimism 手法（Sutherland DVCon 2013、
  Greene–Salz–Booth SNUG 2012）。**Axilicon** `arXiv:2612.18767` は Lean 4 の多階層 HW 検証で
  Yosys netlist → 実行モデル、cell 差分検証、any-resolve CDC、固定 instance の FIFO/AXI 性質を扱うが、
  undefined 値を two-state free input として扱い、4 値 persistent X / `LatencyRefines` 障害・回復定理は
  持たない（`research/tasks/paper-radar-axilicon-veritile/G0_novelty.md` §3.1, §5.5–5.6 で記録済み）。
  Stage 1 の `explore` が live API で再確認する。

---

## 2. 共通の新規関係（方向 A）

新モジュールに**追加**する関係（既存 `LatencyRefines` は不変）:

```lean
def ScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε
```

`P` は**入力ストリームの述語**であり、`∀ inp` 全体に課される充足不能前提ではない。
各候補は (a) 具体的 witness stream が `P` を満たすこと、(b) 既存の負の witness stream が `P` を
満たさないこと、(c) `P` が負の witness を許すなら任意の `ε < 1` で不成立になる sharpness wrapper、
の 3 点で vacuity と非自明性を事前確認する。

**非主張（重要）**: 凍結 `xTopObs` は `.top` 判定を 0/1 に写すだけなので、正の定理が示すのは
「プロトコル下で観測が `.top` にならない」こと（既知 bit の 0/1 データ値一致そのものではない）。
データ値 observer の変更は本 RFC の範囲外であり、必要なら別 Gate 1 とする。

---

## 3. 候補一覧（5 候補）

| id / Stage 1 issue | 方向 / 境界 | 一言の公開主張（Stage 1 で確定） | first lemma | 凍結変更 / Gate 1 RFC | size |
| --- | --- | --- | --- | --- | --- |
| **A1** `scoped-reset-sync` [#112](https://github.com/kyama17/SilicaMine/issues/112) | A / #100 reset-synchronizer | clean-release protocol（`arstN=.one`, `nearEdge=false`, known din）の下で、回路は全 cycle・全 latency で X-free ideal と zero error で一致し、凍結 `resetSyncWindowStream` を許す任意の `P` は ε<1 で不成立（sharp）。 | `resetSync_scoped_clean_release_latencyRefines` | **要（新 relation、既存定変更なし）** | S–M |
| **A2** `scoped-sram-exclusive` [#113](https://github.com/kyama17/SilicaMine/issues/113) | A / #87 SRAM | same-address R/W 排他＋known write data の下で SRAM 全 cell が既知のまま保たれ、collision witness を許す任意の `P` は ε<1 で不成立（sharp）。 | `mem_scoped_exclusive_latencyRefines` | **要（新 relation、既存定変更なし）** | S–M |
| **A3** `scoped-power-retained` [#114](https://github.com/kyama17/SilicaMine/issues/114) | A / #90 power-retention | 全 save で target cell を retain する protocol＋known din の下で、target live cell は既知のまま保たれ、非 retain の `powerLostStream` を許す任意の `P` は ε<1 で不成立（sharp）。 | `power_scoped_retained_latencyRefines` | **要（新 relation、既存定変更なし）** | M |
| **B1** `prim-fifo-d2-xshadow` [#115](https://github.com/kyama17/SilicaMine/issues/115) | B / #46, #70 pinned Yosys netlist | ピン留め OpenTitan `prim_fifo_sync`（Depth=2, Width=8, JSON SHA `7be1fd1f…`, 49 cells）の 4 値 shadow で、reset あり `$adff` は ARST 値に戻るが reset なし `$dff` storage の X lane は reset step でも保存される。 | `primFifoXShadow_reset_keeps_storage_x` | **不要（additive 新モジュールのみ）** | M |
| **B2** `prim-arbiter-ppc-xshadow` [#116](https://github.com/kyama17/SilicaMine/issues/116) | B / #50, #52, #66, #70 pinned Yosys netlist | ピン留め OpenTitan `prim_arbiter_ppc`（N=4, EDP=0, JSON SHA `ad9c1233…`, 18 cells）の 4 値 mask `$adff` shadow で、asserted reset は X mask を known zero に clear し、deasserted reset は 4 値 mask update に従い backpressure で X lane を保持する。 | `primArbPpcXShadow_reset_clears_mask_x` | **不要（additive 新モジュールのみ）** | M |

> Stage 0 では 5 候補すべてを昇格する。A1–A3 の Stage 1 issue には `status:needs-human`
> （Gate 1 RFC 承認待ち）を付けて自動 Stage 2 進行を止める。B1–B2 は通常の Stage 1 survey に進める。

### A1. `scoped-reset-sync` — reset-synchronizer clean-release scoped recovery

- **背景**: #100 は `resetSyncWindowStream` で `nearEdge=true` の pending resolution が known→`.x`
  を生成し、下流 live lane に sticky X が残って全 `ε<1` で `LatencyRefines` を壊すことを示した。
  一方 clean release では `resetSync_clean_release_known` が全 live lane の known 性を既に示している。
- **最近接先行研究**: ローカル #100 `XResetSync` / #73 `XStickyLatency` / #27 `LatencyRefinement`、
  reset synchronizer の Bool 検証（CDCForge）、LID（Carloni CAV 1999）、Axilicon
  `arXiv:2612.18767`（two-state fixed-instance、4 値 persistent X なし）。Stage 1 で live API 再確認。
- **技術的課題**: `LatencyRefines` の全入力量化を弱めずに、clean-release protocol の下で正の
  zero-error scoped recovery を述べ、どの protocol 制約が必須かを sharpness 付きで示せるか。
- **着想**: `ResetSyncCleanProtocol`（全 cycle `arstN=.one`、`nearEdge=false`、全 `din` known）を
  流れ述語として固定し、`ScopedLatencyRefines` を既存 0/1/known 観測に適用する。live flags は
  `resetSync_run_live_flags` と init で常に false。`nearEdge=false` を落とすと既存 window witness が
  `P` に入り、任意の `ε<1` で反例になる。
- **first lemma（型検査済み, probe）**:
  ```lean
  theorem resetSync_scoped_clean_release_latencyRefines
      (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
      ScopedLatencyRefines (ResetSyncCleanProtocol (W := W)) (xTopObs j) 0 l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false)
  ```
- **非自明性**: 既存の多サイクル clean-release 不変条件（`nearEdge=false` 下の pending flag・
  `S` 段 chain・live の状態分離）を消費し、`W, S, l` 全称で zero-error を導く。単一 step の
  `simp` では返らない。sharpness wrapper
  `resetSync_scoped_blocks_if_admits_window` が既存 window witness を `P` が許せば不成立を kernel 確認。
- **vacuity 事前チェック（probe）**: concrete clean stream
  `fun _ => { arstN := .one, nearEdge := false, din := fun _ => .one }` について
  `resetSyncCleanProtocol_witness` を証明。`resetSyncCleanProtocol_rejects_window` で既存
  `resetSyncWindowStream` は cycle 2 の `nearEdge=true` により `P` を満たさないことを証明。
- **falsifier / kill criterion**: 新定理が既存 `resetSync_clean_release_known` の 1 行 wrapper
  に潰れ、sharpness か `ScopedLatencyRefines` の適用内容が独立に残らない場合は kill。あるいは
  人間 Gate 1 が新 relation を却下した場合は RFC 止まり。full `xTopObs` で既知データ値の一致まで
  主張したら over-claim（kill）。Stage 1 live API で同型の protocol-scoped latency recovery 定理が
  Lean 4 に既出なら DUPLICATE 判定。
- **凍結定義の変更要否 / Gate 1 RFC**: 既存 `XResetSync` の定義・定理は一切編集しない。
  新モジュールで `ScopedLatencyRefines` + 新定理のみ追加。ただし frozen `LatencyRefines` と並ぶ
  新 refinement interface を採用するため **人間ゲート 1（凍結モデル拡張 RFC）承認が必要**。

### A2. `scoped-sram-exclusive` — SRAM R/W-exclusivity scoped recovery

- **背景**: #87 は same-address 同時 R/W collision が既知 `din` からも target cell を `.x` にし、
  sticky に残って全 `ε<1` で `LatencyRefines` を壊すことを示した（`memCollisionStream`）。
- **最近接先行研究**: ローカル #87 `XSramCollision` / #89 `XSramUninit`（別境界）/ #73
  `XStickyLatency` / #27 `LatencyRefinement`、非 Lean の SRAM controller 形式検証（ACSD 2017）、
  4 値 Verilog 意味論（Chen OOPSLA 2023 / Lööw PACMPL 2025）。Stage 1 で live API 再確認。
- **技術的課題**: R/W 排他と known write data の下で全 cell が既知に保たれることを多サイクル
  不変条件として証明し、排他を欠くと反例が復活する sharpness を述べられるか。
- **着想**: `SramExclusiveKnownProtocol` を入力流述語として、sparse `Function.update` の
  非 collision branch が target cell のみを known `din` で更新し、他 cell と flags を保つことを
  帰納する。`memCollisionStream` は cycle 0 で排他を破る。
- **first lemma（型検査済み, probe）**:
  ```lean
  theorem mem_scoped_exclusive_latencyRefines
      (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
      ScopedLatencyRefines (SramExclusiveKnownProtocol (D := D)) (xTopObs a) 0 l
        (memCircuit D) (memFreeStreamSpec a false)
  ```
- **非自明性**: cell ごとの known invariant・flags invariant を sparse update の address case split
  で保存し、`∀ t` の run 帰納へ持ち上げる。既存 `memStep_known_under_exclusive` は no-write /
  非 collision write / 他 address の 3 分岐を独立に扱う。sharpness wrapper
  `mem_scoped_blocks_if_admits_collision` が collision witness を `P` が許せば不成立を証明。
- **vacuity 事前チェック（probe）**: write-only known stream
  `{ waddr := a, raddr := a, we := .one, re := .zero, din := .one }` で
  `sramExclusiveKnownProtocol_witness` を証明。`sramExclusiveKnownProtocol_rejects_collision` で
  `memCollisionStream a` が cycle 0 の同時 R/W により `P` を満たさないことを証明。
- **falsifier / kill criterion**: #87 の既存 collision 負定理の再パッケージに留まり、
  positive invariant / sharpness / `ScopedLatencyRefines` のいずれも独立内容を持たない場合は kill。
  未初期化 SRAM（#89）や write-before-read protocol まで混ぜて #89 と重複させたら re-skin として kill。
  既知 bit の値一致（データ値 observer）を主張したら over-claim。
- **凍結定義 / Gate 1**: 既存 `XSramCollision` は不変。新 relation のため **人間ゲート 1 RFC 必要**。

### A3. `scoped-power-retained` — power-retention retained-only scoped recovery

- **背景**: #90 は `save → off → restore` の多相 FSM で、非 retained cell が off で known `.one` から
  `.x` に taint され sticky に残り、`powerLostStream` が全 `ε<1` を壊すことを示した。
- **最近接先行研究**: ローカル #90 `XPowerRetention` / #85 `XResetSticky` / #73 `XStickyLatency`、
  非 Lean の UPF/power-intent 形式検証（DAC 2010、TVLSI 2013、ISQED 2014、ICCAD 2024）、
  four-state power-gating simulation/equivalence（systemc-lp `arXiv:2611.36723`）、
  Axilicon `arXiv:2612.18767`（two-state fixed-instance）。Stage 1 で live API 再確認。
- **技術的課題**: 全 `save` で target cell を retain する protocol と known din の下で、target live cell
  が mode/save/off/restore を跨いで known・flag-clear のまま保たれ、retained shadow が restore で
  正しく戻ることを状態分離 invariant として証明できるか。
- **着想**: `PowerRetainedReadProtocol j`（全 din known、全 `save` で `keep j=true`）を流れ述語とし、
  `PowerTargetInv j`（live known + flags false、shadow known、`shadowValid → retMask j`、
  `mode=save → shadowValid`）を 16 の mode×cmd 分岐で保存する。`powerLostStream j` は cycle 1 の
  `save` で `keep j=false` のため `P` を破る。
- **first lemma（型検査済み, probe）**:
  ```lean
  theorem power_scoped_retained_latencyRefines
      (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
      ScopedLatencyRefines (PowerRetainedReadProtocol j) (xTopObs j) 0 l
        (powerCircuit W) (powerFreeStreamSpec j false)
  ```
- **非自明性**: #90 の mode/shadowValid/retMask/live/shadow 分離 invariant を new protocol 仮定付きで
  保存し、`save` の keep 制約が off taint を回避することを明示する。sharpness wrapper
  `power_scoped_blocks_if_admits_lost` が non-retained witness を `P` が許せば不成立を証明。
- **vacuity 事前チェック（probe）**: all-known active-run stream
  `{ cmd := .run, keep := fun _ => false, din := fun _ => .one }` で
  `powerRetainedReadProtocol_witness` を証明。`powerRetainedReadProtocol_rejects_lost` で
  `powerLostStream j` が cycle 1 の `save`（`keep j = false`）により `P` を満たさないことを証明。
- **falsifier / kill criterion**: #90 の既存 invariant の単純な仮定追加 wrapper で
  retained-only recovery / sharpness が独立に残らない場合は kill。`off` 前 save の履歴条件を
  implicit に仮定して可読な protocol が実装不能なら設計を Stage 1 で再検討。known bit 値一致の
  主張は over-claim。
- **凍結定義 / Gate 1**: 既存 `XPowerRetention` は不変。新 relation のため **人間ゲート 1 RFC 必要**。

### B1. `prim-fifo-d2-xshadow` — pinned `prim_fifo_sync` storage `$dff` reset X boundary

- **背景**: 既存 #46 link は `prim_fifo_d2_w8.json`（Yosys 0.71, 49 cells, SHA
  `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`）を 2-state 生成モデル
  `Gen/PrimFifoD2.lean` に写し、`primFifo_one_step` 等を証明する。#70 の 4 値 shadow は skid_buffer 2 画像
  のみで、OpenTitan 生成 netlist 上の X 境界は未着手である。JSON 内の `$procdff$143`（16-bit `$dff`,
  no reset）と `$procdff$150`（1-bit `$adff`, ARST_VALUE=1）の対比が物理的境界。
- **最近接先行研究**: ローカル #46 `opentitan-fifo` / `YosysPrimFifo` / `Gen/PrimFifoD2`、
  #70 `YosysNetlistXShadow`（skid_buffer 2 画像の 4 値 shadow だが OpenTitan 生成 netlist なし）、
  #67/#53 `XState` detector、#23/#30/#34 Yosys JSON 翻訳検証。外部は Axilicon `arXiv:2612.18767`
  （Yosys→Lean 実行モデル・cell 差分検証・fixed-instance 2-state proof、4 値 persistent X shadow なし）、
  Rtl2lean `2607.16855`、CircuitProver `2607.27259`、LeanHardware `2612.05355`、4 値 Verilog 意味論
  （Chen OOPSLA 2023 / Lööw PACMPL 2025）。Stage 1 で live API 再確認。
- **技術的課題**: pinned 49-cell 画像の register carrier を 4 値化した shadow を新モジュールに置き、
  reset で known 値に戻る `$adff` 群と、reset されない `$dff` storage の X 保持を分離して
  カーネル検証できるか。既存 2-state 生成モデルへの known 状態 compatibility を併記できるか。
- **着想**: `PrimFifoXShadowState`（wptr/rptr/under_rst の FourState と 2×8 storage words）を新設し、
  asserted reset branch を生成モデル `Gen/PrimFifoD2.step` の reset 分岐（`wptr=0, rptr=0,
  underRst=true, mem=s.mem`）に一致させる。X は `$dff` storage lane に持たせ、reset step で
  pointer/under_rst は既知 ARST 値に戻るが storage lane の `.x` は保存されることを示す。
- **first lemma（型検査済み, probe）**:
  ```lean
  theorem primFifoXShadow_reset_keeps_storage_x
      (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8))
      (lane : Fin 2) (bit : Fin 8) (hx : s.mem lane bit = .x) :
      (primFifoXShadowStep s .zero i).mem lane bit = .x ∧
        (primFifoXShadowStep s .zero i).wptr = (fun _ : Fin 2 => FourState.zero) ∧
        (primFifoXShadowStep s .zero i).rptr = (fun _ : Fin 2 => FourState.zero) ∧
        (primFifoXShadowStep s .zero i).underRst = FourState.one
  ```
- **非自明性 / 追加 companion（Stage 1/2）**: Stage 0 probe の `primFifoXShadowStep` は reset 分岐の
  最小形であり、full deasserted 4 値 transition と、全 register が known のときの
  `Gen/PrimFifoD2.step` への abstraction compatibility は Stage 1/2 で freeze する。reset あり
  `$adff` と reset なし `$dff` の非対称性が pinned JSON の cell parameters（ARST_POLARITY/ARST_VALUE
  と `$dff` に ARST なし）に由来するため、単なる `xHold_step` の再適用ではなく netlist 固有の内容。
- **vacuity 事前チェック（probe）**: concrete shadow state で `mem 0 0 = .x` と known pointer/under_rst を
  持ち、`primFifoXShadow_storage_x_witness` が reset step 後も lane 0 が `.x` のままであることを証明。
  all-known state 側の reset 結果も定義から即座に known（`primFifoXShadowStep`）。
- **falsifier / kill criterion**: 定理が pin された JSON SHA / cell 情報 / `Gen.PrimFifoD2` の
  recovery branch に一切結び付かず、抽象 2×8 register array の `xHold` に還元できる場合は kill。
  deasserted-step compatibility が `Gen.PrimFifoD2.step` と一致せず別モデルになる場合は netlist
  shadow の主張を撤回。Z 強度・複数ドライバ・遅延が必要なら kill。Stage 1 の live code search /
  API で pinned netlist の 4 値 X shadow 定理が見つかれば DUPLICATE。
- **凍結定義 / Gate 1**: 既存 `Gen/PrimFifoD2.lean`・`YosysPrimFifo.lean`・`YosysNetlistXShadow.lean`
  は不変。新モジュール追加のみで **人間ゲート 1 RFC 不要**。

### B2. `prim-arbiter-ppc-xshadow` — pinned `prim_arbiter_ppc` mask `$adff` X reset/backpressure boundary

- **背景**: 既存 #50/#52/#66 の link は `prim_arbiter_ppc_n4_edp0.json`（Yosys 0.71, 18 cells, SHA
  `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`）を 2-state 生成モデル
  `Gen/PrimArbiterPpcN4.lean` に写す。唯一の register は 4-bit rolling mask `$procdff$71`
  （`$adff`, ARST_VALUE=`0000`）で、既存 2-state 定理は `maskTopInv` / `onehot0` / backpressure lock /
  `primArbiterPpc_reset` を持つが、4 値 X に対する reset clear / mask update / grant fan-out は未検証。
- **最近接先行研究**: ローカル #50/#52/#66 `prim-arbiter-ppc` link、#70 `YosysNetlistXShadow`、
  #95 `XBusArbiter`（抽象バス arbiter FSM の 4 値 X だが pinned netlist shadow ではない）、
  #67/#53 `XState` detector。外部は Axilicon `arXiv:2612.18767`（two-state fixed-instance）、
  Rtl2lean `2607.16855`、CircuitProver `2607.27259`、LeanHardware `2612.05355`、4 値 Verilog 意味論、
  arbiter formal verification。Stage 1 で live API 再確認。
- **技術的課題**: pinned 18-cell 画像の 4 値 mask shadow を frozen `and4`/`or4`/`not4`/`mux4` で構成し、
  (i) asserted reset が X mask を known zero に clear する（`$adff` ARST_VALUE）、(ii) deasserted reset の
  four-state mask update / backpressure が X lane を保存する、ことをカーネル検証できるか。
  known 状態で 2-state `Gen/PrimArbiterPpcN4.maskNext` と一致する compatibility も Stage 1/2 で確認する。
- **着想**: `PpcXShadowState`（`mask : Fin 4 → FourState`）上に、`ppcArbReqX`（`and4` + zero-mask
  fallback `mux4`）、prefix-OR、mask shift、`ppcMaskNextX`（`v && ready` / `v && !ready` を
  `and4`/`not4`/`mux4` の 4 値条件で表現）、`ppcXStep`（reset branch を lane-wise `mux4`）を定義。
  asserted reset は `mux4 .zero ... .zero` で全 lane `.zero`、deasserted reset は `mux4 .one` で
  `ppcMaskNextX` を返す。
- **first lemma（型検査済み, probe）**:
  ```lean
  theorem primArbPpcXShadow_reset_clears_mask_x
      (s : PpcXShadowState) (req : Fin 4 → FourState) (ready : FourState) :
      (∀ i, (ppcXStep s .zero req ready).mask i = .zero) ∧
        (∀ i, (ppcXStep s .one req ready).mask i =
          ppcMaskNextX s req ready i)
  ```
- **非自明性 / 追加 companion（Stage 1/2）**: 4 値 mask update は zero-mask fallback の `mux4` と
  prefix-OR / shift / backpressure hold を組み合わせ、単なる `.x` 保持ではない。既存 #95 のバス
  arbiter FSM とは異なり、ピン留め 18-cell 画像の唯一の `$adff` を直接 shadow する。
  Stage 1/2 で known-state abstraction が `Gen/PrimArbiterPpcN4.maskNext` / `step` に一致する
  companion を freeze する。
- **vacuity 事前チェック（probe）**: all-X mask + all-one req の具体状態で asserted reset が
  全 lane `.zero` に clear し、deasserted reset + `ready=.zero`（backpressure）では lane 0 の `.x` が
  保存されることを `primArbPpcXShadow_reset_witness` で証明（clear と preserve の両方が非自明）。
- **falsifier / kill criterion**: 定理が pin JSON SHA / cell 候補 / `Gen/PrimArbiterPpcN4` の
  known-state compatibility に結び付かず、任意の abstract 4-bit mask の `mux4` reset に還元できる
  場合は kill。backpressure/prefix-OR の X 伝播が既存 #95 `XBusArbiter` の単純 re-skin に潰れる場合は
  netlist 固有の格差を Stage 1 で確認できなければ kill。Z 強度・複数ドライバ・遅延が必要なら kill。
  live search で pinned netlist × 4 値 X の既存定理が見つかれば DUPLICATE。
- **凍結定義 / Gate 1**: 既存 `Gen/PrimArbiterPpcN4.lean`・`YosysPrimArbiterPpc.lean`・
  `YosysNetlistXShadow.lean` は不変。新モジュール追加のみで **人間ゲート 1 RFC 不要**。

---

## 4. Stage 0 出口基準チェック

| 基準 | 本ノートでの充足 |
| --- | --- |
| 3〜5 候補 | 5 候補（A1–A3, B1–B2）を §3 に明記 |
| 各候補の (i) 具体的 first lemma 署名 | 全 5 候補の署名を `Stage0Probe.lean` で `lake env lean` 型検査（本文 §3 に引用） |
| 各候補の (ii) 非自明性 | 既存 9 境界 invariant / pinned JSON cell 対比 / sharpness wrapper / companion を各節に明記 |
| 各候補の (iii) falsifier / kill criterion | 各節に Stage 1 確認事項付きで明記 |
| 各候補の (iv) 凍結定義変更要否・RFC 要否 | A1–A3 は **要（Gate 1 RFC、既存定編集なし）**、B1–B2 は **不要（additive）** |
| `∀ inp` 充足不能にならない具体 witness（vacuity 事前チェック） | 全候補で probe に concrete witness 定理と非 tautology / negative-witness 排除定理を証明。`ScopedLatencyRefines` は `P` 付きなので全入力への unsat premise を持たない |
| 凍結 Spec / 既存定理の非変更 | Probe は import のみ。Stage 0 は production `SilicaMine/` を一切変更しない |

### Stage 0 probe 実行コマンド

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean
```

**検証結果（2026-12-18）**: exit 0（`set_option autoImplicit false`、全 5 候補の first lemma 定義と
concrete vacuity witness を kernel 受理。warning なし）。

## 5. Stage 1 への引き渡し・人間ゲート 1

- 5 候補それぞれを `kind:theme`, `stage:1-survey` の issue として起票済み:
  A1 [#112](https://github.com/kyama17/SilicaMine/issues/112)（`priority:high`）、
  A2 [#113](https://github.com/kyama17/SilicaMine/issues/113)、
  A3 [#114](https://github.com/kyama17/SilicaMine/issues/114)、
  B1 [#115](https://github.com/kyama17/SilicaMine/issues/115)、
  B2 [#116](https://github.com/kyama17/SilicaMine/issues/116)。
- A1–A3 には `status:needs-human` を付与し、**Gate 1 frozen-model extension RFC**
  （`ScopedLatencyRefines` という新 refinement interface の採用承認、既存凍結定義は不変）を依頼する。
  人間が承認するまで Stage 2 自動ディスパッチは停止する。承認後は Stage 1 `explore` が live API
  先行研究確認を行い、Stage 2 で `contract.json` / `blueprint.md` / `Skeleton.lean` を freeze する。
- B1–B2 は Gate 1 不要で通常の Stage 1 survey へ進む。Stage 1 では pinned JSON SHA / cell census /
  既存 `Gen/PrimFifoD2`・`Gen/PrimArbiterPpcN4` との compatibility lemma の設計、live prior-art
  確認を行う。
- 既存 unrelated dirty files（`docs/paper_radar.md`, `research/seeds.jsonl`,
  `research/logs/seed_digest.md`, `research/logs/auto_refill.jsonl`）と #107/PR #111 の worktree には
  触れていない。artifact-v1.6 / Zenodo / alphaXiv メタデータも不変更。
