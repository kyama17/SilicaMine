# Stage 0 design / RFC note — issue #121 (next motif RFC after silicon-boundary-x saturation)

- **日付**: 2026-12-19
- **Issue**: [#121](https://github.com/kyama17/SilicaMine/issues/121) `[direction] 次期鉱脈 RFC: silicon-boundary-x 飽和後の別モチーフ・別モデル探索（Stage 0）`
- **Stage**: `stage:0-direction`
- **Probe**: `research/tasks/next-motif-rfc/sketches/Stage0Probe.lean`
  （既存モジュールを import する隔離スケッチ。新規 production モジュール・凍結定義の編集は一切なし）
- **Probe 検証**: `lake env lean research/tasks/next-motif-rfc/sketches/Stage0Probe.lean` → exit 0
  （`set_option autoImplicit false`、全 5 候補の定義・first lemma・補助不変条件・具体 witness を
  `sorry`/カスタム公理なしでカーネル受理）。
- **判定**: 5 方向を設計し、4 方向を Stage 1 issue に昇格、1 方向（Barrett reduction）は
  Stage 0 で direct prior art を確認し **KILL**。`research/seed_config.json` の
  `silicon-boundary-x` / `physical-boundary-x-refinement` 凍結状態は変更していない。
- **Git / 非変更**: root dirty files（`docs/paper_radar.md`, `research/seeds.jsonl`,
  `research/logs/seed_digest.md`, `research/logs/auto_refill.jsonl`,
  `research/paper_drafts/silicon-boundary-x-motif-saturation.md`）と #112/#114 の worktree には
  触れていない。artifact-v1.6 / Zenodo / alphaXiv metadata も不変更。

---

## 1. 背景・技術的課題

`silicon-boundary-x`（`physical-boundary-x-refinement`）の 9 境界（#73/#85/#87/#89/#90/#95/#96/#99/#100）と
pinned Yosys netlist shadow（#115/#116）は、いずれも 4 値 X を物理境界に注入して
`LatencyRefines` / X-free ideal との破綻（または追加 shadow 境界）を見る同じモチーフに属する。
#120 の人間判断（option 1）により当該クラスタは `status: saturated` / `explore: false` のまま凍結し、
Scoped Recovery A1–A3（#112–#114）は既存 X 境界の protocol-scoped positive recovery 側の調査として進む。
本 RFC はそのどちらにも乗らない **別モチーフ・別モデル** を 5 方向設計し、Stage 1 survey の入口を作る。

現行コーパスの主なモデル層は次の 4 つに整理できる。

1. 同期 2-state `SeqCircuit` の protocol library（valid/ready, skid, FIFO, RR arbiter, AXI4-Lite, TileLink-UL, CDC FIFO）
2. 低精度・近似算術の定量誤差（UniformQuant, FP8, MXFP8, systolic, saturating accumulator/tree, sparse mask, softmax, width divider, deadline/schedule）
3. RTL/Yosys netlist link と 4 値 X 境界（Skid/FIFO/Arbiter/OpenTitan pin, XFree, 9 X boundaries, scoped recovery）
4. 研究 agent / audit 手続き（contract, vacuity, mutant, crosscheck）

一方で、**異なる意味論・異なるハードウェア題材** は薄い。今回の 5 方向はこの空白を狙う:

- 逐次状態を持つ **誤差フィードバック量子化器**（近似算術の時間方向の打消し）
- **オープンドレイン多マスタ有線 AND 調停**（集中 arbitrated bus ではない分散プロトコル）
- **非同期 4 相 bundled-data ハンドシェイク**（クロック付き `SeqCircuit` ではない event-trace 意味論）
- **パラメトリック多マスタ AXI4-Lite crossbar**（単一 slave model の外側の owner routing / non-preemption）
- （KILL）**Barrett modular reduction**（別算術題材として probe したが、Lean 4 に直接的先行あり）

Stage 0 は新規性を主張しない。以下の外部検索は 2026-12-19 の **限定的な live query** の結果であり、
「直接先行が見つからなかった」以上でも以下でもない。Stage 1 `explore` が arXiv / OpenAlex / Crossref /
GitHub code search で再確認し、Stage 2 G0 が分類する。

### 実行した Stage 0 チェック（2026-12-19）

- **ローカル `mine_map.py check --external`**:
  - `error-feedback quantization` → `SIMILAR_EXISTS`（local reusable: `approx_uniform_quant`, `core_approx_refinement`）
  - `ef_cumulative_error_le` → `SIMILAR_EXISTS`（local approx targets の文字列近傍のみ）
  - `Barrett modular reduction` → `CLEAR_TO_MINE`
  - `I2C open-drain arbitration` / `i2c_distinct_loses` → `CLEAR_TO_MINE`
  - `four-phase asynchronous handshake` → `SIMILAR_EXISTS`（X reset/power/clock gate の語彙近傍のみ。
    `HsTrace` / `HsInv` は `CLEAR_TO_MINE`）
  - `axi4-lite crossbar` → `SIMILAR_EXISTS`（local reusable: `proto_axi4_lite`, `spec_rtl_cost`）
  - `xbar_response_routes_to_owner` → `CLEAR_TO_MINE`
  - いずれも `ALREADY_MINED` / `IN_PROGRESS` なし（既存 registry target の re-skin ではない）。
- **GitHub code search (`gh search code ... language:Lean`, bounded 5 queries)**:
  - error feedback: `google-deepmind/formal-papers-2020` (Quantized Adam error feedback definitions),
    `xaviercallens/HiveMind` (Theorem 70 residual bounded under decay), `HarperZ9/buildlang`
    (`errCarryStep_residual_bounded` / `errCarry_telescopic_sum`), `FawadHa1der/theorem-atlas`
    (`sigma_delta_error_feedback_telescoping_universal`) が見つかった。**A はこの近さを明記して
    Stage 1 で DUPLICATE/REFORMALIZATION を判定する。**
  - Barrett: `kim-em/hex-dev` `HexArith/Barrett/ReduceNat.lean` に Nat-level Barrett の
    `barrettReduceNat_eq_mod` ほか、`indexable-inc/blaze` に Kyber 固定 modulus の
    `barrett_reduce_correct`、`Verified-zkEVM/VCVio` に Rust Barrett の Lean 検証あり。
    **K は direct prior-art-saturated として Stage 0 KILL。**
  - I2C arbitration: Lean コードヒットは RISC-V OLED の I2C レジスタコメントのみ（定理なし）。
  - four-phase handshake: Lean コードヒットなし。
  - AXI4-Lite crossbar: Lean コードヒットなし（Axilicon は paper_radar/local 記録側で確認）。
  - 注: 後半の一部 `gh search code` クエリは GitHub API rate limit 403 になった。また unauthenticated
    `api.github.com/search/code` は 401。bounded search であり網羅性は主張しない。
- **外部文献の bounded query**:
  - OpenAlex: I2C 関連で *The I2C-bus in discrete-time process algebra* (1997,
    `10.1016/s0167-6423(96)00036-6`)、SystemVerilog I2C VIP with assertions (2025,
    `10.3390/electronics14183574`) など。Barrett は Crossref 検索がノイズ中心。
  - Crossref: AXI4-Lite で UVM/SystemVerilog arbitration verification 等
    (`10.1109/southeastcon51012.2023.10115141` など)。Barrett の Crossref 検索は非関連ヒットのみ。
  - arXiv HTML 検索: 2026-12-19 の複数クエリは HTTP 400 で取得できず **UNVERIFIED**。
  - 以上の外部ヒットはすべて bibliographic/title level であり、Stage 1 で本文・版・直接性を再確認する。

---

## 2. 候補一覧（5 方向: 4 昇格 + 1 KILL）

| id / slug | 領域 | 一言の公開主張（Stage 1 で確定） | first lemma | 凍結変更 / Gate 1 RFC | 判定 | size |
| --- | --- | --- | --- | --- | --- | --- |
| **EF** `error-feedback-quantizer` [(#123)](https://github.com/kyama17/SilicaMine/issues/123) | Approx / sequential quantization | step `s` の round-to-nearest 量子化器に誤差状態 `e_{t+1}=e_t+x_t-Q(e_t+x_t)` を付けると、任意入力列・任意 `n` で `|e_n|≤s/2` かつ累積誤差 `|Σ out - Σ x|≤s`。同一入力で memoryless 量子化と分離する具体 witness を持つ。 | `ef_cumulative_error_le` | 不要（additive 新モジュールのみ） | Stage 1 昇格（prior-art caveat 付き） | S–M |
| **I2C** `i2c-open-drain-arbitration` [(#124)](https://github.com/kyama17/SilicaMine/issues/124) | Protocol / serial bus | 任意 `N` マスタのオープンドレイン有線 AND 調停で、生存マスタは過去ビットが一致し、異なるフレームを持つ 2 マスタは最初の相違ビット後に同時生存できず、wire は生存者のビットと一致する。 | `i2c_distinct_loses` | 不要（additive 新モジュールのみ） | Stage 1 昇格 | S–M |
| **HS** `async-four-phase-handshake` [(#125)](https://github.com/kyama17/SilicaMine/issues/125) | Core / asynchronous semantics | 4 相 bundled-data req/ack link の任意 interleaving event trace で、5 種の atomic event の guard 付き遷移を定義し、ack が立つ任意 trace で捕捉データ = sender payload、in-flight 中は payload 不変。 | `hs_trace_ack_captured` | 不要（additive 新モジュールのみ） | Stage 1 昇格 | S–M |
| **XB** `axi4lite-crossbar-routing` [(#126)](https://github.com/kyama17/SilicaMine/issues/126) | Protocol / interconnect | 任意 `N>0` マスタ・単一 slave の crossbar で、任意 request stream・任意 cycle の response は高々 1 マスタにのみ見え、grant 時に記録した owner に正確に届き、busy 中は他 request が owner を preempt しない。 | `xbar_response_routes_to_owner` | 不要（additive 新モジュールのみ） | Stage 1 昇格 | M |
| **K (KILL)** `barrett-reduction` | Arithmetic / modular reduction | radix `B=2^(2k)` の Barrett quotient 推定と 1 回の conditional subtraction で `x % m` を回復する。 | `barrett_reduce_eq_mod` | — | **Stage 0 KILL**（direct Lean prior art） | — |

> Stage 1 昇格 4 件は通常の `kind:theme`, `stage:1-survey` issue として起票し、
> `status:needs-human` は付けない（新 refinement interface や既存凍結変更は不要な additive 方向）。
> `silicon-boundary-x` の凍結は変更しない。

---

## 3. 各候補の詳細

### EF. `error-feedback-quantizer` — sequential error-feedback / first-order noise shaping

- **背景**: `SilicaMine/Approx/UniformQuant.lean` は単発の `quantize` と `quantizeSigned`、
  `quantize_code` の誤差 `≤ s/2` を持つが、誤差を次サンプルへ持ち越す状態を持たない。
  `SaturatingAccum.lean` は加算器の飽和・stochastic rounding を扱うが、量子化誤差の蓄積を消す
  誤差フィードバック（noise shaping / sigma-delta / error-diffusion の 1 次形）は未モデル化である。
- **技術的課題**: real-valued round-to-nearest quantizer `quantize` を状態付き離散時間系に組み込み、
  (i) 任意の入力列に対して誤差レジスタが step の半分に留まる不変条件、(ii) 任意 horizon で
  累積出力誤差が `O(1)`（`≤ s`）に収まる telescoping 定理、(iii) memoryless 量子化との
  定量的な分離 witness を、既存 `UniformQuant` と整合する形で kernel-check できるか。
- **着想**: 状態 `efErr s x n` を `e_0=0`, `e_{n+1}=e_n+x_n-Q(e_n+x_n)`、出力を
  `efOut s x n = Q(e_n+x_n)` と定義する。`e` の有界性は `uniform_quant_error_bound` から
  1 ステップ帰納、累積誤差は telescoping `Σ out - Σ x = -e_n` で `≤ s`。
  `s=2, x_t=1` の 2 サイクル witness で memoryless 誤差 `2` 対 error-feedback 誤差 `0` を分離する。
- **first lemma（probe で証明済み）**:
  ```lean
  theorem ef_cumulative_error_le (s : ℝ) (hs : 0 < s) (x : Nat → ℝ) :
      ∀ n, |Finset.sum (Finset.range n) (fun t => efOut s x t) -
        Finset.sum (Finset.range n) (fun t => x t)| ≤ s
  ```
  併走 lemma: `efErr_abs_le`（`|efErr s x n| ≤ s/2`）、`ef_sum_error`（telescoping等式）。
- **非自明性**: 独立状態 `e` と出力列の 2 変数、全入力列 `x : Nat → ℝ` の全称、任意 `n` の
  多サイクル帰納、および memoryless との分離定理（`ef_separation_witness`）。単一ステップの
  `simp` や `quantize` 定義の言い換えに潰れない。
- **vacuity witness（probe で証明済み）**: `ef_cumulative_error_le` は任意 `s>0` と入力列で成立し、
  具体 witness `ef_separation_witness` が `efOut 2 (fun _=>1) 0 = 2`, `efOut ... 1 = 0`、
  memoryless 2 ステップ誤差 `2` を kernel-check。空の仮定や充足不能 premise はない。
- **最も近い先行研究 / 差分**:
  - ローカル: `UniformQuant`（単発量子化）、`SaturatingAccum`（飽和加算）、`ApproxRefines`
    （回路間の pointwise 誤差）、`StochasticDeadline`/`AnytimeRefinement`（期限付き近似）。
  - 外部 bounded hits: `FawadHa1der/theorem-atlas` の抽象 `σ-Δ/GPTQ` telescoping 定理
    `sigma_delta_error_feedback_telescoping_universal`（relation 仮定から telescoping のみ）、
    `HarperZ9/buildlang` の整数 error-carry `errCarryStep_residual_bounded` /
    `errCarry_telescopic_sum`、`xaviercallens/HiveMind` の Theorem 70、DeepMind formal-papers の
    quantized Adam error feedback definitions。
  - **差分の見立て（Stage 0 は新規性を主張しない）**: 既存 Lean hits は ML optimizer や
    generic relation の telescoping が中心で、凍結 `UniformQuant` の具体的 round-to-nearest
    量子化器に接続し、状態不変条件・`O(1)` 累積界・memoryless 分離 witness を一組で提示する
    hardware quantization artifact は直接一致として確認されていない。ただし **数学的核
    （telescoping + bounded error state）は既出に近い** ため Stage 1 で REFORMALIZATION /
    DUPLICATE を厳しく判定する。`prior-art-saturated` なら kill し、artifact/library extension
    の主張に限定する。
- **Falsifier / kill criterion**:
  1. Stage 1 live 検索で同一の hardware error-feedback quantizer 定理（UniformQuant 接続 +
     bounded state + cumulative error + separation）が公開 Lean artifact に見つかり DUPLICATE。
  2. Stage 2 で本候補が generic telescoping 定理の 1 行 instantiation に還元され、独立内容
     （状態不変条件・分離 witness・製品的な回路/refinement 接続）が残らない場合は kill/artifact 格下げ。
  3. 有限幅 saturation や厳密 IEEE 動作を要求して既存 `UniformQuant` の範囲外へ膨らむ場合は
     scope 外として別 RFC。
- **凍結定義変更 / Gate 1 RFC**: 不要。`UniformQuant` は import のみ、新モジュール
  `SilicaMine/Approx/ErrorFeedback.lean`（仮）additive。既存定義・定理の編集なし。
- **想定会場 / 規模**: FMCAD / DAC / DATE / ITP、S–M。

---

### I2C. `i2c-open-drain-arbitration` — open-drain multi-master wired-AND arbitration

- **背景**: ローカル protocol library の `RoundRobinArbiter` は集中型の要求/grant 調停、
  `Axi4Lite`/`TileLinkUL` は単一 slave の register-file model、`CdcFifo` はクロックドメイン境界で、
  **複数マスタが共通の open-drain wire を同時駆動し、bit ごとに to-bit で敗者を離脱させる**
  分散調停モデルは存在しない。I2C/CAN 系の wired-AND arbitration は代表的な実シリコン境界だが、
  Lean 4 の parametric theorem library では空白である。
- **技術的課題**: 任意 `N` マスタの frame stream `frame : Fin N → Nat → Bool`
  （`false` = dominant low, `true` = recessive high）に対し、生存集合 `active` を Prop で持ち、
  wire high を「全生存マスタが `true` を駆動」と定義する。任意の入力列（全マスタの frame）について
  (i) 生存マスタは過去ビットが一致する invariant、(ii) 異なる frame を持つ 2 マスタは最初の
  相違ビットの次のサイクルで同時生存できない theorem、(iii) wire waveform は生存者のビットと一致する
  non-destructive property を kernel-check できるか。
- **着想**: `I2cActiveRun frame t` を `Fin N → Prop` の帰納として定義し、
  `I2cNextActive active drives i := active i ∧ (drives i = false ∨ I2cBusHigh active drives)`。
  1 ステップ lemma `i2c_kept_matches_wire` から全 cycle の agreement を帰納し、
  `Nat.find` で最初の相違ビットを取って生存者一意性/敗者消滅を導く。
- **first lemma（probe で証明済み）**:
  ```lean
  theorem i2c_distinct_loses {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N)
      (hdiff : ∃ u, frame i u ≠ frame j u) :
      ∃ t, ¬ (I2cActiveRun frame t i ∧ I2cActiveRun frame t j)
  ```
  併走 lemma: `i2c_active_agree`（全 `u<t` で生存者 frame 一致）、
  `i2c_wire_eq_survivor`（wire と生存者ビットの同値）。
- **非自明性**: 独立状態はマスタごとの生存 Prop（`Fin N → Prop`）と frame 入力列。
  1 ビットの Boolean case ではなく、多サイクル prefix agreement の帰納 + 最初の相違ビットの
  witness 構成 + 任意 `N` の全称量化を含む。`simp`/1-step unfolding では `∃ t` の敗者消滅を出せない。
- **vacuity witness（probe で証明済み）**: `N=2`, `i2cFrameDemo`（master 0 は常に low、
  master 1 は bit 0 で high その後 low）で `i2c_arbitration_witness`:
  master 1 は cycle 1 で非生存、master 0 は生存、`¬ I2cWireHigh frame 0`。具体的入力があり
  仮定は充足可能、かつ非自明な敗者分離が起きる。
- **最も近い先行研究 / 差分**:
  - ローカル: `RoundRobinArbiter`（集中 round-robin、starvation-free）、`XBusArbiter`
    （4 値 X を含む抽象バス arbiter FSM、別モチーフ）、`Axi4Lite`/`TileLinkUL`、
    `CdcFifo`。open-drain wired-AND の分散調停・multi-master frame prefix agreement はない。
  - 外部 bounded hits: *The I2C-bus in discrete-time process algebra* (1997, `10.1016/s0167-6423(96)00036-6`)、
    SystemVerilog I2C VIP with integrated assertions (2025, `10.3390/electronics14183574`)、
    UVM I2C master core verification (`UVM Verification of an I2C Master Core`, 2019 等)。
    Lean code search では RISC-V OLED の I2C register comment のみで定理ヒットなし。
  - **差分の見立て**: 既存研究は process algebra / SVA VIP / UVM が中心で、任意 `N` の frame stream
    に対する Lean 4 kernel 定理（prefix agreement + 敗者消滅 + wire survivor 同値）としての
    reusable library は確認できない。Stage 1 で「単なる Boolean 調停の再包装」でないことを確認する。
- **Falsifier / kill criterion**:
  1. Stage 1 live 検索で Lean 4 の I2C/CAN open-drain arbitration 定理が直接見つかり DUPLICATE。
  2. Stage 2 で定理が `N=1`/`N=2` の有限 case か 1-step Boolean lemma に潰れ、任意 `N` と
     多サイクル agreement の内容が独立に残らない場合は kill。
  3. 4 値 X / 電気的 wired-AND 遅延 / clock stretching の物理モデルを要求し、Frame-level
     抽象から大きく逸脱する場合は scope 外として別 RFC。
- **凍結定義変更 / Gate 1 RFC**: 不要。新モジュール `SilicaMine/Protocol/I2cArbitration.lean`（仮）
  additive、既存定義の変更なし。
- **想定会場 / 規模**: FMCAD / CAV / ITP / DATE、S–M。

---

### HS. `async-four-phase-handshake` — asynchronous bundled-data handshake event semantics

- **背景**: ローカル protocol/Core はすべて同期 `SeqCircuit`（`run : Nat → State`）または
  2 クロック schedule 付きの CDC model であり、**クロックを持たない event-trace semantic** は
  存在しない。`CdcFifo` / `CdcLatency` / `PrimFifoAsyncModel` は clock sampling と Gray pointer の
  同期モデルで、4 相 req/ack bundled-data ハンドシェイクの atomic-event interleaving と
  data stability は未モデル化である。
- **技術的課題**: 状態 `(req, ack, data, rxData)` 上の 5 種 atomic event
  `setData`, `raiseReq`, `capture`, `lowerReq`, `lowerAck` を guard 付き遷移として定義し、
  任意の event 列 `es : List HsEvent` の trace について
  (i) `ack=true → rxData=data` の到達可能性不変条件（capture 後に新 data を書き換えられない）、
  (ii) `req ∨ ack` が立っている in-flight 中に `data` が変化しない bundled-data stability、
  (iii) `setData` を req 中に許さない guard の非空虚性（negative witness）を kernel-check できるか。
- **着想**: `HsStep` を inductive relation として定義し、`HsTrace` を `List HsEvent` 上の
  finite trace とする。`HsInv s := s.ack = true → s.rxData = s.data` を `HsStep` の 5 case で保存し、
  trace 帰納へ持ち上げる。`setData` は quiescent (`req=false ∧ ack=false`) のみ、`capture` は
  `req=true ∧ ack=false` のみ enabled とすることで、bundled-data の安定性を意味論に埋め込む。
- **first lemma（probe で証明済み）**:
  ```lean
  theorem hs_trace_ack_captured {es : List HsEvent} {s' : HsState}
      (h : HsTrace hsInit es s') : HsInv s'
  ```
  併走 lemma: `hs_trace_inv`（一般初期状態からの trace 保存）、
  `hs_step_payload_stable`（in-flight 中の `data` 不変）。
- **非自明性**: event 順序は `List HsEvent` に対する任意 interleaving 量化、状態は
  req/ack/rxData/data の 4 変数分離。guard の組み合わせで capture 前後の data stability が成立し、
  1 ステップの `simp` ではなく trace 帰納と invariant 保存が必要。vacuity witness は 5 event の
  完全 4 相 transaction が実際に実行可能であること、さらに `hs_rejects_data_change_during_req` で
  guard が非空虚に効くことを確認。
- **vacuity witness（probe で証明済み）**:
  `hsInit` から `[setData true, raiseReq, capture, lowerReq, lowerAck]` が実行可能で、
  最終状態 `(req=false, ack=false, data=true, rxData=true)` を `hs_complete_transaction_witness`
  として kernel-check。`hs_rejects_data_change_during_req` は req=true 中の setData が
  enabled step でないことを示す。
- **最も近い先行研究 / 差分**:
  - ローカル: `Core.Circuit`/`SeqCircuit`、`Protocol.CdcFifo`、`Protocol.CdcLatency`、
    `Spec.PrimFifoAsyncModel`（いずれも clocked / sampled）、`Protocol.ValidReady`。
    event-trace の非同期 4 相 handshake 意味論はない。
  - 外部 bounded hits: *Handshake circuits* (1994, `10.1017/cbo9780511585777` の章、
    handshake process の基礎)、OpenAlex の *Let It Flow: A Formally Verified Compilation Framework
    for Asynchronous Dataflow* (2026, `10.1145/3808263`)。
    Lean code search では four-phase handshake の定理ヒットなし。
  - **差分の見立て**: 非同期ハンドシェイクの数学は古典だが、Lean 4 で atomic event interleaving,
    guard structure, bundled-data stability, reachable-state invariant を小さく再利用可能に
    形式化した artifact は確認できない。Stage 1 では「単なる有限 FSM の `decide` 再包装」に
    潰れないか、複数 transaction や liveness/fairness の扱いを確認する。
- **Falsifier / kill criterion**:
  1. Stage 1 live 検索で同型の Lean 4 4-phase handshake safety/invariant 定理が見つかり DUPLICATE。
  2. Stage 2 で定理が有限状態の `decide` / `simp` だけで閉じ、trace invariant や bundled-data
     guard の内容が独立に残らない場合は kill。
  3. liveness（fairness 下の完了保証）や実遅延・metastability を含めないと意味がないという
     判断になった場合は、safety scope を維持したまま Stage 1 で再設計または kill。
- **凍結定義変更 / Gate 1 RFC**: 不要。新モジュール `SilicaMine/Spec/AsyncHandshake.lean`（仮）
  または `SilicaMine/Core/AsyncHandshake.lean` additive、既存定義の変更なし。
- **想定会場 / 規模**: FMCAD / CAV / ITP / CPP、S–M。

---

### XB. `axi4lite-crossbar-routing` — parametric multi-master AXI4-Lite crossbar

- **背景**: `Protocol/Axi4Lite.lean` は任意 `AddrW`/`DataW` の単一 outstanding register-file
  slave を持ち、`Protocol/RoundRobinArbiter.lean` は任意 `N+1` requester の round-robin
  grant と starvation-free を既に持つ。しかし `docs/survey_next_themes.md` の C04 が指摘する
  多マスタ fabric / crossbar の response routing・owner lock・non-preemption は未モデル化で、
  `docs/survey_itp_hardware.md` でも AXI/TileLink の Lean 4 層が薄いと記録されている。
- **技術的課題**: 任意 `N>0` マスタ・単一 slave の transaction-level crossbar を定義し、
  (i) idle 時の round-robin grant が owner を lock し、busy 中は他 master の request で
  preempt されないこと、(ii) `slaveResp` 後に response が記録 owner にのみ見えること、
  (iii) 任意 request stream・任意 cycle で response が高々 1 マスタにしか routing されず
  owner が範囲内であることを kernel-check できるか。既存の `findGrant` と `scanFrom_some_spec`
  を再利用し、新規 freeze は crossbar の状態遷移・invariant のみに限定する。
- **着想**: 状態 `XbarState` を `(busy, owner, ownerReq, ptr, resp, respOwner)` とし、
  `xbarStep` は idle なら `findGrant N ptr req` の結果を owner に latch、busy なら
  `slaveResp` で resp flag と respOwner を立てて busy を落とす。invariant `XbarInv N s` は
  `ptr < N`、busy → owner < N ∧ ownerReq、resp → respOwner < N、resp → busy=false を保持する。
  `scanFrom_some_spec` から grant された index が実 request を持ち範囲内であることを使う。
- **first lemma（probe で証明済み）**:
  ```lean
  theorem xbar_response_routes_to_owner {N : Nat} (hN : 0 < N)
      (inp : Nat → XbarInput) (t : Nat) :
      (∀ i, (xbarOut (xbarRun N inp t)).mresp i = true →
        (xbarRun N inp t).resp = true ∧
          i = (xbarRun N inp t).respOwner ∧
          (xbarRun N inp t).respOwner < N) ∧
      (∀ i j, (xbarOut (xbarRun N inp t)).mresp i = true →
        (xbarOut (xbarRun N inp t)).mresp j = true → i = j)
  ```
- **非自明性**: 独立状態は busy/owner/pointer/response tag の 4 群、任意 `N>0` と任意入力列
  `inp : Nat → XbarInput` の全称、複数サイクルの owner lock（`xbarRun` 帰納）、
  frozen `findGrant` の scan 仕様（`scanFrom_some_spec`）と modulo 範囲の結合を含む。
  単純な response 1-bit routing ではなく、busy 中の非 preemption と owner 由来を不変条件で追う。
- **vacuity witness（probe で証明済み）**: `N=2` の `xbarWitnessInput`：
  cycle 0 に master 0 が request → busy owner=0、cycle 1 に master 1 が request しても
  owner は 0 のまま、cycle 2 の slaveResp 後 cycle 3 で `mresp 0=true`, `mresp 1=false`。
  `xbar_witness` を kernel-check。仮定充足と非 preemption の具体列がある。
- **最も近い先行研究 / 差分**:
  - ローカル: `Axi4Lite`（単一 slave、single outstanding）、`RoundRobinArbiter`（arbiter 本体；
    crossbar・response routing は含まない）、`TileLinkUL`（単一 slave）、`RtlCost`（AXI4-Lite write の
    厳密 cycle cost）、`XBusArbiter`（X 境界の別モチーフ）。C04 は survey 記載のみで未着手。
  - 外部 bounded hits: Axilicon `arXiv:2612.18767`（Yosys netlist→Lean、AXI4-Lite crossbar
    2,244 FF の fixed-instance 2-state reset/falling-edge 2 properties、パラメトリック
    request/response routing 定理なし）、`eXpect` SVA VIP（ICCAD 2024、
    `10.1145/3676536.3676844`）、UVM/SystemVerilog AXI4-Lite arbitration verification
    (2023, `10.1109/southeastcon51012.2023.10115141` 等)。Lean code search では
    AXI4-Lite crossbar の直接ヒットなし（検索結果は rate limit 前の bounded query）。
  - **差分の見立て**: 既存は fixed instance の reset/edge 性質か SVA/UVM 検証が中心で、
    ∀N request stream と frozen `findGrant` を組み合わせた owner-lock 不変条件の Lean 4
    reusable model は確認できない。Stage 1 で Axilicon との差分（parametric vs fixed instance、
    crossbar protocol safety vs netlist property）を明記し、REFORMALIZATION/artifact の範囲を確認する。
- **Falsifier / kill criterion**:
  1. Stage 1 live 検索で Lean 4 の parametric AXI4-Lite crossbar response routing 定理が直接見つかり
     DUPLICATE、または Axilicon の fixed-instance 証明が同じ主張を含むと判断される場合は
     scope を「parametric uniform routing invariant」に限定し、無理なら kill。
  2. Stage 2 で定理が単なる `xbarOut` の定義展開（`mresp i = resp && i = respOwner`）に潰れ、
     owner lock / `findGrant` 仕様 / non-preemption の独立内容が残らない場合は kill。
  3. full AXI4 burst/ID/outstanding ordering や liveness/starvation-free を同一契約に含めて
     爆発する場合は、本候補を safety routing slice に限定するか Stage 1 で分割/kill。
- **凍結定義変更 / Gate 1 RFC**: 不要。新モジュール `SilicaMine/Protocol/Axi4LiteCrossbar.lean`
  （仮）additive、`RoundRobinArbiter.findGrant` 等は import のみで編集なし。
- **想定会場 / 規模**: FMCAD / CAV / DATE / ICCAD、M。

---

### K (KILL). `barrett-reduction` — Barrett modular reduction

- **背景・着想**: radix `B=2^(2k)` の hardware Barrett reduction を対象に、`μ=⌊B/m⌋`、
  `q̂=⌊x μ/B⌋`、`r̂=x-q̂ m`、条件付き 1 回減算を定義し、`barrettQ_le_div`、
  `barrettR_lt_two_mul`、`barrett_quotient_eq_div_or_pred`、`barrett_reduce_eq_mod`、
  具体 witness `barrettReduce 4 10 92 = 2` を probe で証明した（型検査済み・sorry なし）。
- **KILL 理由（Stage 0, direct prior art）**:
  - ローカル `mine_map.py check "Barrett modular reduction" --external` は `CLEAR_TO_MINE` だが、
    GitHub code search で **`kim-em/hex-dev` `HexArith/Barrett/ReduceNat.lean`** に
    Nat-level Barrett reduction と `barrettReduceNat_eq_mod`（`T < barrettRadix` で
    `barrettReduceNat p pinv T = T % p`）、`barrettQuotient_le_div`、
    `div_le_barrettQuotient_add_one` が既に存在することを確認した。固定 radix `2^64` と
    可変 radix `2^(2k)` の差は一般化のみで、証明構成・conditional subtraction の内容は同一である。
  - さらに `indexable-inc/blaze` に Kyber 固定 modulus の `barrett_reduce_correct`、
    `Verified-zkEVM/VCVio` に extracted Rust Barrett の Lean 検証がある。
  - よって「Barrett の quotient 誤差 ≤1 と 1 回補正で `x % m`」は **Lean 4 既出** であり、
    数学的新規性はなく、artifact としても既存 `hex-dev` と重複するため Stage 0 で KILL。
    Stage 1 issue は起票しない。probe 内の K ブロックは kill 根拠の再現可能な証跡として残す。

---

## 4. Stage 0 出口基準チェック

| 基準 | 本ノートでの充足 |
| --- | --- |
| 3–5 候補 | 5 方向（EF, I2C, HS, XB, K）を §2–§3 に明記 |
| 各候補の具体的 first lemma 署名 | 全 5 方向を `Stage0Probe.lean` で `lake env lean` exit 0（§3 に引用） |
| 非自明性（独立状態・多サイクル・入力量化） | EF: error state + 全入力列 + 任意 horizon + separation witness / I2C: `Fin N → Prop` active + prefix agreement 帰納 + 任意 frame / HS: 4-field state + event list 任意 interleaving + guard invariant / XB: busy/owner/pointer/resp + ∀N 入力列 + frozen `findGrant` 仕様 |
| 技術的課題 → 着想 → 先行研究 | 各 §3 の小見出し順で記載 |
| falsifier / kill criterion | 各昇格候補に明記、K は direct prior art で KILL |
| 凍結定義の変更要否 / Gate 1 RFC | 昇格 4 候補はすべて additive 新モジュールで既存凍結定義の変更なし・Gate 1 RFC 不要 |
| 具体 vacuity witness / witness plan | 全候補で probe の具体 witness を kernel-check（EF separation, I2C demo frames, HS complete 5-event trace + guard rejection, XB non-preemption response trace, K `barrettReduce 4 10 92 = 2`） |
| 凍結 X cluster / seed_config 非変更 | `silicon-boundary-x` / `research/seed_config.json` は不変更 |
| 証明マイニング未開始 | `SilicaMine/` への production 変更なし、Stage 3 未開始 |

### Probe 実行コマンド

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake env lean research/tasks/next-motif-rfc/sketches/Stage0Probe.lean
```

**検証結果（2026-12-19）**: exit 0、warning なし。

## 5. Stage 1 への引き渡し

- Stage 1 issue（`kind:theme`, `stage:1-survey`, `area:*`, `priority:*`）を 4 件起票:
  - EF `error-feedback-quantizer` [#123](https://github.com/kyama17/SilicaMine/issues/123)（`area:approx`, `priority:normal`）
  - I2C `i2c-open-drain-arbitration` [#124](https://github.com/kyama17/SilicaMine/issues/124)（`area:protocol`, `priority:high`）
  - HS `async-four-phase-handshake` [#125](https://github.com/kyama17/SilicaMine/issues/125)（`area:core`, `priority:high`）
  - XB `axi4lite-crossbar-routing` [#126](https://github.com/kyama17/SilicaMine/issues/126)（`area:protocol`, `priority:normal`）
- 各 Stage 1 issue の本文に背景・技術的課題・着想・先行研究（ローカル + 2026-12-19 bounded live hits
  とその限界）・first lemma・vacuity witness・falsifier/kill criterion・Gate 1 不要・想定会場/規模を
  自己完結で記載する。Stage 0 の検索は bounded であり、新規性の最終判定は Stage 1 `explore` と
  Stage 2 G0 が行う。
- K（Barrett）は issue 化せず、本ノートと #121 コメントに kill 理由を記録して閉じる。
