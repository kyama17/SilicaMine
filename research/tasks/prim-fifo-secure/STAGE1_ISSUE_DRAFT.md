# Stage 1 issue 起票材料（draft）— `prim-fifo-secure`

- **推奨 issue title**: `[theme] OpenTitan prim_fifo_sync Secure=1: multi-module secure-counter external RTL link（prim-fifo-secure）`
- **推奨 labels**: `kind:theme`, `stage:1-survey`, `area:spec`, `priority:high`（人間 Gate で G0 前停止する場合は `status:needs-human` を追加）
- **Stage 0 probe**: `research/tasks/prim-fifo-secure/STAGE0_PROBE.md`（read-only、Yosys 0.71 JSON 再現済み、shim snapshot `probe/shim/`）
- **人間 Gate 状態**: 人間 Gate 回答 `#a2796ca0` で候補2 Secure=1 の Stage 0 probe 許可、Leader が probe PASS（条件付き）を承認。issue は **#148** として起票済み: https://github.com/kyama17/SilicaMine/issues/148（`status:needs-human` で G0 前停止）。
- **Stage 2 必須条件（Leader 承認条件）**: shim は representation-only の主張範囲（`prim_count_pkg` enum→localparam、`prim_flop` rename、`prim_count` header import 除去・flat vector 化）に限定し、**独立 crosscheck と meaning-preservation 検証を必須**とする。`mid-stream reset` 中の storage write caveat は契約スコープで明示し、projection は **reset 後 deasserted trajectory** に限定、**`clr_i=0` 固定も non-claim** に明記する。新規 Lean production 実装・`contract.json` / `blueprint.md` freeze は人間 Gate 後にのみ行う。

---

## 背景（Background）

SilicaMine の #46 は OpenTitan `prim_fifo_sync`（commit `d1ab82d`, `Depth=2, Width=8, Pass=0, Secure=0, NeverClears=0`）を Yosys 0.71 で 49-cell JSON に落とし、`Gen.PrimFifoD2` / `YosysPrimFifo` / `Protocol.SyncFifo` への 2-state 外部 RTL リンクを持つ。一方 `Secure=1` は `prim_fifo_sync_cnt` 内で `prim_count` を 2 個（Write/Read pointer 用）インスタンス化し、各 `prim_count` が primary/secondary の 2 flop と error register を持つ多モジュール構成になる。既存 #46 は `Secure=0` を明示的 non-claim としており、`prim_count.sv` / `prim_count_pkg.sv` / generic flop は上流 closure に含まれていない。

Stage 0 probe で、Yosys 0.71+164 用の文書化 shim 下で `Secure=1` を再現可能な **140-cell JSON**（SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`）にできることを確認した。新規性は「外部 OpenTitan secure counter closure の pin + 文書化 shim + kernel-checked な冗長 counter invariant と non-secure projection link」に限定し、数学的新規性・物理 fault injection の完全検出・full Verilog semantics は主張しない。

## 技術的課題・リサーチクエスチョン

1. `prim_fifo_sync Secure=1`（Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, NeverClears=0）の adapted netlist を、追加 upstream pin + shim で Yosys 0.71 から byte-deterministic に生成し、Lean の kernel-checked モデルへ投影できるか。
2. 冗長 counter の不変条件（各 pointer の primary + secondary = `2^Width - 1`、error register = 0、top `err_o = 0`）を reset 後任意入力列について証明できるか（`secureFifo_err_zero_of_reachable`）。
3. `Secure=1` 状態の正規化投影 `secureFifoToGState` が、reset 後 deasserted trajectory で既存 `Gen.PrimFifoD2.step` / `out` と一致し、`Protocol.SyncFifo` の既存定理移送へ接続できるか（`secureFifo_one_step_projection`）。
4. 140-cell netlist の 7 `$adff`（4 counter flop + 2 error reg + `under_rst`）と 16-bit `$dff` storage の写像、および `prim_count` shim の representation-only 性を独立 crosscheck で確かめられるか。

## 着想（Idea）

- 追加上流 closure（commit `d1ab82d`）：`hw/ip/prim/rtl/prim_count.sv`（SHA `ca250480…`）、`hw/ip/prim/rtl/prim_count_pkg.sv`（`8e465ed2…`）、`hw/ip/prim_generic/rtl/prim_generic_flop.sv`（`aee23ae2…`）。既存 #46 の 10 ファイル、`prim_fifo_sync.patch`、`prim_util_pkg.sv` を再利用。
- Yosys 0.71 互換 shim（すべて representation-only、probe で検証、`research/tasks/prim-fifo-secure/probe/shim/`）:
  - `prim_count_pkg.sv`: enum typedef を同じ 4-bit 値の `localparam logic [3:0]` へ（Yosys 0.71 が enum typedef を parse しない）。
  - `prim_flop.sv`: `prim_generic_flop.sv` の module 名を `prim_flop` へ rename（pinned commit に `prim/rtl/prim_flop.sv` なし）。
  - `prim_count.sv`: module-header package import 除去、`PossibleActions` を `logic [3:0] = 4'hF` へ、2-D packed arrays を flat vector + indexed part-select へ（#46 storage flatten と同種の Yosys 0.71 制約対応）。
- 新規 additive Lean モジュールで `secureFifoErrZero_of_reachable` と `secureFifo_one_step_projection` を証明し、既存 `Gen.PrimFifoD2` / `Protocol.SyncFifo` へ移送する。Stage 0 probe では Python ビットレベル評価（JSON 140 cells の正確な evaluator）で、300 sequences × 10 normal steps の投影/出力一致、500 random steps（reset/clr 含む）の error/sum invariant を確認済み（カーネル証明ではない）。

## Stage 2 必須の検証・契約スコープ（Leader 承認条件）

- **Shim の representation-only 主張範囲**: `prim_count_pkg.sv` の enum→4-bit localparam、`prim_flop.sv` の generic flop module 名 rename、`prim_count.sv` の header import 除去・`PossibleActions` 4'hF 化・2-D packed array の flat vector 化に限定する。Stage 2 では **独立 crosscheck（stdlib-only exact evaluator）と meaning-preservation 検証を必須**とし、active logic の差・sabotage 検出・upstream SHA/JSON SHA/140-cell census/register map を検査する。
- **Projection のスコープ**: `secureFifo_one_step_projection` は **reset 後 deasserted trajectory**（既存 #46 の `gRun` と同じ規約）に限定する。mid-stream で `rst_n=0` を assertion しながら `wvalid_i=1` を与えると reset-less storage の write cone が評価され得るため、この mid-stream reset 中の storage write は **契約スコープ外 / non-claim** と明記する。
- **`clr_i=0` 固定**: model の `FifoInput` に `clr_i` はなく、Stage 2 の投影契約では `clr_i=0` 固定を **non-claim** として明記する。`Secure=1` の `prim_count` の `Clr` action は netlist の冗長 counter invariant 検証（err/sum）には現れ得るが、projection 対象 trajectory では `clr_i=0`。

## 先行研究（直接の比較対象）— Stage 1 live 調査（2026-12-26）

- **ローカル**:
  - #46 `proto_sync_fifo` / `spec_yosys_prim_fifo` / `gen_prim_fifo_d2`（`Secure=0` 49-cell link、既存入力として再利用）。
  - #50/#58/#66/#115/#116: 同じ pinned OpenTitan commit の `prim_arbiter_ppc` / `prim_fifo_async` / X-shadow 群（別ブロック、既存資産）。
  - `mine_map.py check "OpenTitan prim_fifo_sync Secure=1 prim_count redundant counter link" --external` → **SIMILAR_EXISTS (exit 12)**（再利用候補は自コーパスのみ、`ALREADY_MINED` / `IN_PROGRESS` なし）。
- **Stage 1 live 検索（bounded、2026-12-26 UTC/JST）**:
  - **GitHub code search**: `prim_count language:Lean` は VCSimpler の `Primrec` / ZC string など無関係のみ、`prim_count_pkg` は OpenTitan/Caliptra/Verilator の SystemVerilog RTL のみ。Lean の OpenTitan `prim_count` link / secure counter 定理はヒットなし（bounded negative、追加クエリは 403 rate limit の履歴あり）。
  - **arXiv HTML search（6 クエリ、HTTP 200）**: `"prim_count"` 0、`OpenTitan Secure counter` 1 = Chypothermia `2609.11442`（clock-freezing side-channel attack、Lean liveness/projection 定理なし）、`redundant counter fault detection formal verification` 0、`secure counter fault injection formal` 0、`redundant register fault detection theorem prover` 0、`fault-tolerant hardware verification Lean` 1 = quantum error correction `2605.16523`（無関係）。
  - **OpenAlex `title_and_abstract.search`（4 クエリ、HTTP 200）**: `Secure counter fault injection hardware verification` count 1（無関係 IoT memory security）、`redundant counter fault detection formal verification` 0、`OpenTitan prim_count verification` 0、`fault-tolerant counter Lean theorem prover` 0。
  - **Crossref bibliographic（2 クエリ、HTTP 200）**: fault injection/formal verification の一般文献（`10.1145/3650212.3685552`, `10.1109/dsdcps00089.2026.00056` 等）のみで、OpenTitan `prim_count` の外部 Lean link は確認できない。
  - **既存 #46/#115 G0 の外部文献**: Axilicon `2612.18767`, Rtl2lean `2607.16855`, CircuitProver `2607.27259`, LeanHardware `2612.05355`, InFormal `2612.05161`, Chen OOPSLA 2023 `10.1145/3622805`, Lööw PACMPL 2025 `10.1145/3720484`, Choi PACMPL 2025 `10.1145/3763084`。いずれも OpenTitan `prim_fifo_sync Secure=1` の追加 closure を pin し、`prim_count` の冗長 counter invariant と non-secure model projection を kernel-check したものではない。
  - 生データ: `/tmp/opencode/stage1_fb_secure_search.json`（probe 実行環境、Stage 1 issue 本文には要約を転記）。

## 関連研究（新規性の傍証）

- OpenTitan `prim_count` の 2 重化 counter は failure detection の既知設計（上流 README/コメント）。Chypothermia 等はこの counter を攻撃対象にした side-channel 研究だが、Lean kernel での redundancy invariant / 外部 RTL link ではない。
- 既存 #46/#50/#58 は OpenTitan の別プリミティブの external RTL link を確立したが、`Secure=1` の `prim_count` closure（2 重化 counter の primary/secondary flop + error register）を lean model へ写像し、error-free invariant / projection を証明するものはない。
- 価値は「特定 commit + SHA-256 pin + 文書化 shim + 140-cell JSON + redundant counter invariant + `Gen.PrimFifoD2` への projection」の確実さ。数学的新規性、物理 fault model、汎用 fault-tolerance 理論は主張しない。

## 新規性の確実さ（現時点の見立て）

`REFORMALIZATION`（既存結果の形式化・移植。外部 RTL link の artifact extension）。Stage 1 の bounded live 検索では direct duplicate なし。Stage 2 G0 で `REFORMALIZATION` / `engineering` を確定し、falsifier と crosscheck を freeze する。

## Falsifier

- `prim_count` shim の flatten/parameter 変更が上流 `prim_count` と非等価で、crosscheck が active logic の差を検出する → KILL/再設計。
- clean checkout から同じ Yosys 0.71 + shim/upstream closure で JSON が byte-identical にならない、または 140 cells / SHA が安定しない → pin 不成立 KILL。
- `secureFifo_err_zero_of_reachable` が成立せず、または `secureFifo_one_step_projection` が reachable invariant 下で `Gen.PrimFifoD2.step` に一致しない（Python probe は 3,000+500 steps 支持だが Lean で要再検証）→ KILL。
- 新しい `prim_count` flop/error reg/invariant を使わず、既存 `Gen.PrimFifoD2` の再パッケージ・`simp` 1-step に還元され、独立した kernel 内容が残らない → wrapper として KILL。
- 直接 prior art が OpenTitan secure-counter の Lean link を公開している、または frozen 変更が必要 → DUPLICATE / KILL。

## Kill criterion

1. Stage 1/2 live 検索で direct prior art が見つかり DUPLICATE 判定。
2. Yosys 0.71 再現 JSON pin が byte-deterministic でない、または shim が representation-only でなく上流動作を変える。
3. `secureFifo_err_zero_of_reachable` / `secureFifo_one_step_projection` が reachable invariant 下で不成立、または具体的非空虚 witness が作れない。
4. #46 の再ラップや単なる `simp`/`decide` に潰れ、新しい 140-cell closure の kernel 内容が残らない。
5. scope overclaim（物理 fault injection の完全検出、全 fault model 網羅、full Verilog/SystemVerilog semantics、synthesis/timing）または frozen 定義変更が必要、規格外公理/`native_decide`/`sorry` が必要。

## first lemma（Stage 0 probe 候補、Lean 署名は Stage 2 で freeze）

```lean
-- secureFifoErrZero_of_reachable:
--   reset 後・error-free invariant 下で
--   (wptrPrimary + wptrSecondary) mod 4 = 3,
--   (rptrPrimary + rptrSecondary) mod 4 = 3,
--   wptrErr = false, rptrErr = false, top err_o = false
theorem secureFifo_err_zero_of_reachable
    (s : SecureFifoState) (hs : SecureFifoInv s) (i : SecureFifoInput) :
    (secureFifoStep s i).err_o = false ∧ SecureFifoInv (secureFifoStep s i)

-- secureFifo_one_step_projection:
--   reset 後 deasserted trajectory で
--   secureFifoToGState (secureFifoStep s true i) =
--     Gen.PrimFifoD2.step (secureFifoToGState s) true i
theorem secureFifo_one_step_projection
    (s : SecureFifoState) (hs : SecureFifoInv s)
    (i : FifoInput (BitVec 8)) :
    secureFifoToGState (secureFifoStep s true i) =
      Gen.PrimFifoD2.step (secureFifoToGState s) true i
```

- Stage 0 probe の Python ビット評価: `out.json`（140 cells）に対し 300 sequences × 10 normal steps で上記 projection/output 一致、500 random steps（`rst_ni`/`clr_i` 含む）で sum invariant と `err_o=0` を確認。
- 既知 caveat: mid-stream reset assertion 中の storage write は `Gen.PrimFifoD2.step` の reset-hold と差が出るため、projection は reset 後 deasserted trajectory に限定（#46 の `gRun` と同規約）。`clr_i=0` 固定。詳細 `research/tasks/prim-fifo-secure/STAGE0_PROBE.md`。

## 想定会場

CPP / FMCAD / CAV / DATE

## 規模

M（Stage 2 契約・Skeleton 後、shim pin/crosscheck・冗長 counter invariant・projection link で 2–4 週想定）
