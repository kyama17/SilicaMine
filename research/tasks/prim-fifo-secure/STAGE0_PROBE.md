# Stage 0 probe memo — `prim-fifo-secure`（OpenTitan `prim_fifo_sync` Secure=1）

- **日付**: 2026-12-26 JST
- **入力**: 人間 Gate 回答 `#a2796ca0`「進めてください」を受領した `@OpenCode` の指示。
- **対象**: 候補2 `prim_fifo_sync Secure=1`。追加上流ファイル pin（`prim_count`×2 / `prim_count_pkg` / `prim_flop` 相当）と Yosys 0.71 互換 shim を許容して read-only probe。
- **新規 Lean production 実装**: **なし**（契約 freeze 前）。repo 既存ファイルの変更はなし（probe 成果物のみ `research/tasks/prim-fifo-secure/probe/` に保存）。
- **結論**: **Stage 0 probe PASS（条件付き）**。Yosys 0.71+164 で `Secure=1, Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, NeverClears=0` の adapted netlist JSON を再現可能に生成できた（140 cells、SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`、2 回の clean run が byte-identical）。`secureFifo_err_zero_of_reachable` と `secureFifo_one_step_projection` の候補は Python のビットレベル JSON 評価で非空虚に支持された。Stage 1 issue 起票材料は `STAGE1_ISSUE_DRAFT.md`。

---

## 1. 上流 pin と追加 closure

- 上流: `lowRISC/opentitan` commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`（2025-05-19、Apache-2.0）。既存 #46/#58/#50 と同じ commit。
- 既存 #46 closure（`external/opentitan/sources.json` の 10 ファイル、`prim_fifo_sync.patch`、`shim/prim_util_pkg.sv`）をそのまま使用。トップ `prim_fifo_sync.sv` は #46 の storage flatten patch 適用済みのコピー（probe での SHA-256 `05b8d0164246d7aec7c5707baaef537e80293c3c44c45e35a5e220595f5a5067`）。
- **追加 upstream ファイル（すべて commit pin の raw URL から取得、未変更）**:

| Upstream path | SHA-256 | bytes | 役割 |
| --- | --- | --- | --- |
| `hw/ip/prim/rtl/prim_count.sv` | `ca250480197b9558b8159072138eece290f1a678bcfe6be32e601c44931c898d` | 12,206 | Secure 用 2 重化 counter（`prim_fifo_sync_cnt` から 2 個、それぞれ primary/secondary の 2 flop） |
| `hw/ip/prim/rtl/prim_count_pkg.sv` | `8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df` | 595 | `Clr/Set/Incr/Decr` action masks |
| `hw/ip/prim_generic/rtl/prim_generic_flop.sv` | `aee23ae22d314f2e9ef672f1d2da4555d29e9a0e0dc2d2b5f8b81f6396a39951` | 620 | `prim_flop` の generic 実装（pinned commit に `prim/rtl/prim_flop.sv` は存在しない） |

- `prim_secded_pkg.sv` は取得確認したが、この closure では使用しない（`prim_count` の import/参照は `prim_count_pkg` のみ）。

## 2. Shim 範囲（Yosys 0.71+164 互換）

既存 #46 の `shim/prim_util_pkg.sv`（SHA `121c9e80…`）は不変。追加 shim は以下の 3 ファイル。probe の確定版は `research/tasks/prim-fifo-secure/probe/shim/` に保存。

| Shim file | SHA-256 | 上流との差分・範囲 |
| --- | --- | --- |
| `prim_count_pkg.sv` | `aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15` | 上流の `typedef enum action_mask_t {Clr=4'h1, Set=4'h2, Incr=4'h4, Decr=4'h8} action_e;` を、同じ 4-bit 値の `localparam logic [3:0]` 4 個へ置換（`action_e` は closure 内で未使用）。Yosys 0.71 は enum typedef を `TOK_USER_TYPE` で拒否したため。ライセンスヘッダ維持。 |
| `prim_flop.sv` | `6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549` | `prim_generic_flop.sv` の module 名を `prim_generic_flop` → `prim_flop` に変更しただけのコピー。RTL body は byte 同一（ヘッダ含む）。 |
| `prim_count.sv` | `c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039` | 上流 `prim_count.sv` からの representation-only shim: (i) Yosys 0.71 が module header の `import prim_count_pkg::*;` を拒否するため import 行を除去（active code で package 定数を使用しない。assertion は `INC_ASSERT` 未定義で preprocessor が除去）、(ii) `parameter action_mask_t PossibleActions` を `parameter logic [3:0] PossibleActions = 4'hF` へ（同じ 4-bit all-ones 既定値）、(iii) 2 次元 packed array `ResetValues` / `cnt_d` / `cnt_d_committed` / `cnt_q` / `fpv_force` を flat `NumCnt*Width` vector と indexed part-select に展開し、generate 内 `ResetValueK = (k == 0) ? ResetValue : ({Width{1'b1}} - ResetValue)` で primary/secondary の reset 値を与える（#46 の storage flatten と同じ Yosys 0.71 制約対応）。assertion 内の index も同じ flat index に置換（`INC_ASSERT` 未定義ではコンパイル対象外）。 |

**Trust boundary（Stage 0 時点の整理）**:
- 上流 3 ファイルは commit + SHA-256 pin、未変更。
- `prim_count.sv` shim は representation-only と主張するが、上流の完全な検証ではなく、`prim_count` の active 回路（2 flop + saturation/wrap/error）の意味保存は Stage 2/3 の Lean モデル化と独立 crosscheck で詰める。特に `prim_count.sv` の assertion 側編集は `INC_ASSERT` を有効にしない限り設計に影響しない。
- `prim_flop.sv` は generic flop への module 名 alias（実質的には rename）。技術ライブラリ wrapper は commit に存在しない。
- `prim_fifo_sync_cnt.sv` と `prim_fifo_sync.sv`（#46 patch 済み）は未変更。`prim_fifo_sync_cnt.sv` の `prim_count_pkg::Clr/Set/Incr` 参照は shim package でそのまま解決する。

## 3. 再現 pipeline と JSON pin

Probe 実行環境: Yosys `0.71+164 (git sha1 9e75a4385, Release, clang++ 21.1.8)`（この環境では `/tmp/opencode/ocs-second/oss-cad-suite/bin/yosys`）。

`work/` で `prim_fifo_sync.sv`（patch 済み）を root、既存 upstream 10 ファイルと追加 3 ファイルを `upstream/`、shim を `shim/` に置き、次を実行:

```bash
read_verilog -sv -I upstream -I shim \
  shim/prim_util_pkg.sv shim/prim_count_pkg.sv shim/prim_flop.sv \
  shim/prim_count.sv upstream/prim_fifo_sync_cnt.sv prim_fifo_sync.sv;
chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
  -set Secure 1 -set NeverClears 0 prim_fifo_sync;
hierarchy -top prim_fifo_sync;
proc; opt_clean; flatten; delete t:$scopeinfo; opt_clean;
write_json out.json
```

- **JSON SHA-256**: `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`（`out.json` と別 run の `out2.json` が byte-identical、`cmp` 成功）。
- **Census**: **140 cells**: `$add 13, $adff 7, $and 7, $dff 1, $eq 3, $logic_and 20, $logic_not 12, $logic_or 4, $mul 2, $mux 37, $ne 2, $neg 2, $not 9, $or 2, $reduce_and 4, $shift 2, $shiftx 1, $sub 8, $xor 4`。
- **Ports**: 12 ports / 27 bits（`clk_i, rst_ni, clr_i, wvalid_i, wready_o, wdata_i[8], rvalid_o, rready_i, rdata_o[8], full_o, depth_o[2], err_o`）。
- **Register map（7 `$adff` + 1 `$dff`）**:

| 機能 | Cell 名（flatten 後） | 型 / width / ARST | Q bits |
| --- | --- | --- | --- |
| wptr primary counter | `...u_wptr.\gen_cnts[0].u_cnt_flop.$procdff$244` | `$adff` / 2 / `00` / active-low | 191,192 |
| wptr secondary counter | `...u_wptr.\gen_cnts[1].u_cnt_flop.$procdff$249` | `$adff` / 2 / `11` / active-low | 193,194 |
| wptr error reg | `...u_wptr.$procdff$239` | `$adff` / 1 / `0` | 31 |
| rptr primary counter | `...u_rptr.\gen_cnts[0].u_cnt_flop.$procdff$244` | `$adff` / 2 / `00` / active-low | 109,110 |
| rptr secondary counter | `...u_rptr.\gen_cnts[1].u_cnt_flop.$procdff$249` | `$adff` / 2 / `11` / active-low | 111,112 |
| rptr error reg | `...u_rptr.$procdff$239` | `$adff` / 1 / `0` | 32 |
| `under_rst` | `$procdff$234` | `$adff` / 1 / `1` / active-low | 216 |
| 16-bit storage | `$procdff$227` | `$dff` / 16 / no reset | 286..301 |

- `err_o` は top output 28 で、wptr error reg と rptr error reg の OR。`clr_i=0` を model 入力で固定する #46 の規約を踏襲（`NeverClears=0` は Secure=1 の artifact のままだが、model の `FifoInput` には `clr_i` がない）。

## 4. First lemma 候補の検証

### 4.1 `secureFifo_err_zero_of_reachable`

候補の内容: Secure=1 netlist の到達状態では、冗長カウンタの和が各 pointer で `2^Width - 1 = 3`（mod 4）に保たれ、各 `prim_count` の error register と top `err_o` は 0。

- 確認方法: `work/out.json` を Python で正確に評価（全 140 cell、Yosys の `$mux`/`$shift`/`$adff` 等を 2-state で忠実に実装）。
- 結果: **500 random steps**（`rst_ni`, `clr_i`, `wvalid_i`, `wdata_i`, `rready_i` を毎 step ランダム、reset 中を含む）で `(wptr_pri + wptr_sec) mod 4 = 3`、`(rptr_pri + rptr_sec) mod 4 = 3`、`w_err = r_err = err_o = 0` が常に成立。
- 直観: reset で `(0,3)`、increment/clear/set の各 action が primary/secondary を相補更新し、`err_d = (sum != 3)` は常に false。Yosys で 7 個の `$adff` のうち 2 個が error register、4 個が primary/secondary flop に対応。

### 4.2 `secureFifo_one_step_projection`

候補の内容: `secureFifoToGState` を `(wptr_primary, rptr_primary, under_rst, storage)` から `Gen.PrimFifoD2.GState` へ定義すると、`SecureFifoInv`（pointer/error系の不変条件）の下で

```lean
secureFifoToGState (secureFifoStep s true i) =
  Gen.PrimFifoD2.step (secureFifoToGState s) true i
```

が成り立ち、出力も到達状態で `Gen.PrimFifoD2.out` と一致する。

- 確認方法: 上記 Python evaluator で、Python の参照実装 `Gen.PrimFifoD2`（Lean の `Gen/PrimFifoD2.lean` の step/out をそのまま翻訳）と比較。
- 結果: reset（`rst_n=0`）後の **300 sequences × 10 steps = 3,000 normal steps** で、投影 state が全 step 一致、`rvalid_o`/`wready_o`/valid 時の `rdata_o` が一致、`err_o=0`。reset 直後は wptr/rptr=0、underRst=true、storage=0、wptr/rptr secondary=3。
- **観察された既知 caveat（#46 と同じ）**: mid-stream で `rst_n=0` を assertion しながら `wvalid_i=1` を同時に与えると、storage は reset-less `$dff` の write cone が `fifo_incr_wptr` を評価し得るため、RTL の storage が write される可能性がある。一方 `Gen.PrimFifoD2.step` の reset branch は `mem` を保持する。したがって `secureFifo_one_step_projection` は **reset 後の deasserted trajectory**（#46 の `gRun` と同じ規約）に限定し、mid-stream reset 中の write は別 lemma/非主張にする。`clr_i` は model で 0 固定とする。
- `rvalid_o` と `Gen.out.outValid` の `underRst` 差は #46 の既知の非主張（`underRst=true && !empty` は到達不能）に従う。

**注**: これらは Python のビットレベル検証（非カーネル）であり、Lean の証明ではない。Stage 1 issue では first lemma 候補として提示し、Stage 2 の契約 freeze 後に Lean skeleton / 証明を書く。

## 5. Stage 1 live 先行研究調査（Secure=1 追加分、2026-12-26）

- **ローカル `mine_map.py check "OpenTitan prim_fifo_sync Secure=1 prim_count redundant counter link" --external`** → **SIMILAR_EXISTS (exit 12)**。再利用候補は自コーパスの #46/#58/#50 系と `spec_prim_fifo_d2_xshadow` 等のみ。`ALREADY_MINED` / `IN_PROGRESS` なし。
- **GitHub code search（bounded、2026-12-26）**: `prim_count language:Lean` は VCSimpler の `Primrec` / ZC string など無関係のみ。`prim_count_pkg` は OpenTitan/Caliptra/Verilator など SystemVerilog RTL のみで、Lean の外部 RTL リンク・Secure counter 定理はヒットなし。**0-hit は bounded negative evidence**。
- **arXiv HTML search（6 クエリ、HTTP 200）**: `"prim_count"` 0、`OpenTitan Secure counter` 1（Chypothermia `2609.11442`、clock freezing の side-channel attack で、Lean リンクではない）、`redundant counter fault detection formal verification` 0、`secure counter fault injection formal` 0、`redundant register fault detection theorem prover` 0、`fault-tolerant hardware verification Lean` 1（quantum error correction `2605.16523`、無関係）。
- **OpenAlex `title_and_abstract.search`（4 クエリ、HTTP 200）**: `Secure counter fault injection hardware verification` count 1（無関係 IoT memory security）、他 3 クエリ 0。
- **Crossref bibliographic（2 クエリ、HTTP 200、bounded）**: fault injection/formal verification の一般文献（例 `10.1145/3650212.3685552`, `10.1109/dsdcps00089.2026.00056`）はあるが、OpenTitan `prim_count` / Secure=1 external Lean link の直接先行は見つからず。詳細生データ `/tmp/opencode/stage1_fb_secure_search.json`。
- **既存 #46 の先行研究**: #46 G0 / #115 G0 の live 確認（Axilicon, Rtl2lean, CircuitProver, LeanHardware, InFormal, Verilog semantics 等）を継承。Secure=1 で追加される差分は「OpenTitan `prim_count` 2 重化 counter の 4 flop + 2 error reg を含む多モジュール closure を 140-cell JSON pin として取り込み、error-free invariant と non-secure model への one-step projection を kernel-check する」点。個々の説明変数（冗長カウンタ、fault detection）は一般に既知であり、新規性は特定 adapted netlist の pin/shim/link と kernel 証明の確実さに限定する。

## 6. Falsifier / Kill criteria（候補2）

- **F1（shim の意味保存破壊）**: `prim_count.sv` shim の flatten/parameter 変更が上流 `prim_count` と非等価、または `prim_count_pkg`/`prim_flop` shim が active logic を変える → 独立 crosscheck で検出したら KILL/再設計。shim は representation-only の範囲を超えて上流動作を変更してはならない。
- **F2（再現不能）**: clean checkout から同じ Yosys 0.71 と shim/upstream closure で JSON が byte-identical にならない、または 140 cells / SHA が安定しない → pin 不成立として KILL。
- **F3（first lemma 不成立）**: `err_o` が到達状態で 0 にならない、または `secureFifo_one_step_projection` が reachable invariant 下で `Gen.PrimFifoD2.step` に一致しない → 主題の主張が破綻（Python probe では 3,000+500 steps 支持だが、Lean 証明と crosscheck で再検証）。
- **F4（#46 再ラップ）**: 新しい `prim_count` 4 flop / 2 error reg / 2 重化 invariant を使わず、既存 `Gen.PrimFifoD2` の再パッケージや 1-step projection の単なる `simp` に還元される、または新規定理が `Gen.PrimFifoD2.step` の既存定理と同型 → KILL / engineering note に格下げ。
- **F5（scope overclaim）**: 物理 fault injection の完全検出、全 fault model の網羅、full Verilog/SystemVerilog semantics、synthesis/timing、Secure=0/#46 の一般化、と主張する → KILL。今回の `err_o=0` は fault-free(no `PrimCountFpv` force) 正規動作の冗長 counter 不変条件であり、物理故障検出保証ではない。
- **F6（TCB/新規性）**: 追加 shim が信頼境界を拡大しすぎて `prim_count` の意味保存が説明不能、または直接 prior art が同じ link を公開している → KILL / prior-art record。

## 7. 成果物・次の一手

- Probe shim snapshot: `research/tasks/prim-fifo-secure/probe/shim/{prim_util_pkg,prim_count_pkg,prim_flop,prim_count}.sv`
- Stage 1 issue 材料: `research/tasks/prim-fifo-secure/STAGE1_ISSUE_DRAFT.md`
- 既存 FB / XL: Stage 1 調査・issue 起票は **#146 / #147** で完了済み（前ターン）。
- **Stage 1 issue 起票済み**: **#148** https://github.com/kyama17/SilicaMine/issues/148（`kind:theme`, `stage:1-survey`, `area:spec`, `priority:high`, `status:needs-human`）。G0 前の人間 Gate 待ち。`silicon-boundary-x` の `explore:false` は維持。新規 Lean production 実装・contract/blueprint は freeze 前に行わない。
