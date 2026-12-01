# RTL link plan（RTL 意味論と定量性質の接続）

- **作成**: 2026-11-29
- **関連**: issue #9（RTL→コスト→WCET の umbrella）、#6（ラップアラウンド飽和）、#7（CDC 潜時）
- **現状**: `rtl/*.sv` は参照実装、`scripts/rtl_cosim.py` は Icarus によるシミュレーション比較、
  `docs/rtl_correspondence.md` は手動の対応表。**機械検証された RTL リンクは無い**。
- **進捗（2026-11-29）**: skid_buffer pilot は M0–M3 完了（co-sim 6/6、`SilicaMine/Spec/RtlSkid.lean`）。
  G0/contract/blueprint は `research/tasks/rtl-skid-link/`、Stage 3 で G1–G5（Skeleton/監査/registry）を詰める。

---

## 1. 目的

抽象モデル（`SeqCircuit`）で証明した性質を、RTL の意味論に移す。
関数等価だけでなく、**誤差・潜時・コスト**を保存する接続を目標にする。

### やること
- 合成可能な RTL サブセット（レジスタ + 組み合わせ `BitVec` + `if/case`）の浅い意味論
- `abs : RtlState → AbsState` による one-step simulation
- trace 等価、既存定理の移送
- 1 サイクル = 1 のコストを付けた `LatencyRefines` / `CostRefines` への接続

### やらないこと（v1）
- Verilog 全体のパーサ・意味論（X/Z、delta cycle、generate、assertion）
- 最初から `cdc_fifo`（2 クロック）や `axi4_lite`（プロトコル全体）
- シミュレーションを証明の代わりにすること（co-sim は転記ミスの検出まで）

---

## 2. パイロット: `rtl/skid_buffer.sv`

理由:
- 状態が 2 レジスタ（`main`, `skid`）だけで、one-step が書きやすい
- `docs/rtl_correspondence.md` に手動対応表がある
- `SilicaMine/Protocol/SkidBuffer.lean` に 11 定理あり、移送する性質が明確

最初に移送する性質:
- `skid_data_integrity`（no loss / no duplication）
- `skid_output_stable`（backpressure stability）
- （コスト）ready 時の通過が 1 サイクルであること

---

## 3. 定理スタック

```lean
/-- RTL の浅い意味論（1 クロック）。出力は Mealy 型（Moore は `ι` を無視する特殊ケース）。 -/
structure Rtl (σ ι ο : Type) where
  init : σ
  step : σ → ι → σ
  out  : σ → ι → ο
  /-- 到達可能状態の不変条件（`skid_buffer` では `True`） -/
  inv  : σ → Prop

namespace Rtl
def run (R : Rtl σ ι ο) (inp : Nat → ι) : Nat → σ
  | 0 => R.init
  | t + 1 => R.step (run inp t) (inp t)
/-- 観測は入力にも依存する（Mealy）。 -/
def obs (R : Rtl σ ι ο) (inp : Nat → ι) (t : Nat) : ο := R.out (R.run inp t) (inp t)
end Rtl

/-- 抽象化写像（全域） -/
def abs : σ → SkidState

/-- 不変条件の初期化と保存 -/
theorem inv_init : R.inv R.init
theorem inv_step : R.inv s → R.inv (R.step s i)

/-- 1 サイクル一致（到達可能状態・全入力） -/
theorem skid_one_step :
    R.inv s → abs (R.step s i) = SkidBuffer.skidStep (abs s) i

/-- trace 一致（one-step + `inv_init` + `inv_step` の帰納法） -/
theorem skid_trace :
    ∀ inp t, abs (R.run inp t) = SkidBuffer.skidRun (abs R.init) inp t

/-- 既存定理の移送 -/
theorem rtl_skid_data_integrity :
    RtlSkid.DataIntegrity R

/-- コスト付き（1 サイクル） -/
theorem rtl_skid_latency :
    LatencyRefines obs ε 1 R.toSeqCircuit Spec
```

ポイント:
- `abs` は**全域**で、`init` の対応（リセット）を含める
- one-step は **`inv` の下で全入力**。`skid_buffer` は RTL の `default` 分岐が未到達状態を吸収するので
  `inv := True` で全状態定理と一致する。`sync_fifo` の `head/tail/count` 整合性や `ptr < DEPTH`、
  `rr_arbiter` の one-hot 制約はここに入れる（全状態量化だと未到達状態で破綻する）
- **`out` は Mealy 型**（`σ → ι → ο`）にしておく。Moore 型は `fun s _ => o s` で吸収できる。
  FWFT / bypass FIFO、ready/valid の組み合わせ伝播、（register しない）arbiter の `grant` は
  入力依存の出力を持つため、後から Moore → Mealy に変えると全インスタンスの書き直しになる
- コストは `step` に「何サイクルか」を持たせるか、`toSeqCircuit` の 1 ステップ = 1 と定義する

---

## 4. マイルストーン

| M | 内容 | 完了条件 |
| --- | --- | --- |
| **M0** | Icarus 修復 + `rtl/tb/tb_skid_buffer.sv` | `python3 scripts/rtl_cosim.py skid_buffer` が PASS |
| **M1** | `Rtl` モデル + `abs` + one-step + trace | `lake env lean` 通過、`#print axioms` が whitelist 内 |
| **M2** | コスト付き（1 サイクル） | `LatencyRefines` の 1 インスタンス、または通過潜時の上界 |
| **M3** | 既存定理の移送 | `skid_data_integrity` などの RTL 版 |
| **M3.5** | 最小トランスレータ（SV → Yosys JSON → Lean `Rtl`） | `rtl/*.sv` の 2-state 同期サブセットで、生成した `Rtl` が手書きモデルと一致（sim または `rfl`） |
| **M4** | 横展開 | `rr_arbiter` → `sync_fifo` → `sat_accum` → `cdc_fifo` |

### M0 の現状（2026-11-29 完了）

`~/.local/iverilog` に `bin/iverilog` はあったが `lib/<triple>/ivl`（コンパイラ本体）が無かった。
`apt-get download iverilog`（12.0-2build2）→ `dpkg-deb -x` で展開し、`usr/.` を
`~/.local/iverilog/` にコピーして解決した。

```
~/.local/iverilog/bin/iverilog -V   # 12.0 (stable)
python3 scripts/rtl_cosim.py       # summary: 6/6 cases PASS, overall: PASS
```

`scripts/rtl_cosim.py` は `lib/<triple>/ivl/ivl` を自動検出する（Debian の
`/usr/lib/x86_64-linux-gnu/ivl` レイアウトに対応）。

---

## 5. ファイル配置（予定）

```
research/tasks/rtl-skid-link/
  G0_novelty.md
  contract.json
  blueprint.md
  sketches/Skeleton.lean
  audit/{vacuity.lean,mutants/*.lean}
SilicaMine/Spec/RtlSkid.lean        -- Rtl + abs + one-step + trace
rtl/tb/tb_skid_buffer.sv            -- co-sim testbench（既存があれば拡張）
```

---

## 6. リスク

| リスク | 対策 |
| --- | --- |
| RTL サブセットが大きくなる | skid_buffer の 2 レジスタに限定する |
| リセット/初期状態の対応漏れ | `abs R.init = C.init` を独立定理にする |
| メモリ初期化（sync_fifo） | まず skid_buffer、次に FIFO で `mem` の初期値を明示 |
| blocking / nonblocking の差 | 浅い意味論では「次状態 = 関数」に固定し、RTL 側は `always_ff` のみ |
| X/Z | v1 では扱わない（合成可能サブセットのみ）。V2 では `if (X)` の意味論を契約で明示する（下記 §8.6 補足） |
| Icarus が動かない | M0 を分離し、M1 はシミュレーション無しでも進める |
| **手動転記の TCB**（`rtl/*.sv` ↔ `SilicaMine/Spec/*.lean`） | co-sim は転記ミス検出のみで証明ではない。M3.5 の最小トランスレータで置き換える。それまでは論文・PR で TCB と明記する（`claim_guard` の RTL_OVERCLAIM が未修飾の主張を検出） |

---

## 7. 新規性と会場

- 関数等価は Kami（Coq）、Kôika（Coq）、Rtl2lean（Lean 4）、K-CIRCT が既にある
- 残るのは **性質保存付きの接続**:
  - RTL のサイクル数 → 潜時/WCET（#9）
  - RTL の `BitVec` ラップ → 飽和誤差（#6）
  - RTL の CDC → end-to-end 潜時（#7）
- 会場: FMCAD / CAV（tool）、DATE / ICCAD（artifact）。主張は「プロトコルライブラリの
  手動対応表を、機械検証されたリンクに置き換える」に限定する。


---

## 8. 長期目標: full Verilog 意味論

最終的には「合成可能なサブセット」ではなく **Verilog / SystemVerilog 全体**を目標にする。
ただし IEEE 1364-2005 + IEEE 1800-2023 の完全な形式意味論は誰も達成しておらず、
一気に作ると意味論の定義だけで終わる。段階を切って、各段で「何を証明したか」を
論文・artifact にする。

### 8.1 「full Verilog」の定義を固定する

| 軸 | 選択肢 | 本 plan の取り方 |
| --- | --- | --- |
| 言語 | Verilog-2005 / SystemVerilog-2023 | まず synthesizable SystemVerilog、次に simulation semantics |
| 意味論 | 合成（同期更新） / シミュレーション（event-driven） | 両方を定義し、**coherence 定理**で結ぶ |
| 値 | 2-state / 4-state (X/Z) | v1 は 2-state、v2 で 4-state |
| 時間 | サイクル / 遅延 (`#`) | サイクルから始め、v3 で離散時間 |
| 階層 | 単一モジュール / hierarchy, generate | v1 で hierarchy、v2 で generate |

### 8.2 ラダー

| 版 | 範囲 | 主定理 / 成果物 |
| --- | --- | --- |
| **V0** | 1 ブロック、2-state、1 クロック（本 pilot） | one-step + trace + 性質移送 |
| **V1** | hierarchy、パラメータ、メモリ、signed/unsigned、part-select | モジュール合成の simulation 定理 |
| **V2** | 4-state、X/Z、初期化、リセット | 4-state → 2-state の refinement |
| **V3** | event-driven simulation（blocking/NBA、delta cycle、`#`、`initial`） | race-free 条件下の決定性 |
| **V4** | 合成意味論との coherence | 「clocked discipline の下で simulation = synchronous update」 |
| **V5** | synthesizable SystemVerilog（struct、packed array、interface、generate、function/task） | サブセットの拡張 |
| **V6** | 標準 conformance | Icarus / Verilator / Yosys との差分テスト、意味論のメタ理論 |

### 8.3 実装方針: パーサは書かない

Verilog のパーサをフルスクラッチで書くのは非現実的。**既存フロントエンド → 小さな IR → Lean 意味論**
の順にする。

- 候補: Yosys（RTLIL）、CIRCT/MLIR（K-CIRCT 2026 が意味論を提供）、slang / Verible（SystemVerilog parser）、
  Rtl2lean（Verilog→Lean、arXiv 2607.16855）
- Lean 側は IR の意味論に集中し、フロントエンドの翻訳は **translation validation**（インスタンスごとの証明）で担保する
- conformance は Icarus を oracle にした差分テスト（`scripts/rtl_cosim.py` を拡張）

**TCB を縮める順序（M3.5）**: V5/V6 を待たず、2-state 同期サブセットに限った
`SV → Yosys JSON → Lean Rtl` を V1-b の直後に置く。yosys は未導入なので、まず
`read_verilog` + `write_json` の出力（`always_ff` と組み合わせ式のみ）を Lean の
`Rtl` に落とす最小実装から始める。パーサは書かずに、「手動対応表を Lean に写した
だけでは？」という査読指摘に答えるための第一歩になる。

### 8.4 研究課題（full Verilog で新規性が出る場所）

1. **simulation / synthesis coherence**: event-driven 意味論と同期更新意味論がいつ一致するか
2. **X/Z の refinement**: 4-state から 2-state への健全な抽象化
3. **delta cycle と決定性**: race-free 条件の形式的特徴づけ
4. **階層・パラメータ・generate の合成性**
5. **定量性質の移送**: コスト・潜時・誤差を IR レベルで保存する（#9, #6, #7 の延長）

### 8.5 非主張

- 「IEEE 1800 全体を 1 本の論文で形式化する」とは主張しない
- パーサの正しさは翻訳検証に委ね、フロントエンド自体は trusted とする（明記する）
- 合成可能性（synthesizability）の証明は別問題として切り離す

### 8.6 現行スライスと issue 対応（この節が roadmap の正本）

Stage 0 の候補整理（#11）の結論。ラダーを「意味論そのもの」として主張すると
2025 年の 2 本（λV `10.1145/3622805`、Rocq `10.1145/3763084`）でほぼ埋まるため、
差別化は **(a) 抽象モデルへの移送、(b) コスト/潜時/誤差の添字、(c) 4-state→2-state、
(d) multi-clock** に限定する。

| スライス | 主張 | 状態 | issue |
| --- | --- | --- | --- |
| V0 skid_buffer | one-step + trace + 性質移送 | merged | #10 / PR #12 |
| V1-b `sync_fifo` | メモリ + パラメータ + 幅演算の trace を `fifoCircuit` に移送 | 進行中 | #17 |
| V2-a 4-state | `XFree` の下で 4-state trace が 2-state に refine、逆は反例 | 進行中 | #14 |
| V1-a 階層 | instantiation を含む合成性 | **kill**（#29）。`Rtl.step` が純関数なので `hier_abs_comp` は `rfl`、`hier_one_step` は `Prod.ext`＋子の one-step。`Core.ApproxRefinement.seq` に合成則が既にある。Rocq 2025 にも階層定理はない（方法論のみ） | ~~#29~~ |
| V5-a ストール下の潜時 | チェーン全体の遅延 | **kill**（#26）。容量 $\sum d_i$ のチェーンは $\sum d_i$ の 1 FIFO と遅延同値で、`cdc_delay_bound` ＋3 行に還元。正しい界は $\sum d_i \cdot k$（issue の $L_1+L_2+k$ は偽） | ~~#26~~ |
| CDC-a multi-clock | 2 段同期の定理化 | **kill**（`+L` は偽。正しくは `(depth+L)·P−1` で depth 1 のみ tight、論文節にならない）。二側面 stale モデルは新規テーマ | ~~#22~~ |
| M3.5 トランスレータ | `SV → Yosys JSON → Lean Rtl`（2-state 同期サブセット） | 起票済み | **#23** |
| V3 決定性 / V4 coherence / V6 conformance | — | **見送り**（Rocq 2025 の Thm 4.4 + confluence + race-free 述語、λV の Icarus スイートで既存） | — |

補足（V1-b の falsifier 訂正）: `rtl/sync_fifo.sv` は `ptr == PTR_W'(DEPTH-1)` の
**比較**でラップするため、非 2 冪 `DEPTH` でも `mem[tail_q]` は範囲外にならない
（iverilog 12.0、`DEPTH=3` で 40 サイクル乱択を確認）。範囲外になるのは
`(ptr+1) % 2^PTR_W` という素朴モデル側であり、`rtlFifo_ptrWrap` は
「比較ラップ = `DEPTH` を法とするラップ」と定式化する。

補足（V2-a の `if (X)` 意味論）: IEEE 1800 の simulation semantics では `if (X)` は
**else 側**を取る（X を falsey とみなす）ため、「X を 0/1 に具体化した結果が元の X の
結果に含まれる」という単調性は成り立たない。V2-a は simulation 準拠を採用し
（`research/tasks/xfree-refinement/blueprint.md`）、`XFree` を制御入力
（`inValid` / `outReady`）に要求することで `if` に X が到達しないようにしている。
式レベルの `?:` は LRM の merge 規則（両分岐が等しければその値、異なれば X）を使い、
procedural `if` とは**別物**として扱う。合成的な単調 3 値論理版が要るなら別契約にする。

---

## 9. External RTL references (unmodified)

- `external/nand_controller`: [`thesourcerer8/nand_controller`](https://github.com/thesourcerer8/nand_controller),
  SystemVerilog, **LGPL-2.1**, pinned as a git submodule and **not modified**.
  Used as the ONFI command-FSM / timing reference; the Lean model stays a
  separate work under `SilicaMine/`.
- Initialize with `git submodule update --init --recursive`.
- Alternative (not vendored): OpenTitan `flash_ctrl` (Apache-2.0), a
  well-maintained embedded-flash controller with ECC/FIFO, if a permissive
  storage controller is preferred and ONFI is not required.
- Policy and inventory: `docs/external_rtl.md`.
