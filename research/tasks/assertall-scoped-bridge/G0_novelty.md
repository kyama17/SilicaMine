# G0 / Stage 1 調査メモ: 候補1 — AssertALL 型 bridge theorem と SilicaMine の ScopedLatencyRefines・4-state X 契約の接続

- **日付**: 2026-12-26 JST（live API 照合: 2026-12-26 UTC）
- **依頼元**: チーム SilicaMine LEADER `@OpenCode`（pve01100/t9v）
- **調査者**: RESEARCH `@Researcher_t5b`（pve01100/t5b）
- **対象候補**: 「RTL レベルの局所検査／モデル検査結果を machine-checked bridge theorem で SilicaMine のスコープ付き 4-state `LatencyRefines` 契約へ合成できるか」
- **判定**: **KILL（prior-art saturated / definitional wrapper / AssertALL 2-state 一般化）**
- **マイニング**: なし。`contract.json` / `blueprint.md` / `Skeleton.lean` / `SilicaMine/` は作成・変更しない。新規性主張なし。Stage 3 へ進めない。

---

## 1. なぜこの候補が wrapper / re-skin に潰れるか（先に結論）

SilicaMine 側の受け皿はすでに次の形で存在する。

- `LatencyRefines obs ε l C F := ∀ inp t, |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε`（`Core/LatencyRefinement.lean`）。
- `ScopedLatencyRefines P obs ε l C F := ∀ inp, P inp → ∀ t, |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε`（`Spec/ScopedLatencyRefines.lean`）。`P` で入力ストリームを制限するだけで、凍結 `LatencyRefines` を弱化せず、`UnrestrictedProtocol` に対する保存則・単調性・ラフネスが既に証明済み。
- RTL／netlist から抽象モデルへの one-step link＋帰納＋性質移送は、`YosysSkid` / `YosysFifoParamLink` / `YosysPrimFifo` / `YosysPrimArbiterPpc` / `PpcArbiterGeneric` / `CdcFifoAsync` などで既に同一パターンが反復されている。
- 4-state X については `FourState` / `alpha : FourState → Option Bool` / `XFree` / `xfreeInput` / `alpha_eval4` / `rtlSkid_xfree_trace` / `xTopObs` / sticky 持続ギャップ 1 の境界定理群（`XStickyLatency`, `XResetSticky`, `XPowerRetention`, `XBusArbiter`, `XDftScan`, `XClockGate`, `XResetSync`）と、`ScopedLatencyRefines` の clean-release／clause necessity 証人がある。
- 未信頼モデルチェッカの出力をカーネルで再証明するパターンは #50 `prim-arbiter-curiosity`（pono IC3/PDR の不変条件候補を `inv_init`/`inv_step`/`inv_prop` で再証明）に、証明書付き SAT の利用は `BVDecideBridge`（`bv_decide`）に既にある。

したがって候補の「bridge theorem」は、形式的には次のいずれかにしかならない。

1. **定義ラッパー**: `∀ inp, P inp → ∀ t, localCheck inp t → |obs (C.eval inp (t+l)) - obs (F inp t)| ≤ ε` を `ScopedLatencyRefines` の定義展開・帰納で示すだけ。`localCheck` が外部モデルチェッカの出力を前提にしているなら、Lean が証明するのは「前提が成り立てば契約が成り立つ」という条件文であり、SVA 意味論・generator・モデルチェッカの正しさは TCB の外に残る。
2. **AssertALL bridge の 2-state 一般化**: AssertALL はすでに #141 `research/tasks/paper-radar-aftd-assertall/G0_novelty.md` で prior-art record 済み。per-clock SVA ＋設計忠実モデル＋signal map から「全 SVA が成り立てば RTL port behavior は仕様で許される」を導く bridge は AssertALL の主張そのもの。4-state を足すだけなら「2-state AssertALL の一般化」で、kill 条件に当たる。
3. **既存 X ライブラリの再スキン**: 4-state 側の非自明部分（knownness の保存、X-free のスコープ、`xTopObs` の sticky gap 1）は既存モジュールにあり、`ScopedLatencyRefines` の clean-release 正例と clause necessity 証人も既出。新しい状態変数・不変条件・反例が残らない。

実在の非ラッパー課題を作るなら「SVA の 4-state 意味論＋モデル検査証明書（LRAT/k-induction/IC3/PDR など）を Lean で検証し、その結果を定量誤差付き `ScopedLatencyRefines` へ接続する」ことになるが、それは **certified hardware model checking** という別の飽和テーマであり（§3 の証明書文献群）、候補1の限定スコープを超える。しかも SilicaMine の X ライブラリは既に 2-state モデル検査が X を扱えないことの境界（X-optimism、sticky X、scoped X-free）を証明済みで、新規の数学的障害は見当たらない。

---

## 2. Live API 照合ログ（2026-12-26 UTC）

生データ: `/tmp/opencode/assertall_g0_queries.json`, `/tmp/opencode/assertall_g0_targeted.json`, `/tmp/opencode/assertall_g0_targeted2.json`, `/tmp/opencode/candidate1_extra_verify.json`。

### 2.1 arXiv

| 検索／エンドポイント | 結果 |
| --- | --- |
| `https://arxiv.org/search/?query="bridge theorem" "model checking"&searchtype=all&...` | HTTP 200、**1 hit** = AssertALL `2612.32439` のみ |
| `https://arxiv.org/search/?query="theorem proving" "model checking" RTL&...` | HTTP 200、**1 hit** = AssertALL `2612.32439` のみ |
| `https://arxiv.org/search/?query="SystemVerilog assertions" theorem&...` | HTTP 200、**1 hit** = AssertALL `2612.32439` のみ |
| `https://arxiv.org/search/?query="model checking" "theorem proving" hardware&...` | HTTP 200、4 hits = AssertALL, CircuitProver `2607.27259`, `1110.4675`, `1103.2246` |
| `https://arxiv.org/search/?query=Lean model checking hardware&...` | HTTP 200、14 hits。新規関連: `2612.19369`（Lean 4 hardware proof trust audit）, `2612.15803`, `2612.05355` など |
| `https://arxiv.org/search/?query=IC3 certificate verification&...` | HTTP 200、2 hits = Vigil `2612.16181`, CAPDR `2605.16472` |
| `https://arxiv.org/search/?query=bounded model checking certificate Lean&...` | HTTP 200、10 hits だが該当する Lean 証明書ブリッジなし（臨床試験・量子等） |
| `https://arxiv.org/search/?query="X-propagation" formal&...` | HTTP 200、1 hit で該当なし（本文では X-propagation 0） |
| `https://arxiv.org/abs/2612.19369` | HTTP 200、**VERIFIED**。Yasir Mahmud, *How Much Can You Trust a Lean 4 Hardware Proof? Trust Boundaries, Ecosystem Audit, and Certificate-Checking Costs*, 2026-12-11。32 Lean 4 HW works / 12 projects / 14,294 theorems replay、86.6% kernel-only、native evaluation 依存、生成 assertion が実は admitted 等、頭打ち結果は kernel-checked かつ artifact についてのものは 0。SAT/algebraic 証明書を Lean 内で検査（外部検証チェッカの約 1.5x / 64-bit 乗算 12x）。Lean 内の証明書検査費用と trust boundary を明示化。 |
| `https://arxiv.org/abs/2605.16472` | HTTP 200、**VERIFIED**。Arman Ferdowsi, Laura Kovacs, *Certificate-Aware Property-Directed Reachability*（v2 2026-07-30）。PDR/IC3 の証明書サイズ・checker time・再現性を ranker で改善。ranker は TCB 外、SAT guard を迂回不可、全 SAFE/UNSAFE claim に独立 checker 接受。HWMCC 2024 bit-level 安全性。 |

### 2.2 OpenAlex（`title_and_abstract.search`）

| クエリ | 結果 |
| --- | --- |
| `"bridge theorem" "model checking"` | HTTP 200、count **2** = AssertALL `10.48550/arxiv.2612.32439` と無関係 Zenodo 1 件 |
| `"SystemVerilog assertions" Lean` | HTTP 200、count **2** = AssertALL と無関係 1 件 |
| `"SVA" "Lean 4"` | HTTP 200、count **1**（AssertALL なし、無関係 Zenodo のみ） |
| `"model checking" "theorem proving" hardware` | HTTP 200、count 138。上位: Kaivola–Aagaard 2000、Guo et al. 2016、Shankar 1997、Melham 2004、O'Leary 2009、Joyce–Seger 1994 |
| `"certifying" "hardware model checking"` | HTTP 200、count 14。上位: Yu–Biere–Heljanko 2019/2021、Froleyks et al. 2024 phase abstraction / 2025 HWMCC certificates / 2026 constraints、Griggio et al. 2021 |
| `"four-state" "formal verification" hardware` | HTTP 200、count **1** = InFormal `2612.05161`（Lean 4 の FourState 定理なし、既知 #73 範囲） |
| `"SystemVerilog assertions" formal semantics` | HTTP 200、count 7。Cerny et al. books/chapters、EvoSVA `2612.10971` など。Lean 定理なし |
| `"X-propagation" formal verification` | HTTP 200、count 3。Dehbashi et al. 2014（testability）、Siegel 2010、Hu et al. 2020（formal model）。Lean FourState 持続定理なし |
| `"latency" refinement hardware theorem prover` | HTTP 200、count 6。Granite `2607.27480` ほか。Scoped latency の Lean 定理接続なし |
| `Lean RTL refinement model checking SVA` | HTTP 200、count 13。LeanHardware、Axilicon、Large Lemma Miners、CHERIoT-Ibex など。直接の bridge 定理なし |

### 2.3 Crossref / DOI

| DOI | Crossref | OpenAlex | 判定 |
| --- | --- | --- | --- |
| `10.48550/arXiv.2612.32439` | 404（DataCite DOI） | 200、title 一致 | arXiv abs と OpenAlex で **VERIFIED** |
| `10.1007/978-3-030-62136-0_16` | 200 | 200 | **VERIFIED** Marmsoler 2020 |
| `10.1007/3-540-44659-1_21` | 200 | 200 | **VERIFIED** Kaivola–Aagaard 2000 |
| `10.1007/3-540-48234-2_1` | 200 | 200 | **VERIFIED** Rushby 1999 |
| `10.1007/3-540-57826-9_135` | 200 | 200 | **VERIFIED** Joyce–Seger 1994 |
| `10.1007/11757283_7` | 200 | 200 | **VERIFIED** Manolios 2006 |
| `10.1007/978-3-540-24756-2_3` | 200 | 200 | **VERIFIED** Melham 2004 |
| `10.1109/hst.2016.7495569` | 200 | 200 | **VERIFIED** Guo et al. 2016 |
| `10.1007/978-3-030-32409-4_32` | 200 | 200 | **VERIFIED** Yu–Biere–Heljanko 2019 |
| `10.1007/978-3-030-81688-9_17` | 200 | 200 | **VERIFIED** Yu–Biere–Heljanko 2021 |
| `10.34727/2022/isbn.978-3-85448-053-2_11` | 404 | 200 | 書誌は OpenAlex のみ **VERIFIED**（Stratified Certification for k-Induction） |
| `10.1007/978-3-031-63498-7_17` | 200 | 200 | **VERIFIED** Froleyks et al. 2024 |
| `10.1007/978-3-031-98668-0_14` | 200 | 200 | **VERIFIED** Froleyks et al. 2025 |
| `10.1007/978-3-032-26204-2_9` | 200 | 200 | **VERIFIED** Froleyks et al. 2026 |
| `10.1007/s10703-021-00369-1` | 200 | 200 | **VERIFIED** Griggio–Roveri–Tonetta 2021 |
| `10.1145/3622805` | 200 | 200 | **VERIFIED** Chen et al. OOPSLA 2023 |
| `10.1145/3720484` | 200 | 200 | **VERIFIED** Lööw PACMPL 2025 |
| `10.1145/3763084` | 200 | 200 | **VERIFIED** Choi–Kim–Kang PACMPL 2025 |
| `10.1145/3437992.3439916` | 200 | 200 | **VERIFIED** Lutsig CPP 2021 |
| `10.1145/3849806` | 200 | 200 | **VERIFIED** K-CIRCT FAC 2026 |
| `10.1007/3-642-60858-2_26` | 404 | 404 | 直接解決失敗のため表から除外（検索結果ヒットのみ） |
| `10.1007/3-540-44798-9_3` | 404 | 404 | 同上、表から除外 |

### 2.4 ローカル重複チェック

```text
python3 scripts/mine_map.py check "AssertALL bridge theorem SVA model checking scoped four-state LatencyRefines" --external
Verdict: SIMILAR_EXISTS (exit 12)
```

再利用候補として `core_circuit`, `spec_xfree_refinement`, `spec_xoptimism_check`, `spec_x_sticky_latency`, `spec_x_reset_sticky`, `spec_x_sram_collision`, `spec_x_sram_uninit`, `spec_x_power_retention`, `spec_x_bus_arbiter`, `spec_x_dft_scan`, `spec_x_clock_gate`, `spec_x_reset_sync`, `spec_scoped_latency_refines`, `spec_scoped_sram_exclusive`, `spec_scoped_power_retained`, `spec_yosys_netlist_xshadow`, `spec_prim_fifo_d2_xshadow`, `spec_prim_arbiter_ppc_xshadow` などが列挙された。`ALREADY_MINED` / `IN_PROGRESS` ではないが、再利用可能な基盤が揃っており、新しい候補の中心命題が残らないことを裏付ける。

---

## 3. 先行研究表（live 照合済み）

| 先行研究 | 裏取り | 既出の内容 | 候補1に対する意味 |
| --- | --- | --- | --- |
| **AssertALL** `2612.32439`（Zeng / Swanson, 2026-12-19, DVCon U.S. 2027） | arXiv abs + 既存 #141 G0（OpenAlex `W7253982760`, OpenAlex DOI 200、Crossref 404 DataCite） | LLM が Lean で functional spec・design-faithful model・refinement proof。design-independent generator が出す per-clock SVA を商用モデルチェッカで証明。Lean bridge theorem が「全 SVA が成り立てば RTL port behavior は spec に許される」を合成。14-module tensor engine、hand 482 vs generated 182 assertions、FTA 91.8% vs 89.3%、bridge 128 obligations（63 proven/19 by construction/46 bounded/0 failed）。2-state、functional spec、X/Z なし、公開 Lean 定理文／artifact なしと言及なし。 | bridge 定理の一般形（局所 SVA → 仕様 refin．）は既に AssertALL の主張。#141 で既に prior-art record 済み。4-state/scoped への一般化は kill 条件「2-state AssertALL の一般化」。 |
| **Compositional Verification using Model Checking and Theorem Proving** — Marmsoler 2020 | Crossref 200 / OpenAlex 200 (`10.1007/978-3-030-62136-0_16`) | モデル検査と定理証明の合成による compositional verification の方法論。 | 「局所 MC 結果を TP で合成」という発想自体が古典。 |
| **Divider Circuit Verification with Model Checking and Theorem Proving** — Kaivola–Aagaard 2000 | Crossref 200 / OpenAlex 200 (`10.1007/3-540-44659-1_21`) | 除算回路をモデル検査と定理証明を併用して検証。 | ハードウェアでの MC＋TP 統合は 2000 年代から既出。 |
| **Integrated Formal Verification: Using Model Checking with Automated Abstraction, Invariant Generation, and Theorem Proving** — Rushby 1999 | Crossref 200 / OpenAlex 200 (`10.1007/3-540-48234-2_1`) | 抽象化・不変条件生成・定理証明を統合した形式検証。 | 「局所検査から全体保証を合成」の一般枠組みが既出。 |
| **The HOL-Voss system** — Joyce–Seger 1994 | Crossref 200 / OpenAlex 200 (`10.1007/3-540-57826-9_135`) | 汎用定理証明器内部でモデル検査を実行。 | MC 結果を TP 内へ取り込む設計は古典。 |
| **Refinement and Theorem Proving** — Manolios 2006 | Crossref 200 / OpenAlex 200 (`10.1007/11757283_7`) | refinement 関係と定理証明の接続。 | MC/TP を refinement へ接続する一般論は既出。 |
| **Integrating Model Checking and Theorem Proving in a Reflective Functional Language** — Melham 2004 | Crossref 200 / OpenAlex 200 (`10.1007/978-3-540-24756-2_3`) | 反映的関数型言語で MC と TP を統合。 | 同じく既出。 |
| **Scalable SoC trust verification using integrated theorem proving and model checking** — Guo et al. HST 2016 | Crossref 200 / OpenAlex 200 (`10.1109/hst.2016.7495569`) | SoC の trust verification で TP と MC を統合。 | 産業向けハードウェアでの統合例も既出。 |
| **Certifying Hardware Model Checking Results** — Yu–Biere–Heljanko 2019 | Crossref 200 / OpenAlex 200 (`10.1007/978-3-030-32409-4_32`) | ハードウェア MC の結果を独立チェック可能な証明書で検証。 | MC 結果を機械的に信頼できる形へ変換するテーマは既出。 |
| **Progress in Certifying Hardware Model Checking Results** — Yu–Biere–Heljanko 2021 | Crossref 200 / OpenAlex 200 (`10.1007/978-3-030-81688-9_17`) | 証明書ベース MC の進展・比較。 | 同上。 |
| **Stratified Certification for k-Induction** — Yu–Froleyks–Biere–Heljanko 2022 | OpenAlex 200 (`10.34727/2022/isbn.978-3-85448-053-2_11`; Crossref 404) | k-induction の層別証明書。 | 有界/帰納 MC 証明書の検証は既出。 |
| **Certifying Phase Abstraction** — Froleyks et al. 2024 | Crossref 200 / OpenAlex 200 (`10.1007/978-3-031-63498-7_17`) | phase abstraction の証明書。 | 抽象化を含む MC 証明書も既出。 |
| **Certifying Constraints in Hardware Model Checking** — Froleyks et al. 2026 | Crossref 200 / OpenAlex 200 (`10.1007/978-3-032-26204-2_9`) | 制約付きハードウェア MC の証明書。 | 2026 年時点で証明書化が進行中。 |
| **Certifying proofs for SAT-based model checking** — Griggio–Roveri–Tonetta 2021 | Crossref 200 / OpenAlex 200 (`10.1007/s10703-021-00369-1`) | SAT ベース MC の証明書検証。 | SAT 証明書（LRAT 等）と MC の接続は既出。SilicaMine の `BVDecideBridge` と同系統。 |
| **Certificate-Aware Property-Directed Reachability (CAPDR)** `2605.16472` — Ferdowsi–Kovacs 2026 | arXiv abs 200（v2 2026-07-30） | PDR/IC3 の証明書サイズ・checker 時間・再現性。rank は TCB 外、独立 checker 接受を必須化。 | 「MC 出力を証明書として扱い Lean 外で独立検査」は既出。 |
| **How Much Can You Trust a Lean 4 Hardware Proof?** `2612.19369` — Mahmud 2026 | arXiv abs 200（2026-12-11） | Lean 4 HW proof の trust boundary を 14,294 定理で監査。kernel-only 86.6%、native evaluation 依存、生成 assertion の admitted 例など。Lean 内での SAT/algebraic 証明書検査コストを実測。 | Lean 4 hardware proof の信頼境界監査・証明書検査費用まで既出。候補1が「Lean 内で MC 証明書を検証」へ逃げても新規性は弱い。 |
| **The Essence of Verilog** — Chen et al. OOPSLA 2023 / **The Simulation Semantics of Synthesisable Verilog** — Lööw PACMPL 2025 / **Revamping Verilog Semantics for Foundational Verification** — Choi–Kim–Kang PACMPL 2025 | Crossref 200 / OpenAlex 200 (`10.1145/3622805`, `10.1145/3720484`, `10.1145/3763084`) | 4-state / 2-state Verilog の実行・シミュレーション意味論と基礎的形式化。 | 4-state semantics の一般研究は既出。SilicaMine の FourState/X ライブラリも既存（#14/#53/#73/#85/#87/#89/#90/#95/#96/#99/#100）。 |
| **Lutsig** CPP 2021 / **K-CIRCT** FAC 2026 | Crossref 200 / OpenAlex 200 (`10.1145/3437992.3439916`, `10.1145/3849806`) | 検証済み Verilog コンパイラ／CIRCT の層状・合成可能意味論。 | 複数モジュール・合成意味論の一般論も既出。 |
| **Rtl2lean** `2607.16855` / **CircuitProver** `2607.27259` / **LeanHardware** `2612.05355` / **Axilicon** `2612.18767` / **QiMeng-TheoremV** `2611.36857` | arXiv abs 200 + OpenAlex 200（DOI は Crossref 404 DataCite、arXiv abs/OpenAlex で VERIFIED） | RTL→Lean 変換、階層定理生成、prove ライブラリ、Yosys netlist→Lean 多階層検証、LLM エージェント。 | RTL/Lean リンクの一般基盤は既に複数。候補1が新規主張できるのは「その先の SVA→LatencyRefines 接続」だけで、上記 wrapper 性で潰れる。 |
| **既存 SilicaMine 資産** | ローカル `SilicaMine/`（凍結済み） | `LatencyRefines`, `ScopedLatencyRefines`, `FourState`/`alpha`/`XFree`, `xTopObs`, X sticky 境界群、Yosys link 群、`ClosureSoundness`, `BVDecideBridge`, #50 pono 再証明ループ。 | 候補1の部品はすべて既存。新しい状態・不変条件・反例が残らない。 |

---

## 4. 残存ギャップの厳密な検討（falsifier の適用）

### 4.1 形式化しようとした場合の形

最小の「bridge theorem」は次のようなものになる。

```lean
theorem local_checks_to_scoped
    {S I O : Type} (P : (Nat → I) → Prop) (obs : O → ℝ)
    (ε : ℝ) (l : Nat) (C : SeqCircuit S I O) (F : StreamSpec I O)
    (h : ∀ (inp : Nat → I), P inp → ∀ t,
      |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε) :
    ScopedLatencyRefines P obs ε l C F := h
```

あるいは `h` を one-step 局所遷移関係（SVA 相当）にすると、証明は `ScopedLatencyRefines` の定義展開＋ `Nat` 帰納である。これは**定義ラッパー**であり、Lean の `exact h` に還元される。

外部モデルチェッカの「results」を前提にする形にしても、

```lean
(hMC : ∀ inp, P inp → SVA_semantics R inp = true)
(bridge : ∀ inp, P inp → SVA_semantics R inp = true → ...)
: ScopedLatencyRefines P obs ε l C F
```

の `hMC` は未証明のオラクル前提で、`bridge` の内容は結局 trace 帰納（既存 `Rtl`/`Yosys*` link の一般化）にすぎない。SVA 意味論の 4-state 版と証明書チェッカを Lean で実装しない限り、TCB を外部モデルチェッカへ移すだけで、候補の言葉「machine-checked bridge theorem」は条件文の提示にとどまる。

### 4.2 4-state X 側の非自明性

- 2-state モデルチェッカは X を扱わない。4-state 回路で X が観測経路に載る入力ストリームを `P` が許すなら、既存の `xTopObs` sticky gap 1（`xSticky_blocks_latencyRefines`, `resetSync_blocks_latencyRefines` 等）が直ちに反例になる。
- したがって 4-state で正の定理を出すには `P` に knownness／X-free 条項を入れる必要があるが、これは既存 `ScopedLatencyRefines` / `ResetSyncCleanProtocol` / `XFree` / `ScopedSramExclusive` 等で既に実証済み。既存クラス
  - 正例: `resetSync_scoped_clean_release_latencyRefines`
  - 条項 necessity: `resetSync_drops_*_counterexample`
  - X-optimism 証人: `rtlSkid_xfree_necessary`
  を新たに一般化しても、新しい障害物・反例・不変条件は残らない。
- 4-state SVA の意味論を新規定義してモデル検査証明書と組み合わせる場合、それは §3 の Verilog 4-state semantics と certified MC の交点であり、SilicaMine の既存 X ライブラリに対する新規性はない。さらに SVA 意味論／証明書チェッカの実装が主作業になり、`ScopedLatencyRefines` は単なる結論先になる。

### 4.3 Kill criteria（明文化）

- **K1（definitional wrapper）**: 候補の headline が `ScopedLatencyRefines` の定義展開、`latencyRefines_to_scopedLatencyRefines` / `scopedLatencyRefines_mono_*` の適用、または `Rtl`/`Yosys*` の one-step 帰納の 30 行以下の一般化に還元される → **KILL**。
- **K2（AssertALL 2-state 一般化）**: 定理文が AssertALL bridge の 2-state→4-state / `LatencyRefines` 置換だけで、SVA 意味論・証明書・生成器を新規に形式化しない（外部 MC 出力を仮定にする）→ **KILL**。
- **K3（既存 bridge の re-skin）**: 4-state の knownness／X-free スコープ／`xTopObs` gap 1／clause necessity が既存 `XFreeRefinement`・`XStickyLatency`・`Scoped*`・#50 pono 再証明ループの再インスタンス化に潰れる → **KILL**。
- **K4（TCB 逸脱）**: `native_decide`／独自 axiom／未検査のモデルチェッカ出力を Lean の証明済み結論へ持ち込む、または SVA/generator/MC の正しさを無条件に主張する → **STUCK/KILL**。

本調査では K1〜K3 がすでに発火している。K4 は「非ラッパー化」の唯一の逃げ道だが、それは certified MC の別テーマであり、候補1のスコープ外かつ §3 で飽和を確認した。

---

## 5. 結論と推奨アクション

1. **候補1は KILL**。新規マイニングなし、`contract.json` / `blueprint.md` / `Skeleton.lean` 不要。Stage 3 に進めない。
2. 記録は本ファイルと `docs/novelty_ledger.md` の追記に残す。既存 `#141` の AssertALL prior-art record を変更・弱化しない。
3. 候補2（#46 OpenTitan sync FIFO external RTL link の複数モジュール・外部ブロック一般化）の G0 可行性評価へ切り替える（別ファイル: `research/tasks/opentitan-multimodule-link/G0_novelty.md`）。
4. 将来もし certified MC を扱うなら、それは新しい Stage 0 テーマ（4-state SVA 意味論＋証明書チェッカ＋定量 refinement の接続）として別途 G0 を要求する。候補1の延長として自動的に Stage 1 へ進めない。

---

## 6. 非主張

- 本メモは新規性を主張しない。
- SVA の意味論、モデルチェッカ、生成器、Lean 定理文の実体について、公開されていない AssertALL の内部実装を推測しない。
- live API 検索の 0 hit は bounded negative evidence であり、「存在しない」の証明ではない。本 KILL は 0 hit ではなく、既存の明示的主張（AssertALL の bridge、既存 SilicaMine ライブラリ、既存 certified MC 研究）との重なりと wrapper 性による。
- Lean ファイル・凍結定義・論文・registry は変更しない。
