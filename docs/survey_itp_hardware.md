# ITP によるハードウェア検証の現状調査 — Lean 4 / Coq・Rocq / Isabelle/HOL / ACL2

**対象プロジェクト:** SilicaMine（`/home/yamamoto/SilicaMine`, commit `732d4fb0ba34bcf00e92557593c3e25fae382743`）
**調査日:** 2026-11-28
**目的:** SilicaMine の現在のターゲット（`mine_registry.json`, `README.md`）を、既存の ITP ハードウェア検証エコシステムと比較し、(a) 教科書的・既解決の部分、(b) Lean 4 で genuinely underserved な部分、(c) 次に作るべきもの、を明確にする。

> **検証規約（重要）**
> 本稿の論文・リポジトリの書誌情報は、記憶ではなく **2026-11-28 に実行したライブ API クエリ** で確認した。主に OpenAlex（`api.openalex.org`）、arXiv API（`export.arxiv.org/api/query`）、GitHub REST API（`api.github.com`）、`raw.githubusercontent.com`、`git ls-remote`、DOI 解決、各プロジェクトの公式ページを用いた。DBLP は Anubis の bot チャレンジで API が取得できなかったため使用していない。Crossref はレート制限（HTTP 429）が発生したため、書誌の主ソースは OpenAlex と DOI/arXiv メタデータとした。
> 各項目には DOI / arXiv ID / GitHub URL と、確認できた範囲の会場・年・著者を付した。リポジトリは commit hash を付した。確認できなかったものは「未確認」と明記するか、参考文献から除外した（§9）。

---

## 1. エグゼクティブ・サマリ

1. **Lean 4 のビットベクトル自動化は `bv_decide` で実用段階にある。** 検証済み bit-blasting + CaDiCaL の LRAT 証明検査という構成で、OOPSLA 2025 の論文が存在する [P1]。ただしこれは **固定幅** のゴールに対する決定手続きであり、`∀ W : Nat` の構造帰納や、無界サイクルのプロトコル不変条件を直接解くものではない。
2. **Lean 4 の `BitVec` ライブラリは「強いが条件付き」である。** Lean 4 core の `Init/Data/BitVec/Lemmas.lean` には 703 個の theorem/lemma 宣言があるが、`toNat_add_of_lt` のようにオーバーフローしない仮定が必要なものが多い。Mathlib の `Mathlib/Data/BitVec.lean` は 6 個の theorem/lemma と代数インスタンスのみで、「これ以上拡張せず Lean 側へ PR するか downstream に置け」と明記している [R1][R2]。
3. **Lean 4 の `Float` は core に「論理モデル」はあるが「丸め定理」はほぼない。** `Init/Data/Float/Model/Float.lean` は 44 個の def を持つが theorem/lemma は 0 個である [R1]。IEEE 754 の丸め・誤差を Lean 4 で扱うには FloatLib [R6]、fp-lean [R7]、Bouyant [R8] などの外部ライブラリに依存する必要がある。
4. **Coq/Rocq 側は、Kami [P6][R13]、Kôika [P7][R14]、Silver Oak/Cava [R15][D2]、Flocq [P8][R16] により、ハードウェア記述・データパス・浮動小数点の各層が厚い。** ACL2 は Russinoff による AMD Athlon の浮動小数点加算器の RTL 検証 [P9][P10][P11][P12] に代表される、産業規模の算術/FP 検証の蓄積がある。
5. **バス・プロトコルの形式的検証は「既知」だが、Lean 4 の再利用可能なライブラリとしてはほぼ空である。** AXI4/AXI4-Lite には SVA ベースの eXpect [P14][R20] があり、TileLink には Murphi によるコヒーレンスのモデル検査 [P15] や Rocket Chip 実装 [R21] がある。一方、Lean 4 で AXI4-Lite/TileLink を無界時間で検証する公開ライブラリは、本調査の範囲では見つからなかった。
6. **SilicaMine の差別化点は「∀ W / ∀ t の構造的・時間的帰納を、SAT の状態空間爆発なしに回す」点にある。** ただし、加算器・FIFO・アービタの数学自体は教科書的であり、新規性（novelty）は「Lean 4 での再利用可能なライブラリ化」と「無界時間のプロトコル合成」に置くべきである。現時点で `arith_multiplier` と `proto_tilelink_ul` は **レジストリ上のみでソース未実装** であり、実装済みターゲットと混同してはならない（§4）。

---

## 2. Lean 4 ハードウェア検証エコシステム

### 2.1 `bv_decide` — 検証済み bit-blasting と CaDiCaL/LRAT

- **論文:** *Interactive Bitvector Reasoning using Verified Bit-Blasting* [P1]
  - 著者: Henrik Böving, Siddharth Bhat, Luisa Cicolini, Alex C. Keizer, Léon Frenot, Abdalrhman Mohamed, Léo Stefanesco, Harun Khan, Joshua Clune, Clark Barrett, Tobias Grosser
  - 会場: PACMPL 9 (OOPSLA2), 2025, pp. 3259–3285
  - DOI: <https://doi.org/10.1145/3763167>
  - 検証: OpenAlex `https://api.openalex.org/works/https://doi.org/10.1145/3763167` で title/著者/巻号/ページを確認（2026-11-28）。
- **実装:** Lean 4 core の `src/Std/Tactic/BVDecide/` [R1]。ソース冒頭は Author: Henrik Böving。`bv_decide` の elaborator は `src/Lean/Elab/Tactic/BVDecide.lean` にあり、コメントで次のフローを明示している:
  1. 式を AIG に bit-blast する（「Use a verified bitblasting algorithm」）。
  2. CaDiCaL で CNF の UNSAT を証明し、LRAT proof を得る（「Run CaDiCal on the CNF to obtain an LRAT proof」）。
  3. Lean 側で LRAT を検査する（`Std.Tactic.BVDecide.LRAT` を import）。
- **周辺:** LeanSAT [R3] は「verified SAT reasoning のための interface/foundation」として公開されているが、GitHub API 上は **archived=True**（最終 push 2024-08-29）。現在の `bv_decide` 実装は `Std.Internal.Sat` / AIG / LRAT モジュールを直接用いている（ソースで確認）。CaDiCaL 本体は [R4]。
- **強み:** 固定幅の BitVec ゴール（例: 8/16/32/64 bit の乗算器の局所性質、FP 演算のビットレベル一致）を、人手の case split なしで落とせる。LRAT 検査を含むため、SAT ソルバの正しさを丸ごと信頼する構成ではない。
- **限界:** (a) 幅 `W` が変数のままの `∀ W` は対象外。(b) 回路の無界時間性質（`∀ t`）は対象外。(c) 幅に対して指数関数的。(d) 加算・乗算のオーバーフローなど、`toNat` の側条件は別途 `omega` 等で解く必要がある。
- **SilicaMine への示唆:** `∀ W` の構造証明の **葉** に `bv_decide` を挿すのは合理的。ただし「bv_decide があるから SilicaMine は不要」ではなく、bv_decide が苦手な「幅汎用の帰納」と「時間汎用の不変条件」に SilicaMine の価値がある。

### 2.2 `lean-mlir` / SSA — コンパイラ IR の検証基盤

- **論文:** *Verifying Peephole Rewriting In SSA Compiler IRs* [P2]
  - 著者: Siddharth Bhat, Alex Keizer, Chris Hughes, Andrés Goens, Tobias Grosser
  - 会場: ITP 2024, LIPIcs vol. 309, 9:1–9:20
  - DOI: <https://doi.org/10.4230/LIPIcs.ITP.2024.9>
  - arXiv: <https://arxiv.org/abs/2407.03685>
  - 検証: arXiv API `id_list=2407.03685` と OpenAlex title search の両方で確認。
- **リポジトリ:** `opencompl/lean-mlir` [R5]（285★、commit `b8c4a771319a`）。README は「Theory of static single assignment developed in the Lean proof assistant」「Publication: Verifying Peephole Rewriting In SSA Compiler IRs」と明記。主要定理 `denote_rewritePeepholeAt`、`#print axioms` による sorry 防止をうたう。
- **SilicaMine との関係:** 直接の RTL 検証ではないが、SSA/IR の意味論・書換え保存性を Lean 4 で扱う成熟した前例。SilicaMine の「RTL → Lean モデル」変換を、単なる手書き対応ではなく **refinement/translation validation** として設計する際の参考になる。Lean 4 の `BitVec`/`Nat` 混在証明のスタイルも参考になる。

### 2.3 Lean 4 の HDL / RTL / 回路検証リポジトリ

GitHub Search API（`q=lean4 hdl`, `lean hardware description language`, `lean4 rtl`, `lean circuit verification`, `lean systemverilog`, `lean hardware verification` 等）を 2026-11-28 に実行し、得られた候補を個別に `GET /repos/{owner}/{repo}` と README で確認した。★ 数は同日時点のスナップショットであり、正しさの証拠ではない。

| リポジトリ | 内容（README/API で確認） | 成熟度の目安 | SilicaMine との関係 |
|---|---|---|---|
| `Verilean/sparkle` [R9] | 「Write hardware in Lean 4. Prove it correct. Generate Verilog.」型安全な HDL コンパイラ。Clash に着想。 | 190★、最終 push 2026-11-28、Apache-2.0。活発。 | 設計言語 + 証明 + Verilog 生成。プロトコル/バスの再利用ライブラリは確認できない。 |
| `alok/koika-lean4` [R10] | Kôika の Lean 4 ポート。rule-based HDL、Verilog backend。 | 2★、最終 push 2026-01-02、Apache-2.0。初期段階。 | Coq の Kôika を Lean 4 へ移植する試み。SilicaMine の「Lean 4 で HDL 意味論を持つ」方向と近い。 |
| `muzafferkal/circuitprover-sv` [R11] | CircuitProver [P3] の再実装。パラメータ化 SystemVerilog を Lean 4 モデルへ翻訳し、LLM agent が spec/proof を生成。Verilator との小幅全探索 co-sim、`#print axioms` 検査。 | 3★、最終 push 2026-09-05。研究プロトタイプ。 | SilicaMine の `Spec` 鉱脈（RTL correspondence）と直接競合/補完。 |
| `thomasnormal/proglib` [R12] | Python/C++/Rust/SystemVerilog の deep embedding を Lean 4 で提供。SystemVerilog の参照意味論と differential testing。 | 12★、活発。 | RTL そのものの「全パラメータ証明」ではなく、プログラム意味論の基盤。SilicaMine の RTL マッピングに部品的に再利用可能。 |
| `opencompl/lean-mlir` [R5] | SSA/MLIR の理論と peephole 書換えの保存性。 | 285★、活発。 | ハードウェアではないが、IR 変換の検証手法として参考。 |

**論文のみで公開リポジトリを確認できなかったもの:**

- **CKTLEAN / CktFormalizer** [P5]: 自然言語から回路表現への autoformalization。arXiv 2605.07782（2026-05-08, v4 2026-10-04）。「a typed hardware infrastructure embedded in Lean」で、SystemVerilog へのコンパイルと対話的型検査/証明フィードバックをうたう。GitHub Search `cktlean` は 0 件で、本調査では公開 repo を確認できなかった。
- **Rtl2lean** [P4]: SystemVerilog RTL を実行可能な Lean 4 モデルへ自動翻訳し、階層的な定理生成と lemma 再利用を行う。arXiv 2607.16855（2026-07-18）。公開 repo は本調査では確認できなかった。
- **CircuitProver** [P3]: Chisel/Scala フロントエンドの agentic Lean 4 証明。arXiv 2607.27259（2026-07-29）。上記 `circuitprover-sv` はその SystemVerilog 版の再実装。

> **評価:** Lean 4 の HDL/RTL エコシステムは 2025–2026 に急速に立ち上がっているが、**「無界時間のプロトコル不変条件を、任意幅・任意ポート数で再利用できるライブラリ」** はまだ見当たらない。Sparkle は設計言語、CircuitProver/Rtl2lean は autoformalization、proglib はプログラム意味論であり、SilicaMine の FIFO/アービタ/AXI の証明ライブラリとは層が違う。

### 2.4 Lean 4 core / Mathlib が `BitVec` と `Float` について既に証明していること

#### `BitVec`

- **Lean 4 core** [R1] の `src/Init/Data/BitVec/Lemmas.lean`（master commit `1a4a23a0ad26`, 2026-11-28）には、正規表現カウントで **703 個の `theorem`/`lemma` 宣言**がある。代表例:
  - `toNat_add_of_lt`, `toNat_add_of_not_uaddOverflow`
  - `toNat_mul_of_lt`, `toNat_mul_of_not_umulOverflow`, `toNat_mul_toNat_lt`
  - `toNat_sub_of_le`, `toNat_sub_of_lt`
  - `getLsbD` 系 52 件、`setWidth` 系 45 件、`signExtend` 系 18 件、`extractLsb` 系 42 件、`concat` 系 23 件
- **条件付きであることの例:** `toNat_add_of_lt` は `x.toNat + y.toNat < 2^w` を仮定し、`toNat_mul_of_lt` は `x.toNat * y.toNat < 2^w` を仮定する。つまり core は「オーバーフローしないときの `toNat` 準同型」を提供するが、**任意の `x, y` に対する環としての仕様は Mathlib の `CommRing` インスタンス側**で担う。
- **Mathlib** [R2] の `Mathlib/Data/BitVec.lean`（commit `4e3e35e17767`）は 6 個の theorem/lemma と `CommSemiring`/`CommRing` インスタンスを提供し、`BitVec m ≃+* Fin (2^m)` を示す。ファイル冒頭のコメント:
  > "Please do not extend this file further: material about BitVec needed in downstream projects can either be PR'd to Lean, or kept downstream if it also relies on Mathlib."
- **含意:** SilicaMine の `BitVecExt.lean`（`lsb`, `tail`, `snocLsb` と 8 個の定理）は、core の `getLsbD`/`setWidth` と部分的に重複する。**「core にない補題だけを薄く追加し、upstream 可能な形に整える」** 方が長期的に強い。特に `toNat` の条件付き補題と、`Fin`/`ZMod` を経由する代数補題の使い分けを設計すべきである。

#### `Float`

- Lean 4 core [R1] の `src/Init/Data/Float/Model/Float.lean` は **44 個の `def`**（`Float.Model`, `unpack`, `pack`, `add`, `sub`, `mul`, `div`, `sqrt`, `fma`, `round` 相当の構成要素など）を持つが、**`theorem`/`lemma` は 0 個**である（2026-11-28 のソースを正規表現カウント）。
- `src/Init/Data/Float/Float.lean` は `Float` を `Float.Model` の wrapper として定義し、各演算が C の演算にコンパイルされること、論理モデルを持つことをコメントで説明する。しかし **丸め誤差・単調性・IEEE 754 適合性の定理は core にはない**。
- Mathlib 側も、本調査で確認した `Mathlib/Data/Float*.lean` の候補パスには該当ファイルが見つからなかった（`Mathlib/Data/BitVec.lean` は存在）。したがって「Lean 4 標準 + Mathlib だけで Float の誤差証明ができる」状態ではない。
- **含意:** SilicaMine の `Approx/FP8.lean` は、bit-level の `fp8ToReal` を独自に定義して `ℝ` の誤差を証明している。これは core の `Float` とは別系統であり、**IEEE 754 準拠を主張するものではない**（後述の NaN surrogate の注意点も参照）。FP8 の誤差証明を IEEE 意味論と接続するには FloatLib [R6] などとの連携が必要。

### 2.5 Lean 4 の浮動小数点ライブラリ

| リポジトリ | 確認した内容 | 注意点 |
|---|---|---|
| `lean-dojo/FloatLib` [R6] | IEEE 754 binary/decimal、posits、ML 向け低精度フォーマット、`float_decide`、`roundoff`、`interval`。README は「verified numerical computation」「rounding theory」をうたう。89★、MIT、commit `7835e85cafd3`。 | FP8 E4M3 そのものの定理があるかは README からは断定できない。「low-precision formats for machine learning」という記述まで確認。 |
| `opencompl/fp-lean` [R7] | IEEE 754 の bit-blasting ライブラリ。`bv_decide` を用いた例（`mul_one_is_id`）を README に掲載。symfpu/FloatX との bit-for-bit 比較 CI。30★、Apache-2.0、commit `bf6fa4c4e981`。 | README の TODO に「Finish proofs for everything」「Remove Canonical_all axiom」とあり、**研究プロトタイプ**。無条件に基盤として信頼すべきではない。 |
| `alok/Bouyant` [R8] | Flocq の Lean 4 ポート。1★、Apache-2.0、commit `a106f3c0b87a`。 | 初期段階。Flocq の全定理を移植したとは主張できない。 |

> **評価:** Lean 4 の FP は「core はモデルだけ、外部ライブラリが発展途上」である。Flocq [P8] や ACL2/Russinoff [P9]–[P12] が Coq/ACL2 で築いた厚みと比較すると、Lean 4 はまだ薄い。SilicaMine が FP8 の **量子化誤差** に絞るのは戦略的に正しいが、IEEE 754 の丸め一般を再証明するのは避けるべきである。

---

## 3. Coq/Rocq、Isabelle/HOL、ACL2 のハードウェア検証

### 3.1 Coq/Rocq

Coq と **Rocq Prover** [R22]（`rocq-prover/rocq`, 5682★）を同一系統として扱う。本節では従来名の Coq を用いる。

#### Kami

- **論文:** *Kami: a platform for high-level parametric hardware specification and its modular verification* [P6]
  - 著者: Joonwon Choi, Muralidaran Vijayaraghavan, Benjamin Sherman, Adam J. Chlipala, Arvind
  - 会場: PACMPL 1 (ICFP), 2017
  - DOI: <https://doi.org/10.1145/3110268>
  - 検証: OpenAlex title search で確認。
- **リポジトリ:** `mit-plv/kami` [R13]（176★、MIT、commit `9217329eb4e1`）。README は Bluespec への抽出、Coq 8.14.1、OCaml、Bluespec 2014.07.A 等の依存を明記。
- **位置付け:** Bluespec 風の rule-based ハードウェアを Coq の EDSL で記述し、モジュール単位で検証する。プロセッサ/制御向けの高水準記述と modular verification が主眼。SilicaMine の「任意幅のデータパスを `BitVec` で直接扱う」スタイルとは層が異なる。

#### Kôika

- **論文:** *The essence of Bluespec: a core language for rule-based hardware design* [P7]
  - 著者: Thomas Bourgeat, Clément Pit-Claudel, Adam J. Chlipala, Arvind
  - 会場: PLDI 2020
  - DOI: <https://doi.org/10.1145/3385412.3385965>
  - 検証: OpenAlex search で確認。タイトルが Kôika の論文であり、リポジトリ説明も「A core language for rule-based hardware design」。
- **リポジトリ:** `mit-plv/koika` [R14]（193★、commit `8921e30434d9`）。
- **Lean 4 への影響:** `alok/koika-lean4` [R10] が Lean 4 ポートを試みている。SilicaMine が Kôika 的な rule-based 意味論を取り込む場合、このポートは比較対象になる。

#### Silver Oak / Cava

- **公式ページ:** <https://project-oak.github.io/silveroak/> [D2]。Google Research のプロジェクトで、「unifies specification, implementation and formal verification in a single system, specifically the Coq interactive theorem prover」「The EDSL we are developing for this task is called Cava (Coq + Lava)」と明記。OpenTitan の AES crypto-accelerator などの peripherals を対象に、ゲート/レジスタ/ワイヤの低レベル構造回路を Lava 風 combinator で記述する。
- **リポジトリ:** `project-oak/silveroak` [R15]（133★、Apache-2.0、**archived=True**, 最終 push 2022-05-19）。`cava/README.md` は「Cava: Lava-style circuits in Coq」「extraction into VHDL or SystemVerilog」と明記。
- **論文について:** OpenAlex/Crossref の title search では Silver Oak/Cava 自体の査読論文を確認できなかった。**「論文がある」とは主張せず**、公式ページとリポジトリを一次資料として扱う。
- **位置付け:** データパス/暗号回路の記述と検証、SystemVerilog/VHDL 抽出の前例。無界時間のバスプロトコル証明ライブラリではない。

#### Flocq

- **論文:** *Flocq: A Unified Library for Proving Floating-Point Algorithms in Coq* [P8]
  - 著者: Sylvie Boldo, Guillaume Melquiond
  - 会場: IEEE Symposium on Computer Arithmetic (ARITH), 2011
  - DOI: <https://doi.org/10.1109/ARITH.2011.40>
  - 検証: OpenAlex title search で確認。
- **リポジトリ:** GitLab `https://gitlab.inria.fr/flocq/flocq` [R16]（commit `52eb627b7f98ebc17f9d66427b2b40a78538079b` を `git ls-remote` で確認）。
- **位置付け:** IEEE 754 の丸めモードと誤差を Coq で扱う基盤。SilicaMine の `Approx` 鉱脈が本気で IEEE FP を扱うなら、Flocq の定理構成（丸めモードと誤差評価）を参照すべき。ただし Coq→Lean の移植は Bouyant [R8] が初期段階。

### 3.2 ACL2 — Russinoff による算術/FP RTL 検証

- **システム:** `acl2/acl2` [R18]（460★、commit `b72f41537145`）。
- **AMD Athlon FPU:** *A Case Study in Formal Verification of Register-Transfer Logic with ACL2: The Floating Point Adder of the AMD Athlon Processor* [P9]
  - 著者: David M. Russinoff
  - 年: 2000（LNCS）
  - DOI: <https://doi.org/10.1007/3-540-40922-x_3>
  - 検証: OpenAlex work API。 affiliation は `Advanced Micro Devices, Inc., Austin` を確認。**Centaur という帰属は本稿では主張しない**（未確認のため）。
- **RTL multiplier:** *RTL Verification: A Floating-Point Multiplier* [P10]
  - 著者: David M. Russinoff, Arthur David Flatau
  - 年: 2000
  - DOI: <https://doi.org/10.1007/978-1-4757-3188-0_13>
- **Verilog → C++ → ACL2:** *Formal Verification of Arithmetic RTL: Translating Verilog to C++ to ACL2* [P11]
  - 著者: David M. Russinoff
  - 会場: EPTCS 327, 2020
  - DOI: <https://doi.org/10.4204/EPTCS.327.1>
- **書籍:** *Formal Verification of Floating-Point Hardware Design: A Mathematical Approach* [P12]
  - 著者: David M. Russinoff
  - 出版社/年: Springer, 2022
  - DOI: <https://doi.org/10.1007/978-3-030-87181-9>
- **位置付け:** 産業規模の FP/RTL 検証の代表例。固定幅・固定フォーマットの算術を、ACL2 の実行可能モデルと rewrite で押し切る。SilicaMine の「任意幅・任意サイクル」とは方向が違うが、**FP 演算のビットレベル仕様をどう書くか** の教科書として重要。

### 3.3 Isabelle/HOL

- **Word ライブラリ:** Isabelle/HOL の `HOL-Library/Word` [D1]。
  - 公式ページ: <https://isabelle.in.tum.de/library/HOL/HOL-Library/Word.html>
  - ページ上で Author: **Jeremy Dawson and Gerwin Klein, NICTA** を確認。
  - 内容: `'a word` を `int / take_bit LENGTH('a)` の商として定義し、`comm_ring_1`、`semiring_bits`、`ring_bit_operations`、`enum`、`wellorder`、cast (`ucast`/`scast`)、`uint`/`sint`/`unat` などを提供。ハードウェア記述のビットベクトル基盤として厚い。
- **VHDL の実行可能形式モデル:** *An Executable Formal Model of the VHDL in Isabelle/HOL* [P16]
  - 著者: Wilayat Khan, Zhe Hou, David Sanan, Jamel Nebhen, Yang Liu, Alwen Tiu
  - arXiv: <https://arxiv.org/abs/2202.04192>（2022-02-08）
  - 検証: arXiv API `id_list=2202.04192` で確認。
- **位置付け:** Isabelle/HOL は Word によるビットベクトル推論と、VHDL の deep embedding を持つ。Coq の Kami/Cava ほど「ハードウェア検証フレームワーク」としての名前は前面に出ていないが、**ビットベクトル代数と HDL 意味論の基盤** は強い。SilicaMine が Isabelle から学ぶべきは、`Word` の代数ライブラリの網羅性と `transfer`/`lifting` の設計である。

### 3.4 Sail

- **論文:** *ISA semantics for ARMv8-A, RISC-V, and CHERI-MIPS* [P13]
  - 著者: Alasdair Armstrong, Thomas Bauereiß, B. K. Campbell, Alastair Reid, Kathryn E. Gray, Robert M. Norton ほか
  - 会場: PACMPL 3 (POPL), 2019
  - DOI: <https://doi.org/10.1145/3290384>
  - 検証: OpenAlex search で確認。
- **リポジトリ:** `rems-project/sail` [R17]（978★、commit `996bda46dbda`）。説明は「Sail architecture definition language」。
- **位置付け:** ISA の仕様記述言語。プロセッサの RTL と ISA 意味論の接続に使われる。SilicaMine が CPU パイプラインへ進む場合、Sail は「上位仕様」の供給源になる。ただし Sail 自体は回路検証フレームワークではない。

### 3.5 SymbiYosys / Formal VIP（AXI / TileLink）

- **SymbiYosys (SBY):** `YosysHQ/sby` [R19]（571★、commit `b21f778333ef`）。README は「SBY is a front-end driver program for Yosys-based formal hardware verification flows」と明記。チュートリアル [D4] では `smtbmc boolector` による `bmc`/`cover` の実行例があり、エンジン選択（Autotune）がドキュメント化されている。広範な SVA サポートには Tabby CAD Suite のライセンスが必要、と README が案内している（この点は Lean 4 側の「プロトコルを定理として書く」利点と対比される）。
- **AXI4/AXI4-Lite の SVA VIP:** *eXpect: On the Security Implications of Violations in AXI Implementations* [P14][R20]
  - 著者: Melisande Zonta-Roudes, Andres Meza, Nora Hinderling, Lucas Deutschmann, Francesco Restuccia, Ryan Kastner, Shweta Shinde
  - 会場: ICCAD 2024（OpenAlex の `raw_source_name` で確認）
  - DOI: <https://doi.org/10.1145/3676536.3676844>
  - リポジトリ: `axi-security/eXpect` [R20]（14★、commit `60b61a19cc3a`）。README は AXI4-Lite/AXI4 の subordinate/manager 向け SVA プロパティを提供し、**QuestaFormal** に埋め込んで使う、と明記。
- **TileLink:** Chipyard の TileLink/Diplomacy リファレンス [D3] は「TileLink is the cache coherence and memory protocol used by RocketChip and other Chipyard generators」と明記。実装は `chipsalliance/rocket-chip` [R21]（3916★、commit `052ab7b5bfc4`）。形式的検証の前例として、Murphi による TileLink コヒーレンスのモデル検査 [P15] がある（ICCD 2023, DOI `10.1109/ICCD58817.2023.00015`）。
- **ギャップ:** AXI/TileLink の「プロトコル性質」は SVA/モデル検査で広く解かれているが、**Lean 4 で、任意幅・任意 ID 数・無界時間の定理として再利用できる形** では整備されていない。SilicaMine の AXI4-Lite [D5] はこの空白の初期点になり得る。

---

## 4. SilicaMine の現状（ローカル・リポジトリの実測）

**参照:** `README.md`, `mine_registry.json`, `SilicaMine/**/*.lean`, `rtl/*.sv`, commit `732d4fb0ba34bcf00e92557593c3e25fae382743`。本調査では再ビルドは実行していない（証明の存在はソースと README に基づく）。

### 4.1 実装済みターゲット

| 鉱脈 | ターゲット | 主な定理（ソースで確認） | 証明スタイル |
|---|---|---|---|
| Core | `core_bitvec_ext` | `lsb_toNat`, `tail_toNat`, `snocLsb_toNat`, `snocLsb_lsb_tail`, `lsb_snocLsb`, `tail_snocLsb` など 8 件 | `BitVec.toNat` + `omega`、LSB/tail 分解 |
| Core | `core_circuit` | `SeqCircuit.run_zero`, `run_succ`, `invariant_holds` | 時間帰納（`Nat` induction） |
| Core | `core_tactics` | `bool_toNat_false/true/le_one` | `simp`/`decide`、`hw_simp` attribute |
| Arithmetic | `arith_full_adder` | `halfAdder_spec`, `fullAdder_spec`, `fullAdder_eq_fromHA`, `fullAdder_comm` | 1-bit case analysis |
| Arithmetic | `arith_rca` | `rca_toNat`, `rca_eq_add`, `rca_cout_iff`, `rca_comm` | `∀ W`, LSB/tail 帰納 |
| Arithmetic | `arith_prefix_adder` | `prefixOp_assoc`, `prefixAdder_eq_rca`, `prefixAdder_toNat`, `prefixAdder_eq_add` | `∀ W`, generate/propagate monoid |
| Protocol | `proto_valid_ready` | `ValidReady` の仕様述語 | 定義 |
| Protocol | `proto_skid_buffer` | `skid_inv_holds`, `skid_reset_safe`, `skid_output_stable`, `skid_data_integrity`, `skid_bounded_occupancy`, `skid_zero_bubble_streaming` | `∀ t`, `∀ α`、trace 代数 |
| Protocol | `proto_sync_fifo` | `fifo_inv_holds`, `fifo_data_integrity`, `fifo_output_stable`, `fifo_bounded_occupancy`, `fifo_outValid_iff` | `∀ N`, `∀ t`, list モデル |
| Protocol | `proto_rr_arbiter` | `arbiter_onehot0`, `arbiter_work_conserving`, `arbiter_starvation_free`, `grantShape_holds` | `∀ N`, `∀ t`, round-robin pointer |
| Protocol | `proto_axi4_lite` | `axi_slave_inv_holds`, `axi_slave_b_stable`, `axi_slave_r_stable`, `axi_slave_no_spurious_b/r`, `axi_slave_b_liveness`, `axi_slave_r_liveness`, `axi_slave_write_then_read` | `∀ AddrW DataW`, `∀ t`、5 チャネル状態機械 |
| Approx | `approx_uniform_quant` | `uniform_quant_error_bound`, `quantizeSigned_error_bound`, `quant_dot_product_error_bound` | `ℝ`, Mathlib (`linarith` etc.) |
| Approx | `approx_fp8` | `fp8_neg_real`, `fp8_e4m3_round_error_bound` | `ℝ`, bit-level E4M3 モデル |
| Approx | `approx_mul` | `approxMulNat_error` ほか | `∀ W K`, Nat の誤差評価 |

### 4.2 レジストリ上のみ（ソース未実装）

`mine_registry.json` には次の 2 ターゲットがあるが、**対応する `.lean` ファイルが存在しない**（`find SilicaMine -name '*.lean'` で確認）:

- `arith_multiplier` → `SilicaMine/Arithmetic/Multiplier.lean` は未作成。
- `proto_tilelink_ul` → `SilicaMine/Protocol/TileLinkUL.lean` は未作成。

したがって、本稿の比較表では **「実装済み」と「計画のみ」を分ける**。README の「Proven Targets」にもこの 2 つは含まれていない。

### 4.3 証明の範囲と注意点

- **AXI4-Lite のモデル** は `Axi4Lite.lean` の冒頭コメントの通り、5 チャネル（AW/W/B/AR/R）とパラメータ化レジスタファイル・スレーブであり、**単一 outstanding の範囲** が中心。フルの AXI4 の ID/outstanding/ordering/interleaving は対象外。`strb` は「per-bit strobe mask」という一般化で、バイト strobe そのものではない。
- **FP8** は `FP8.lean` のコメントで「All 256 patterns are given a total value; the E4M3 NaN pattern is therefore assigned a finite surrogate value」と明記されている。**IEEE 754 の NaN 伝播や例外フラグをモデル化したものではない**。`fp8_e4m3_round_error_bound` は正規 binade の丸め誤差に関するもので、IEEE 準拠を主張する定理ではない。
- **Trust base:** README は「`rca_toNat`-style proofs and the Approx modules use `Classical.choice` (via Mathlib/`omega`); no custom axioms and no `sorry`」と述べている。本調査では `scripts/verify.sh` を再実行していないため、**「現時点で sorry がない」ことはソース/README ベースの主張** として扱う。本稿では「no custom axioms / no sorry（プロジェクトの主張）」と注記する。
- **RTL 対応:** `docs/rtl_correspondence.md` は手動の信号/状態/遷移対応表であり、機械検証された refinement ではない。`Spec` 鉱脈の「RTL correspondence」は、Rtl2lean [P4] や CircuitProver [P3] のような自動化とはまだ距離がある。
- **外部証拠（2026-12-11 追加、arXiv:2612.15219 / Diffo, He・Zhao・Chen）:** 「Lean で検証済み」は元の RTL/ソフトウェアの正しさを意味しない。Diffo は 279 公開 Lean リポジトリ中 20 件（7.2%）しか原文と実行可能モデルを共通入力で走らせておらず、34 モデルで 148 件の誤り（モデル 138 / 元 10）を発見した。したがってカーネルが受け入れた定理は、それがモデルについての証明である限り、元設計についての命題ではない。**ただし Diffo は外部からの差分監査であり、カーネル検証済みの refinement 証明そのものではない**（本稿の one-step co-simulation / refinement 義務 [P3][P4] を置き換えるものではない）。SilicaMine の RTL リンクは機械検証された step/trace 等価を対象とするが、その $R \sqsubseteq S$ が元 RTL の正しさを意味するかは transcription / shim / 共有入力の検証という別問題として残る（§8 の参照数 39 には含めない外部証拠）。
- **外部証拠（2026-12-17 追加、arXiv:2612.18767 / Axilicon, Bhuvanesh S Kayarabettu）:** Yosys 0.33 の word-level RTL、LibreLane の sky130 gate、place-and-route 後の routed netlist を Lean 4 実行モデルへ変換し、cell ごとの固定規則（未定義値は free input、正確な規則のないセルは拒否）と generic refinement（Per-event / per-register cut）で RTL→gate→routed を連結する。各 clock / async reset を独立 event とし、crossing の capture を old/new bit mask の任意 mix（any resolve）として全 choice に量化する。ZipCPU dual-clock FIFO の 12 properties、AXI4-Lite crossbar（2,244 FF）の reset/falling-edge 2 properties、2×2 systolic multiplier の datasheet 3 properties を固定 parameter setting の instance 上で証明している。**したがって「Yosys netlist→Lean」「多階層 refinement」「cell library の差分 test」「CDC の any-resolve」「dual-clock FIFO / AXI4-Lite の unbounded-time 性質証明」は先行研究として扱う。** 一方、本文は (i) 1 parameter setting ごとの netlist instance で ∀W/∀N の広汎量化なし、(ii) cycle cost / WCET / latency なし、(iii) settling time / MTBF / reset release はモデル外、(iv) abstract protocol library への転送や liveness / spec mutation audit なし、と明記する。SilicaMine の差別化は幅・深さ・payload を量化した再利用可能 protocol library、`∀ W` の生成 netlist 等式、pinned external block の kernel link、cycle cost、four-state X 境界の持続定理に限定される（§8.4 に書誌追加; 本稿の N=44 に含める）。
- **外部証拠（2026-12-23 追加、arXiv:2612.30879 / Müller・Drechsler; arXiv:2612.29792 / Refuto, He ほか）:** Müller–Drechsler は Lean 4 / Mathlib で BDD サイズと ITE コストの意味モデルを形式化し、全幅の RCA・CoSA・任意 prefix network 上の CLA の機能的正当性と正確な BDD サイズ・多項式検証コストを証明した（`n=2^k` 制限や per-call `K` 仮定は本文明記）。Claude Code (Opus 5.5) が人間 guidance 下で約 5,200 行の Lean proof を書き、kernel が sorry・独自公理なしで検査。**したがって「Lean 4 で全幅 RCA/prefix adder の正しさを機械証明する」「AI-written Lean proof を kernel が検査する」は先行研究として扱う**（Paper 2 の差分は誤差添字 refinement・近似回路・`bv_decide` bridge に限定）。Refuto は Lean 形式化の reading を interpretation（protection proof / Padoa separation）でテストする監査であり、`kernel 受理 ≠ faithful`・proof-preserving definition mutation・host-fixed goal + isolated agent + fresh 3-axiom kernel replay の先行研究（Paper 4 の差分は hardware × quantitative-error 設定と実行可能 G4 実測に限定）。詳細と書誌は `research/tasks/paper-radar-refuto-adder/G0_novelty.md`、本節の N=44 に [P19]/[P20] として含める。
- **外部証拠（2026-12-24 追加、arXiv:2612.25922 / AFTD, Wang ほか; arXiv:2612.32439 / AssertALL, Zeng・Swanson）:** AFTD は毎日論文を読み open problem と自問を Lean 4 で述べ証明する継続自律エージェントであり、**no model's report decides what a proof assistant can decide** を掲げて Lean が proof/refutation、campaign bottleneck 進捗、prover policy 自己編集（凍結 150 文 bench の time-travel replay + held-out split）を裁定し、clean offline build（interactive 受理 128 証明を拒否）+ 3 標準公理 axiom check + Lean 報告依存グラフ + provenance/commit pin/memory を使う。blind 双方向 Lean↔English faithfulness round trip + Lean equivalence probe（control 付き）で 1,762 mismatch / 50 vacuous を差し戻し、10,036 round trips 中 Lean 判定 3,803・残りほぼモデル判定。73 reading days で 10,754 定理受理、2026-12-16 に 24,113 proved declarations、open problem 69（論文由来）+48（自問）決着、approved papers 215、errata 11 件で 7 論文反証。**したがって Paper 4 の自律形式化パイプライン / Lean process gate / blind faithfulness round trip / 矛盾・自明・重複検査 / 長期 memory・provenance・DAG / 二層役割分離は先行研究**とし、Paper 4 の差分は hardware × quantitative-error 設定と実行可能 G4 実測（60 tasks / 302 logged mutants / 79 reviewer-authored / 41 exact-arithmetic crosschecks / 853,325 assertions）に限定する。AFTD は数学形式化対象で RTL / 定量誤差仕様 / contract lint / コンパイル必須 vacuity witness / 実装 mutant kill / exact-arithmetic crosscheck を持たない。AssertALL は LLM agent（Claude Code Opus 5.5）が Lean で functional spec・design-faithful model・refinement proof を書き、design-independent generator が per-clock SVA + covers を生成、commercial model checker が shipping RTL 上で証明、Lean bridge theorem が局所 obligation を block guarantee に合成する。14-module production tensor engine data-routing block で hand 482 vs generated 182 assertions、formal core 65% vs 53%、FTA 2,143 faults 91.8% vs 89.3%（radar の 92/89 は四捨五入）、historical bug 23/24、bridge 128 obligations（63 proven / 19 by construction / 46 bounded / 0 failed）。**したがって Paper 7 の「LLM が書く Lean RTL refinement proof」「生成 SVA + bridge theorem 合成」「mutation/formal-core sign-off」、Paper 4 の mutation・coverage による property suite 評価は先行研究**とし、Paper 7 の差分は Lean-native shallow RTL transition system、transcription / Yosys 生成 / pinned OpenTitan shim link、∀W/∀N、抽象 protocol library transfer、exact cycle cost / WCET、mutation→新規 kernel theorem 閉ループに限定する。AssertALL は spec 6 箇所の独立 source なし・signal map 人手・generator 6,000 vectors validated only・model checker/input assumptions/reset time 0・liveness model proof in progress を信頼し、RTL を Lean に翻訳せず protocol library / ∀W / cost / pinned external RTL / four-state X を持たない。公開 artifact URL / Lean 定理文は paper / abs にない。詳細と書誌は `research/tasks/paper-radar-aftd-assertall/G0_novelty.md`、本節の N=44 に [P21]/[P22] として含める。

---

## 5. 比較表 — SilicaMine vs. 既存 ITP ハードウェア検証

**凡例:** ◎ = その層を主対象として直接扱う / ○ = 部分的に扱う / △ = 研究段階・間接的・限定的 / — = 対象外。評価は 2026-11-28 の公開情報に基づく筆者の整理であり、各プロジェクトの公式な能力保証ではない。

| 対象 | 幅汎用 (`∀ W`) | 無界時間 (`∀ t`) | valid/ready・FIFO・arbiter | AXI/TileLink | FP/近似誤差 | RTL 対応 | Lean 4 | 成熟度 |
|---|---|---|---|---|---|---|---|---|
| `bv_decide` [P1] | —（固定幅） | — | — | — | △（FP bit-blast の葉） | — | ◎ | ◎（core 統合） |
| `lean-mlir` / SSA [P2][R5] | ○（IR の型/幅） | — | — | — | — | △（compiler IR） | ◎ | ○ |
| Sparkle [R9] | ○ | ○（回路記述次第） | △ | — | — | ◎（Verilog 生成） | ◎ | ○（活発だが若い） |
| CircuitProver / Rtl2lean / CKTLEAN [P3][P4][P5] | ○（パラメータ付き SV） | △（agentic proof） | △ | △ | — | ◎（RTL→Lean） | ◎ | △（研究段階） |
| Kami [P6][R13] | ○（parametric） | ○ | △ | — | — | ○（Bluespec 抽出） | — | ◎（Coq） |
| Kôika [P7][R14] | ○ | ○ | △ | — | — | ○ | —（Lean 4 port あり [R10]） | ◎（Coq） |
| Silver Oak / Cava [R15][D2] | ○ | △（データパス中心） | — | — | —（AES データパス） | ◎（VHDL/SV 抽出） | — | ○（archived 2022） |
| Flocq [P8][R16] | ○（format 汎用） | — | — | — | ◎（IEEE 754 丸め） | — | — | ◎（Coq） |
| ACL2 / Russinoff [P9]–[P12][R18] | △（固定幅中心） | ○ | — | — | ◎（FP/算術 RTL） | ◎（Verilog→C++→ACL2） | — | ◎（産業実績） |
| Sail [P13][R17] | ○（ISA 記述） | — | — | — | — | △（ISA 意味論） | — | ◎ |
| SBY + AXI VIP [R19][P14][R20] | —（RTL インスタンス） | ○（エンジン次第） | ○（SVA） | ◎（AXI4/AXI4-Lite） | — | ◎（RTL 直接） | — | ◎（ツール） |
| Murphi TileLink [P15] | — | ○（モデル検査） | — | ◎（TileLink coherence） | — | △（抽象モデル） | — | ○ |
| **SilicaMine（現状）** | **◎** | **◎** | **◎**（valid/ready, skid, FIFO, RR） | **△**（AXI4-Lite のみ、TileLink は計画） | **○**（FP8/INT 量子化、IEEE FP 一般は対象外） | **△**（手動対応表） | **◎** | **△**（小規模・外部採用なし） |

### 5.1 表から言えること

- **SilicaMine が唯一「◎」を取れる軸** は、「幅汎用」と「無界時間」を同時に、SAT を使わずに構造帰納で扱う点である。これは bv_decide（固定幅）と SBY（RTL インスタンス/有界〜エンジン依存）の中間に位置する。Axilicon（arXiv:2612.18767）は固定 parameter setting の Yosys netlist について無界時間の canonical properties と多階層 refinement を Lean 4 で証明するが、∀W/∀N の library API や抽象 protocol への転送は持たない（§4 の 2026-12-17 追記参照）。
- **プロトコル層** では、SilicaMine はすでに valid/ready、skid、FIFO、RR arbiter を `∀ N`/`∀ t` で持つ。これは Lean 4 では希少だが、Coq の Kami/Kôika や Cava と比べると「数学的新規性」は低い。**新規性は Lean 4 の再利用可能な API と、任意幅/任意ポート数への汎用化** に置くべき。
- **AXI/TileLink** は、SVA/モデル検査の蓄積に対して Lean 4 側が薄い。SilicaMine の AXI4-Lite は「単一 outstanding のスレーブ」であり、フル AXI4 の ID/ordering や TileLink の coherence はまだ視野に入っていない。
- **FP/近似** は、Flocq/ACL2 が IEEE 754 一般を厚く覆う一方、FP8 E4M3 の **量子化誤差** と、それをニューラルネットの dot-product 誤差へ持ち上げる定理は、Lean 4 では genuinely underserved である。ただし SilicaMine の FP8 は NaN surrogate を持つ独自モデルであり、IEEE 準拠を名乗ってはいけない。

---

## 6. 「教科書的・既解決」 vs 「Lean 4 で genuinely underserved」

### 6.1 既に解かれている（数学的・工学的に教科書的）

| 項目 | 状態 | 根拠 |
|---|---|---|
| 1-bit half/full adder の正しさ | 教科書的 | 真理値表/場合分け。Kami/Cava/ACL2 でも当然に扱う。SilicaMine の `fullAdder_spec` は教育的価値はあるが、研究的新規性はない。 |
| Ripple-carry adder の `∀ W` 正しさ | 教科書的（Lean 4 の全幅機械証明も既出） | 桁上げの帰納。SilicaMine の `rca_toNat`/`rca_eq_add` は Lean 4 での実装として有用だが、数学は既知。Müller–Drechsler [P19]（arXiv:2612.30879, 2026-12-18）が RCA/CoSA/任意 prefix network CLA の全幅正しさと BDD 検証コストを Lean 4 で機械証明した。 |
| Parallel-prefix adder の結合則・RCA 等価 | 教科書的（Lean 4 の全幅機械証明も既出） | generate/propagate monoid の結合則。`prefixOp_assoc` は代数的事実。[P19] は全幅の prefix adder 正しさも Lean で証明。 |
| FIFO/arbiter の安全性与えられた仮定下の不変条件 | 教科書的 | リングバッファ/ラウンドロビンの標準的な不変条件。一般的なハードウェア検証の教科書項目。 |
| AXI4-Lite の基本的な stability/no-spurious/liveness | 既知（商用 VIP/SVA） | eXpect [P14] が AXI4/AXI4-Lite の SVA プロパティを公開。SBY [R19] 等の RTL 向け formal flow で同種の性質を検査できる（SVA 対応はツール依存）。 |
| TileLink coherence のモデル検査 | 既知（Murphi） | [P15] が Murphi で TileLink coherence をモデル検査。 |
| IEEE 754 の丸め・誤差 | 既知（Flocq/ACL2） | Flocq [P8]、Russinoff [P9]–[P12]。 |
| 固定幅 BitVec の決定手続き | 既知（bv_decide） | [P1]。 |
| ISA 意味論の ITP 記述 | 既知（Sail） | [P13]。 |

### 6.2 Lean 4 で genuinely underserved（本調査で公開ライブラリを確認できなかった）

| 項目 | なぜ underserved か | 近接する既存 work | SilicaMine の機会 |
|---|---|---|---|
| **無界時間の valid/ready プロトコル合成ライブラリ** | Lean 4 に、任意 payload/任意段数/任意ポート数で、FIFO・skid・arbiter を統合し、trace integrity と starvation-freedom を再利用できる公開ライブラリが見当たらない。Sparkle は HDL、Kami/Kôika は Coq。 | Kami [P6], Kôika [P7], Cava [R15] | SilicaMine の `SkidBuffer`/`SyncFifo`/`RoundRobinArbiter` を **generic interface + composition theorems** に整理し、`∀ α, ∀ N, ∀ t` の API として公開する。 |
| **AXI4-Lite の Lean 4 end-to-end 証明** | SVA/商用 VIP はあるが、Lean 4 で「任意 `AddrW/DataW`、任意 `t`、B/R stability、no spurious、write-then-read」を定理化した公開例が薄い。 | eXpect [P14], SBY [R19] | 既存 `Axi4Lite.lean` を出発点に、**フル AXI4 の ID/outstanding/ordering** へ拡張。まず AXI4-Lite の composition/deadlock-freedom を完成させる。 |
| **TileLink-UL の Lean 4 証明** | TileLink は Chipyard/Rocket Chip で実装され、Murphi で coherence がモデル検査されているが、Lean 4 の定理ライブラリは見当たらない。 | [P15], [R21], [D3] | `proto_tilelink_ul` はレジストリのみ。**まず UL に限定**し、AXI4-Lite の証明パターンを転用する。 |
| **FP8 E4M3 + 量子化誤差の Lean 4 ライブラリ** | FloatLib は低精度 format をうたうが、FP8 E4M3 の丸め誤差と INT4/INT8 量子化の dot-product bound を一体化した公開定理集は確認できない。Flocq は IEEE binary 一般で、FP8 NN 量子化は別問題。 | FloatLib [R6], Flocq [P8] | `FP8.lean`/`UniformQuant.lean`/`ApproxMul.lean` を **FP8 の bit-level semantics + ℝ error bound + dot-product** の三点セットで整理。IEEE 準拠ではなく「E4M3 有限 surrogate モデル」と明示する。 |
| **RTL → Lean の機械検証された refinement** | Rtl2lean/CircuitProver/CKTLEAN は研究段階。SilicaMine の `rtl_correspondence.md` は手動。 | [P3][P4][P5] | 手動対応表を「co-simulation obligation」に格上げし、固定幅は `bv_decide`、幅汎用は構造帰納で証明するハイブリッドを設計する。 |
| **任意幅のデータパス定理の再利用可能なパッケージ** | Lean core の BitVec は条件付き補題が多く、Mathlib は BitVec を拡張しない方針。SilicaMine の `BitVecExt` はあるが小さい。 | [R1][R2] | `toNat` 条件付き補題、`getLsbD`/`setWidth` ブリッジ、`Fin`/`ZMod` 代数を整理し、upstream 可能な形にする。 |
| **証明自動化のハイブリッド（構造帰納 + SAT 葉）** | `bv_decide` は固定幅の葉に強いが、`∀ W` の帰納と組み合わせる標準パターンは確立していない。 | [P1], Lean-auto [P17] | `simp`/`omega` で幅の side condition を解き、固定幅の葉だけ `bv_decide` に渡すタクティク/ベンチマークを整備する。 |

---

## 7. 具体的な推奨事項（Lean 4 でまだ well-built でないもの）

優先度順。いずれも「既存の教科書的証明をなぞる」のではなく、**Lean 4 の再利用可能な資産** を作ることを目的とする。

### 7.1 最優先: 無界時間プロトコル・ライブラリの API 化

- `ValidReady` を「payload 型 `α`、任意段数 `N`、任意ポート数」でパラメータ化し、次の合成定理を整備する:
  - skid buffer と FIFO の直列合成で trace integrity が保存されること。
  - arbiter の work-conserving/starvation-free が、下流の FIFO の backpressure の下でも成立すること。
  - `∀ t` の liveness を、公平な arbiter と「下流が無限に backpressure し続けない」という fairness 仮定とセットで明示する。
- **なぜ:** Lean 4 には同等の公開ライブラリがなく、Coq の Kami/Kôika/Cava と比較しても「Lean 4 の再利用可能な形」は空白。SilicaMine の既存証明（skid/FIFO/RR）は、そのままでは互いに独立しており、合成の定理がない。
- **成果物:** `SilicaMine.Protocol.Compose` のようなモジュールと、`#print axioms` で監査された theorem index。

### 7.2 高優先: AXI4-Lite の完成と、フル AXI4 への拡張

- 既存 `Axi4Lite.lean` のモデルは単一 outstanding のスレーブである。次に:
  1. **AXI4-Lite の composition**: 複数スレーブ + interconnect の deadlock-freedom と response ordering。
  2. **フル AXI4**: ID、outstanding transactions、write/read interleaving、4KB boundary、burst の ordering。
  3. **eXpect の SVA プロパティ [P14] との対応表** を作り、Lean 定理がどの SVA に対応するかを明示する。
- **なぜ:** AXI は SVA/商用 VIP で「既知」だが、Lean 4 の定理としての再利用資産がない。SilicaMine の差別化は「任意幅・任意時間」で AXI を証明できる点にある。
- **注意:** AXI4 の full ordering は仕様が重い。まず AXI4-Lite を完成させ、フル AXI4 は「ID/ordering の抽象モデル」に限定して段階的に進める。

### 7.3 高優先: TileLink-UL の最小モデル

- `proto_tilelink_ul` はレジストリのみでソースがない。TileLink-UL に限定し、次の性質を証明する:
  - request/response の channel handshake 安全性。
  - A/D チャネルのメッセージ整合性。
  - 単一 master/slave での deadlock-freedom。
- **なぜ:** TileLink は Chipyard/Rocket Chip [R21] の標準プロトコルだが、Lean 4 の定理ライブラリは見当たらない。Murphi の coherence 検証 [P15] はキャッシュコヒーレンスの抽象モデルであり、UL の end-to-end 定理とは層が違う。
- **成果物:** `TileLinkUL.lean` と、AXI4-Lite との共通 `ValidReady` インターフェース。

### 7.4 中優先: `bv_decide` を葉に使うハイブリッド証明パターン

- `∀ W` の定理では、`W` を固定したインスタンスを `bv_decide` で自動証明し、一般 `W` は構造帰納で証明する、という **二段構え** を標準化する。
- 例: 乗算器の `∀ W` の代数仕様は帰納で示し、`W = 4, 8, 16` のビットレベル実装一致は `bv_decide` で検査する。
- **なぜ:** bv_decide [P1] は固定幅に強いが、`∀ W` は対象外。SilicaMine の構造帰納と組み合わせることで、両者の弱点を補える。
- **注意:** `bv_decide` の信頼性は「検証済み bit-blasting + LRAT 検査」に依存する。CaDiCaL の SAT 結果をそのまま信頼するのではなく、LRAT 証明を Lean で検査する現行構成を維持する。

### 7.5 中優先: `BitVecExt` を upstream 可能な形に整理

- Lean core [R1] の `getLsbD`/`setWidth`/`signExtend`/`extractLsb` と重複する補題を洗い出し、SilicaMine 独自の `lsb`/`tail`/`snocLsb` を **core の API への薄い wrapper** にする。
- Mathlib の方針 [R2] に従い、Mathlib 依存の代数補題（`Fin`/`ZMod`/`CommRing`）は downstream に置く。
- **なぜ:** 703 個の core 補題があるのに、SilicaMine が独自に 8 個だけ持つと、利用者はどちらを使うべきか迷う。upstream 可能な形にすると、SilicaMine の定理が Lean 4 全体の資産になる。

### 7.6 中優先: FP8/量子化の「モデルの限界」を明示したライブラリ化

- `FP8.lean` の NaN surrogate、`UniformQuant.lean` の scale 仮定、`ApproxMul.lean` の truncation 誤差を、**定理の前提条件として明文化** する。
- FloatLib [R6] の IEEE binary/decimal モデルと、SilicaMine の FP8 E4M3 モデルを比較し、必要なら FloatLib の丸め定理を import して「FP8 の有限 surrogate モデル」と「IEEE 754 の丸め」を橋渡しする。
- **なぜ:** FP8 E4M3 の量子化誤差は、Flocq/ACL2 の IEEE 754 一般論とは別の、NN アクセラレータ固有の問題である。ここは genuinely underserved であり、SilicaMine の最も独自性が高い領域になり得る。
- **注意:** 「FP8 は IEEE 準拠」と主張しない。NaN/Inf/subnormal/例外フラグをモデル化していないなら、それを明記する。

### 7.7 中優先: RTL correspondence を「証明義務」に格上げ

- `docs/rtl_correspondence.md` の手動対応を、次の二層に分ける:
  1. **構造対応:** 信号/状態/遷移のマッピング（現状）。
  2. **意味論的 refinement:** `rtl_step` と `lean_step` の one-step co-simulation、および初期状態の対応。
- 固定幅は `bv_decide`、幅汎用は帰納で証明する。Rtl2lean [P4] や CircuitProver [P3] の「階層的定理生成」「LLM agent」は、この義務を自動化する試みとして参照する。
- **なぜ:** 現状の「対応表」は、RTL と Lean モデルが一致していることの **証明** ではない。SilicaMine が「RTL 対応」を名乗るなら、少なくとも one-step co-simulation の定理が必要である。

### 7.8 低優先: ベンチマークと再現性

- `bv_decide` との比較ベンチマーク（固定幅の乗算器/FP 演算）を公開し、SilicaMine の構造帰納がどこで勝ち、どこで負けるかを明示する。
- theorem index、`#print axioms` の監査結果、CI のログを公開する。README の「zero sorry, zero admit, zero custom axioms」は、CI で再現可能な形にする。
- **なぜ:** Lean 4 のハードウェア検証は若く、比較可能なベンチマークが不足している。SilicaMine が「任意幅・任意時間」を主張するなら、固定幅ツールとの比較が説得力を生む。

---

## 8. 検証済み参考文献・リポジトリ

**アクセス日:** すべて 2026-11-28（[P18] は 2026-12-17、[P19]/[P20] は 2026-12-23、[P21]/[P22] は 2026-12-24 追加照合）。**N = 44**（論文 22 + リポジトリ 22）。ドキュメント [D#] はこの 44 には含めない。

### 8.1 論文（22）

| ID | 書誌（検証済み） | DOI / arXiv | 検証方法 |
|---|---|---|---|
| [P1] | Böving, Bhat, Cicolini, Keizer, Frenot, Mohamed, Stefanesco, Khan, Clune, Barrett, Grosser. *Interactive Bitvector Reasoning using Verified Bit-Blasting*. PACMPL 9 (OOPSLA2), 2025, 3259–3285. | <https://doi.org/10.1145/3763167> | OpenAlex work API（title/著者/巻号/ページ） |
| [P2] | Bhat, Keizer, Hughes, Goens, Grosser. *Verifying Peephole Rewriting In SSA Compiler IRs*. ITP 2024, LIPIcs 309, 9:1–9:20. | <https://doi.org/10.4230/LIPIcs.ITP.2024.9>; <https://arxiv.org/abs/2407.03685> | arXiv `id_list`, OpenAlex title search |
| [P3] | Yang, Fang, Chen, Xie, Zhang. *CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof Library for Hardware Verification*. arXiv, 2026. | <https://arxiv.org/abs/2607.27259> | arXiv `id_list`（2026-07-29） |
| [P4] | Lyu, Dong, Wang, Chao, Wang, Li. *Rtl2lean: Automated RTL-to-Lean Translation with Hierarchical Theorem Generation and Lemma Reuse*. arXiv, 2026. | <https://arxiv.org/abs/2607.16855> | arXiv `id_list`（2026-07-18） |
| [P5] | Xiong, Han, Ding, Xiao, Su, Tao, Feng, Wong. *CktFormalizer: Autoformalization of Natural Language into Circuit Representations*. arXiv, 2026. | <https://arxiv.org/abs/2605.07782> | arXiv `id_list`（v4 2026-10-04） |
| [P6] | Choi, Vijayaraghavan, Sherman, Chlipala, Arvind. *Kami: a platform for high-level parametric hardware specification and its modular verification*. PACMPL 1 (ICFP), 2017. | <https://doi.org/10.1145/3110268> | OpenAlex title search |
| [P7] | Bourgeat, Pit-Claudel, Chlipala, Arvind. *The essence of Bluespec: a core language for rule-based hardware design*. PLDI 2020. | <https://doi.org/10.1145/3385412.3385965> | OpenAlex search（Kôika 論文） |
| [P8] | Boldo, Melquiond. *Flocq: A Unified Library for Proving Floating-Point Algorithms in Coq*. ARITH 2011. | <https://doi.org/10.1109/ARITH.2011.40> | OpenAlex title search |
| [P9] | Russinoff. *A Case Study in Formal Verification of Register-Transfer Logic with ACL2: The Floating Point Adder of the AMD Athlon Processor*. LNCS, 2000. | <https://doi.org/10.1007/3-540-40922-x_3> | OpenAlex work API（AMD affiliation も確認） |
| [P10] | Russinoff, Flatau. *RTL Verification: A Floating-Point Multiplier*. 2000. | <https://doi.org/10.1007/978-1-4757-3188-0_13> | OpenAlex search |
| [P11] | Russinoff. *Formal Verification of Arithmetic RTL: Translating Verilog to C++ to ACL2*. EPTCS 327, 2020. | <https://doi.org/10.4204/EPTCS.327.1> | OpenAlex search |
| [P12] | Russinoff. *Formal Verification of Floating-Point Hardware Design: A Mathematical Approach*. Springer, 2022. | <https://doi.org/10.1007/978-3-030-87181-9> | OpenAlex title search |
| [P13] | Armstrong, Bauereiß, Campbell, Reid, Gray, Norton, et al. *ISA semantics for ARMv8-A, RISC-V, and CHERI-MIPS*. PACMPL 3 (POPL), 2019. | <https://doi.org/10.1145/3290384> | OpenAlex search（Sail） |
| [P14] | Zonta-Roudes, Meza, Hinderling, Deutschmann, Restuccia, Kastner, Shinde. *eXpect: On the Security Implications of Violations in AXI Implementations*. ICCAD 2024. | <https://doi.org/10.1145/3676536.3676844> | OpenAlex work URL（`raw_source_name` で ICCAD '24 を確認） |
| [P15] | Li, Li, Wang, Ma, Yu. *Model Checking TileLink Cache Coherence Protocols By Murphi*. ICCD 2023. | <https://doi.org/10.1109/ICCD58817.2023.00015> | OpenAlex work API |
| [P16] | Khan, Hou, Sanan, Nebhen, Liu, Tiu. *An Executable Formal Model of the VHDL in Isabelle/HOL*. arXiv, 2022. | <https://arxiv.org/abs/2202.04192> | arXiv `id_list`（2022-02-08） |
| [P17] | Qian, Clune, Barrett, Avigad. *Lean-auto: An Interface between Lean 4 and Automated Theorem Provers*. arXiv, 2025. | <https://arxiv.org/abs/2505.14929> | arXiv `id_list`（v2 2025-05-24） |
| [P18] | Kayarabettu, Bhuvanesh S. *Axilicon: Lean 4 Framework for Multi-Level Hardware Verification*. arXiv, 2026. | <https://arxiv.org/abs/2612.18767>; DOI <https://doi.org/10.48550/arXiv.2612.18767> | arXiv abs + PDF full text + OpenAlex `W7251732894`（2026-12-17、issue #108） |
| [P19] | Müller, Luca; Drechsler, Rolf. *Machine-Checked Polynomial Formal Verification: Tighter Adder Bounds with AI-Written Lean Proofs*. arXiv, 2026. | <https://arxiv.org/abs/2612.30879>; DOI <https://doi.org/10.48550/arXiv.2612.30879> | arXiv abs + HTML full text + PDF + OpenAlex `W7253820267`（2026-12-23、issue #134；12/22 未インデックスは stale） |
| [P20] | He, Yifeng; Gong, Xiaoyun; Zhao, Yinzhe; Wang, Jicheng; Chen, Wenbo; Chen, Hao. *Refuto: Testing Formalized Mathematics by Interpretation*. arXiv, 2026. | <https://arxiv.org/abs/2612.29792>; DOI <https://doi.org/10.48550/arXiv.2612.29792> | arXiv abs + HTML full text + PDF + OpenAlex `W7253787087`（2026-12-23、issue #134） |
| [P21] | Wang, Xinrun; Yang, Chang; Xing, Shiji; Yu, Runsheng; Li, Bo. *AFTD: An Open Programme for Auto-Formalizing Theoretical Domains*. arXiv, 2026. | <https://arxiv.org/abs/2612.25922>; DOI <https://doi.org/10.48550/arXiv.2612.25922> | arXiv abs + HTML full text + PDF + OpenAlex `W7252632365` + DataCite（2026-12-24、issue #141） |
| [P22] | Zeng, Yu; Swanson, Todd. *Compositional RTL Verification with Theorem Proving and Model Checking*. arXiv, 2026 (DVCon U.S. 2027 accepted). | <https://arxiv.org/abs/2612.32439>; DOI <https://doi.org/10.48550/arXiv.2612.32439> | arXiv abs + PDF full text + OpenAlex `W7253982760` + DataCite（2026-12-24、issue #141；HTML 404、公開 artifact URL なし） |

### 8.2 リポジトリ（22）

| ID | リポジトリ | 確認した内容 / commit | API スナップショット |
|---|---|---|---|
| [R1] | <https://github.com/leanprover/lean4> | Lean 4 core。`src/Init/Data/BitVec/Lemmas.lean`（703 thm/lemma）、`src/Init/Data/Float/Model/Float.lean`（44 def, 0 thm）、`src/Std/Tactic/BVDecide/`、`src/Lean/Elab/Tactic/BVDecide.lean` を raw で確認。 | commit `1a4a23a0ad26` |
| [R2] | <https://github.com/leanprover-community/mathlib4> | `Mathlib/Data/BitVec.lean`（6 thm/lemma + `CommRing` インスタンス、拡張禁止コメント）を確認。 | commit `4e3e35e17767` |
| [R3] | <https://github.com/leanprover/leansat> | 「interface and foundation for verified SAT reasoning」。**archived=True**, 最終 push 2024-08-29, Apache-2.0, 57★。 | commit `b83b5d8631ee` |
| [R4] | <https://github.com/arminbiere/cadical> | CaDiCaL SAT solver。MIT, 643★。 | commit `e4d9bd93af44` |
| [R5] | <https://github.com/opencompl/lean-mlir> | SSA 理論 + MLIR tooling。285★。README が [P2] を publication として明記。 | commit `b8c4a771319a` |
| [R6] | <https://github.com/lean-dojo/FloatLib> | IEEE 754 binary/decimal、posits、ML 低精度、`float_decide`/`roundoff`/`interval`。89★, MIT。 | commit `7835e85cafd3` |
| [R7] | <https://github.com/opencompl/fp-lean> | IEEE 754 bit-blasting。30★, Apache-2.0。README TODO に「Finish proofs for everything」「Remove Canonical_all axiom」。 | commit `bf6fa4c4e981` |
| [R8] | <https://github.com/alok/Bouyant> | Flocq の Lean 4 ポート。1★, Apache-2.0。 | commit `a106f3c0b87a` |
| [R9] | <https://github.com/Verilean/sparkle> | Lean 4 HDL compiler（proof + Verilog generation）。190★, Apache-2.0, 活発。 | commit `161e821ee1f1` |
| [R10] | <https://github.com/alok/koika-lean4> | Kôika の Lean 4 ポート。2★, Apache-2.0。 | commit `62bde0171cd3` |
| [R11] | <https://github.com/muzafferkal/circuitprover-sv> | CircuitProver [P3] の SystemVerilog 版再実装。3★。 | commit `df560b7e7fc7` |
| [R12] | <https://github.com/thomasnormal/proglib> | Python/C++/Rust/SystemVerilog の deep embedding。12★。 | commit `ff366f6b11ea` |
| [R13] | <https://github.com/mit-plv/kami> | Kami の Coq 実装。176★, MIT。README が Bluespec 抽出を明記。 | commit `9217329eb4e1` |
| [R14] | <https://github.com/mit-plv/koika> | Kôika の Coq 実装。193★。 | commit `8921e30434d9` |
| [R15] | <https://github.com/project-oak/silveroak> | Silver Oak / Cava。133★, Apache-2.0, **archived=True**, 最終 push 2022-05-19。`cava/README.md` が Coq+Lava、VHDL/SV 抽出を明記。 | commit `cccfdb4e19c5` |
| [R16] | <https://gitlab.inria.fr/flocq/flocq> | Flocq の Coq 実装。 | commit `52eb627b7f98ebc17f9d66427b2b40a78538079b` |
| [R17] | <https://github.com/rems-project/sail> | Sail architecture definition language。978★。 | commit `996bda46dbda` |
| [R18] | <https://github.com/acl2/acl2> | ACL2 system and books。460★。 | commit `b72f41537145` |
| [R19] | <https://github.com/YosysHQ/sby> | SymbiYosys / SBY。571★。README が Yosys-based formal flows を明記。 | commit `b21f778333ef` |
| [R20] | <https://github.com/axi-security/eXpect> | AXI4/AXI4-Lite の SVA プロパティ。14★。README が QuestaFormal への埋め込みを明記。 | commit `60b61a19cc3a` |
| [R21] | <https://github.com/chipsalliance/rocket-chip> | Rocket Chip / TileLink 実装。3916★。 | commit `052ab7b5bfc4` |
| [R22] | <https://github.com/rocq-prover/rocq> | Rocq Prover（Coq/Rocq 系）。5682★。 | commit `5428c28e88e6` |

### 8.3 ドキュメント（参考、N には含めない）

（[P18] は 2026-12-17 の issue #108 G0 再確認、[P19]/[P20] は 2026-12-23 の issue #134 G0 再確認、[P21]/[P22] は 2026-12-24 の issue #141 G0 再確認で追加した新規書誌。いずれも arXiv abs + OpenAlex で照合。AFTD は HTML 全文取得可、AssertALL は HTML 404 のため PDF 全文を使用。）

| ID | 内容 | URL |
|---|---|---|
| [D1] | Isabelle/HOL `HOL-Library/Word`。Author: Jeremy Dawson and Gerwin Klein, NICTA。 | <https://isabelle.in.tum.de/library/HOL/HOL-Library/Word.html> |
| [D2] | Silver Oak 公式ページ。Google Research、Coq + Lava (Cava)、OpenTitan AES。 | <https://project-oak.github.io/silveroak/> |
| [D3] | Chipyard TileLink/Diplomacy リファレンス。「TileLink is the cache coherence and memory protocol used by RocketChip...」。 | <https://chipyard.readthedocs.io/en/stable/tilelink-diplomacy-reference/> |
| [D4] | SBY ドキュメント（Getting started）。`smtbmc boolector`、`bmc`/`cover`、engine selection。 | <https://yosyshq.readthedocs.io/projects/sby/en/latest/quickstart.html> |
| [D5] | SilicaMine ローカル・リポジトリ（commit `732d4fb`）。README、`mine_registry.json`、`SilicaMine/**/*.lean`、`rtl/*.sv`。 | <https://github.com/kyama17/SilicaMine> |

---

## 9. 未確認・除外した項目（透明性のため）

以下は、本調査で **ライブ API により書誌情報を確認できなかった** ため、本文の主張・参考文献から除外した。将来、別のソースで確認できれば追加してよい。

1. **Hunt の ACL2 浮動小数点検証** — 名前はスコープに含まれていたが、本調査では Hunt 単独の該当論文を OpenAlex/arXiv で特定できなかった。Russinoff の論文・書籍のみを採用した。
2. **Centaur Technology への帰属** — Russinoff の AMD Athlon 論文は affiliation が `Advanced Micro Devices, Inc., Austin` であることを確認した。Centaur という帰属は確認できていないため、本稿では主張しない。
3. **Silver Oak / Cava の査読論文** — OpenAlex/Crossref の title search では見つからなかった。公式ページ [D2] とリポジトリ [R15] を一次資料として採用し、「論文がある」とは主張しない。
4. **CKTLEAN の公開リポジトリ** — arXiv [P5] は確認したが、GitHub Search `cktlean` は 0 件。論文のみを引用。
5. **Rtl2lean の公開リポジトリ** — arXiv [P4] は確認したが、公開 repo は特定できなかった。論文のみを引用。
6. **FloatSpec** — `alok/flocq-atlas` の説明に「Lean 4 port FloatSpec」とあるが、FloatSpec 本体のリポジトリを確認できなかったため、本稿では Bouyant [R8] のみを引用。
7. **DBLP** — Anubis の bot チャレンジにより API 応答が取得できなかった。DBLP の会場情報は使っていない。
8. **Crossref** — 複数回 HTTP 429。書誌の主ソースは OpenAlex と DOI/arXiv メタデータ。
9. **★ 数・最終 push 日** — GitHub API の 2026-11-28 時点のスナップショット。時間とともに変わる。
10. **SilicaMine の再ビルド** — 本調査では `scripts/verify.sh` を実行していない。README/ソースに基づく記述であり、「実際にビルドが通る」ことの独立確認はしていない。

---

## 10. 付録: 実際に実行した検証クエリ（抜粋）

再現性のため、主要なクエリを残す。

```text
# OpenAlex（書誌）
GET https://api.openalex.org/works/https://doi.org/10.1145/3763167
GET https://api.openalex.org/works/https://doi.org/10.1007/3-540-40922-x_3
GET https://api.openalex.org/works?search=Kami+platform+parametric+hardware+specification
GET https://api.openalex.org/works?search=Flocq+unified+library+floating-point
GET https://api.openalex.org/works?search=ISA+semantics+ARMv8+RISC-V+CHERI-MIPS

# arXiv（メタデータ）
GET https://export.arxiv.org/api/query?id_list=2407.03685,2607.27259,2505.14929,2607.16855,2605.07782
GET https://export.arxiv.org/api/query?id_list=2202.04192

# GitHub（リポジトリ/コミット）
GET https://api.github.com/repos/opencompl/lean-mlir
GET https://api.github.com/repos/mit-plv/kami
GET https://api.github.com/repos/project-oak/silveroak
GET https://api.github.com/repos/YosysHQ/sby
GET https://api.github.com/repos/axi-security/eXpect
GET https://api.github.com/search/repositories?q=lean4+hdl
GET https://api.github.com/search/repositories?q=lean+hardware+verification

git ls-remote https://github.com/leanprover/lean4 HEAD
git ls-remote https://github.com/opencompl/lean-mlir HEAD
git ls-remote https://gitlab.inria.fr/flocq/flocq.git HEAD

# Lean 4 core / Mathlib のソース（raw）
GET https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Data/BitVec/Lemmas.lean
GET https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Data/Float/Model/Float.lean
GET https://raw.githubusercontent.com/leanprover-community/mathlib4/master/Mathlib/Data/BitVec.lean
GET https://raw.githubusercontent.com/leanprover/lean4/master/src/Std/Tactic/BVDecide.lean
GET https://raw.githubusercontent.com/leanprover/lean4/master/src/Lean/Elab/Tactic/BVDecide.lean
```

**注:** 上記のうち `src/Init/Data/BitVec/Lemmas.lean` と `Float/Model/Float.lean` の定理数は、`^(theorem|lemma)` / `^(def|abbrev|structure|opaque)` の正規表現カウントによる。Lean のパーサではなくテキストベースの概算である。
