# G0 — Novelty / scoping decision for #66 (`prim_arbiter_ppc` の任意 N 一般化)

- **Date**: 2026-12-09
- **Issue**: [#66](https://github.com/kyama17/SilicaMine/issues/66); stage-1 survey is filled in the issue body (no separate comment).
- **Verdict**: **NOT duplicate** — proceed to G1 / Stage 3-mined G0–G5 pipeline under classification **REFORMALIZATION** (library/artifact extension). The only narrow `NEW` is the **reusable `∀ N` Lean API** over `Fin N` (generic `PpcState` / `ppcMaskTop` / `ppcStep` / `ppcOut` / `ppcRank` and their closed-form lemmas), not mathematics, not generic arbitration, and not the agent workflow.

---

## 1. Gate inputs (checked at Stage 2; no worktree, no Lean build, no new proofs)

| Check | Result |
| --- | --- |
| `python3 scripts/mine_map.py check "prim_arbiter_ppc arbitrary N generalization" --external` | `SIMILAR_EXISTS` (exit 12); related/reusable targets: `spec_prim_arbiter_ppc`, `spec_yosys_prim_arbiter_ppc_large_edp1`, all four `spec_yosys_prim_arbiter_ppc_n8_*` submodules and the helpers, plus the three `[VERIFIED]` `spec_arbiter_liveness_{n4,n8,abstract}` targets; the large facade is `[MINING]` from #52's *safety* links. **Not** `ALREADY_MINED`, **not** `IN_PROGRESS` → G0 passes. |
| Prior art | Live API re-verified 2026-12-09 (arXiv / OpenAlex / GitHub REST + raw files); table in §5. No duplicate found. The closest competitor is CircuitProver `2607.27259` (parameterized HW→Lean); its general "parameterization" story is already published, so this claim is explicitly narrowed to one external RTL's `∀ N` artifact. |
| Frozen kernel base | Hashes re-verified byte-for-byte with `sha256sum` on `main`: `RoundRobinArbiter.lean` `eabfcaf2…` (`arbiter_starvation_free : ∀ N`), `YosysPrimArbiterPpc.lean` `5916349f…` (`primArbiterPpc_mask_top_step`), `YosysPrimArbiterPpcN8MaskLink.lean` `22cca5d7…` (`primArbiterPpcN8MaskTopStep`), `YosysPrimArbiterPpcEdp1Link.lean` `4f8f8c67…` (`primArbiterPpcMaskTopStepEdp1`). Full hashes in `contract.json`. Additive reuse only. |
| First-lemma feasibility | `decide` is unavailable for arbitrary `N` (2^N masks × 2^N requests) and no emitter produces arbitrary `N`; therefore the generic algorithm model (`arbReq = if mask &&& req = 0 then req else mask &&& req`, prefix-OR `ppc`, `winner = ppc ^^^ (ppc <<< 1)`, `maskNext` over `Fin N`) is defined first and proved by `Fin N` prefix-OR induction. Concrete non-kernel probes at `N ∈ {1,2,3,4,5,8}` (including non-power-of-two) are required before G2; the kernel proof at Stage 3 is the acceptance gate. |
| Source pin | Same documented-shim OpenTitan `prim_arbiter_ppc` adapted netlist as #50/#52/#56 (`d1ab82dc…`, Yosys 0.71, 18/22/26 cells, SHAs `ad9c1233…64d1c` / `8326c317…654f7` / `5e2e8d48…49fafa`). No new netlist pin in **this** contract (see A4). |

**Classification rationale**: every ingredient is already known — prefix-OR/top-closed mask induction (#50/#52), parameterized round-robin liveness (`RoundRobinArbiter.arbiter_starvation_free : ∀ N`), ranking functions for round-robin (#56), parameterized-synthesis/liveness cutoffs (`1401.3588`, `1605.02350`), and the "parameterized HW→Lean" idea (CircuitProver, Rtl2lean, LeanHardware). The narrow remaining gap is a **reusable closed-form `Fin N` lemma library** for one pinned external RTL, with per-N bridges back to the existing generated models and an abstract transfer. This is an artifact/library extension, not a new theorem in mathematics.

---

## 2. One-sentence falsifier

> If the `∀ N` lemmas turn out to be mere re-instantiations of the frozen `arbiter_starvation_free` / N=4,N=8 theorems, or collapse to a one- or two-line `simp`, so that no reusable `Fin N` API is actually added, this theme is demoted to an engineering note.

---

## 3. Frozen headline and first lemma

> For every `N` (with `[NeZero N]`, trivial at `N ≤ 1`), the generic algorithm model of the pinned OpenTitan `prim_arbiter_ppc` preserves the top-closed mask invariant, the rank certificate decreases on every non-granting cycle, and a continuously asserted requester is granted within `N` cycles; for `N=4` and `N=8` the generic one-step map bridges to the existing generated-model theorems, and the abstract `arbiter_starvation_free : ∀ N` transfer reuses the frozen protocol result unchanged.

**First lemma (A1, frozen)** — exact statement in `contract.json`:

```
theorem ppcMaskTop_step (N : Nat) [NeZero N] (s : PpcState N) (req : BitVec N)
    (ready : Bool) (hM : ppcMaskTop N s.mask) :
    ppcMaskTop N (ppcStep N s true req ready).mask
```

The proof must be a **`Fin N` prefix-OR induction**, **not** a re-instantiation of `primArbiterPpc_mask_top_step` (N=4) or `primArbiterPpcN8MaskTopStep` (N=8). Those two theorems are G3 relevance checks / per-N bridge targets at layer 4, not the proof of the generic lemma.

---

## 4. Kill criterion (verbatim substance from #66) and its G0 disposition

- **K1 — no reusable API**: `∀ N` 補題が既存 `arbiter_starvation_free`／N=4,8 定理の再インスタンス化か 1–2 行の `simp` に還元され、再利用可能 API が増えない → **engineering note に格下げ**. Disposition: hard gate; Stage 3 must show the `Fin N` proof is genuinely generic (no per-N `decide`, no `native_decide`).
- **K2 — closed form false / trust breach**: 汎用閉形式が `N=1/3` や 2 冪でない `N` で偽、または whitelist 外の公理・`native_decide`・信頼できる new pin なしの netlist 主張が必要 → **STUCK/kill**. Disposition: probe `N ∈ {1,2,3,4,5,8}` before G2; reject any axiom outside `[propext, Classical.choice, Quot.sound]`, any `sorry`/`admit`, any new precondition, and any netlist claim for a width without a new pin.
- **K3 — rank disjunctive form is mandatory**: **rank は選言形を外せない** — 付与サイクルでは `gnt_i` が真で単純 `<` は偽。Disposition: freeze `gnt_i ∨ rank' < rank`; `ppcRank N m i = (i.val + (BitVec.cpop m).toNat) % N`. Any attempt to simplify to a bare strict inequality is killed by the #56 grant-step counterexample; do not "repair" it by adding a hypothesis.
- **K4 — scoped candidates**: A4 (N=16/32 netlist) has no RTL claim without a new pin and is not a headline on its own; A3 is killed the moment the full-word data form is resurrected (the #52 counterexample applies). Both are outside **this** contract.

F1 from #56 is recorded as **already fired**: no claim that well-founded induction is necessary. The rank is an explanatory certificate for the step disjunction, not a kernel termination measure.

---

## 5. Prior art (API-verified 2026-12-09; copied from issue #66)

| 項目 | ID / URL（照合済み） | 確認内容 | 本件との差分 |
| --- | --- | --- | --- |
| Rtl2lean | [arXiv:2607.16855](https://arxiv.org/abs/2607.16855)（2026-07-18） | SV→実行可能 Lean 4、4 層定理、6 設計/403 定理、再利用補題 80.2% | 定理は生成モデル内部。外部 OpenTitan ブロックの `∀ N` ライブラリではない |
| CircuitProver | [arXiv:2607.27259](https://arxiv.org/abs/2607.27259)（2026-07-29） | parameterized HW→Lean、proof accumulation、再利用ライブラリ、63 タスク全証明 | 最も近い競合。「パラメータ化」の一般論は既出。本件は特定外部 RTL の任意 N artifact に限定 |
| LeanHardware | [arXiv:2612.05355v2](https://arxiv.org/abs/2612.05355)（v1 12/03, v2 12/04） | Verilog→LeanRTL＋LeanSpec への unbounded refinement、329 設計 | Paper 7 の掲載先。任意 N arbiter 補題 API はない |
| ASIClib | commit [`09e586dea24df6de4caeef96b77e921b3491020e`](https://api.github.com/repos/brentius/asiclib/commits/09e586d)（2026-12-03, HTTP 200）、[SPEC.md raw](https://raw.githubusercontent.com/brentius/asiclib/09e586d/docs/SPEC.md)（HTTP 200） | safety assertion/interface の Lean 再証明。SPEC は “Liveness … outside this scope” と明記 | v1 スコープの記述のみ。**モデルチェッカ一般が liveness 非対応とは書かない**（Pono 2.0 は対応）。ASIClib コードは vendoring しない |
| QiMeng-TheoremV | [arXiv:2611.36857v2](https://arxiv.org/abs/2611.36857)（v1 11/27, v2 12/04） | Speculated IR による end-to-end functional equivalence、PicoRV32/RIDECORE | liveness でも `∀ N` 補題ライブラリでもない（multi-clock は future work） |
| 任意 N arbiter/liveness の形式化 | [arXiv:1401.3588v2](https://arxiv.org/abs/1401.3588)（Jacobs & Bloem, *Parameterized Synthesis*, LMCS 10(1):12 2014, DOI `10.2168/LMCS-10(1:12)2014`）、[arXiv:1605.02350](https://arxiv.org/abs/1605.02350)（Farzan, Kincaid, Podelski, *Proving Liveness of Parameterized Programs*） | 任意個数のコンポーネント/スレッドに対する cutoff・liveness 証明法 | 手法論文であり Lean kernel ライブラリでも外部 RTL でもない。**汎用 arbitration 自体の新規性は主張しない** |
| Sparkle arbiter | [`Sparkle/Verification/ArbiterProps.lean`](https://raw.githubusercontent.com/Verilean/sparkle/main/Sparkle/Verification/ArbiterProps.lean)（HTTP 200）、[`IP/Arbiter/RoundRobin.lean`](https://raw.githubusercontent.com/Verilean/sparkle/main/IP/Arbiter/RoundRobin.lean)（HTTP 200） | `starvation_free_A/B`, `bounded_wait_A/B`, `work_conserving` を**2 client** の手書き FSM で証明 | 任意 N でも外部 RTL でもない |

**Query log supporting evidence**: `mine_map.py check ... --external` = `SIMILAR_EXISTS` (exit 12); the reusable targets are all `[VERIFIED]` and none is a `∀ N` closed-form arbiter lemma library. Absence of a hit is supporting evidence only, not the novelty argument.

---

## 6. Related work (own / procedural; never used as a novelty claim)

- `SilicaMine/Protocol/RoundRobinArbiter.lean`: `eventual_grant_from` / `arbiter_starvation_free` are already `∀ N`. Abstract liveness is **prior art**; this task's difference is only the bridge from the RTL-derived step and the reusable `Fin N` closed forms.
- #50 (`primArbiterPpc_first`), #52 (`primArbiterPpcData_eq` / N8 regressions), #56 (`ppc_bounded_response4/8`, rank disjunction) supply frozen theorems and the matching ledger rows.
- Agent procedure (contract / blueprint / independent audit / lemma memory) is prior art in ProofLoom `2609.34960`, Turing Agent `2611.21299`, Paper2Lean `2611.26272`, LAIF `2612.01141`, SpecBridge `2612.01482`. **No agent-workflow novelty is claimed.**

---

## 7. Non-claims

1. **No agent-workflow novelty** — contract/blueprint/independent-audit/lemma-memory are borrowed machinery.
2. **No generic arbitration novelty** — parameterized liveness/cutoffs are in `1401.3588` / `1605.02350`; round-robin liveness is in `RoundRobinArbiter.lean` and Sparkle.
3. **No upstream byte-identical RTL** — only the documented-shim adapted netlist (18/22/26 cells) is referenced; no new pin in this contract.
4. **No LTL model checking** — no full LTL completeness claim, no claim that model checkers are safety-only (Pono 2.0 supports liveness); no ASIClib/pono code used or vendored.
5. **No CDC/metastability, X/Z semantics, synthesis or timing** claims.
6. No new mathematics, no necessity claim for well-founded induction (F1 fired).
7. No `native_decide`, no axiom outside `[propext, Classical.choice, Quot.sound]`, no `sorry`/`admit`, no weakened hypotheses or changed frozen signatures.
8. **A3** (EDP=1 one-word `data_o = data_i[idx] &&& 1`) is a **separate candidate**, not in this contract; the full-word form is killed by #52's counterexample.
9. **A4** (N=16/32 netlist, new pin, size L) and **A5** (large-facade integration) are explicitly **out of this contract**.
10. No new arXiv version published without user approval; paper 7 (`arXiv:2612.05355v1`) gets a v1.1-style fold-in only.

---

## 8. Gate checklist (G0)

- [x] `mine_map.py check` not `ALREADY_MINED`/`IN_PROGRESS` (`SIMILAR_EXISTS`, exit 12).
- [x] Prior art API-verified; classification `REFORMALIZATION` with narrow `NEW` limited to the reusable `∀ N` Lean API.
- [x] One-sentence falsifier frozen (§2); K1–K4 kill criterion frozen, including the mandatory disjunctive rank form.
- [x] First lemma frozen with exact statement; proof method fixed to `Fin N` prefix-OR induction, **not** N=4/8 re-instantiation.
- [x] Non-claims (agent workflow, generic arbitration, byte-identical RTL, LTL, CDC/timing, A3/A4/A5) recorded.
- [x] `contract.json` + `blueprint.md` created; `docs/novelty_ledger.md` row appended. Stage 3 creates `Skeleton.lean` / `audit/` / crosscheck only after G1/G2.
