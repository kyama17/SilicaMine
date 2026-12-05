# G0 — Novelty / scoping decision for #56 (`prim_arbiter_ppc` liveness / fairness)

- **Date**: 2026-12-05
- **Issue**: [#56](https://github.com/kyama17/SilicaMine/issues/56); Stage 1 record: [issuecomment-7427220474](https://github.com/kyama17/SilicaMine/issues/56#issuecomment-7427220474)
- **Verdict**: **REFORMALIZATION + narrow NEW (artifact)**. Proceed to G1 / Stage 3 with **F1 already fired**: the headline is a kernel-checked, RTL-derived liveness contract (bounded response / no starvation / no deadlock) at N=4 and N=8, reusing the frozen safety links from #50/#52. The ranking function is **demoted to an explanatory certificate**; the kernel acceptance mechanism is `decide` over the finite state space. No claim that well-founded induction is necessary.

---

## 1. Gate inputs (checked at Stage 2; no Lean build, no new modules)

| Check | Result |
| --- | --- |
| `python3 scripts/mine_map.py check "liveness fairness OpenTitan prim_arbiter_ppc bounded response" --external` | `SIMILAR_EXISTS` (exit 12); related/reusable targets: `proto_rr_arbiter`, `spec_prim_arbiter_ppc`, `spec_yosys_prim_arbiter_ppc_large_edp1`, the four N=8 submodules and the N=8 facade. **Not** `ALREADY_MINED`, **not** `IN_PROGRESS` → G0 passes. The N=8 facade is marked `[MINING]` for #52's *safety* links; this task adds liveness theorems only and does not edit them. |
| Prior art | Live arXiv API, GitHub API / code search, OpenAlex-free Crossref query and direct URL checks on 2026-12-05; table in §5. No duplicate; one caveat (Pono 2.0) recorded. |
| Source / toolchain pins | OpenTitan `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, documented `shimA` three-item shim, Yosys 0.71+164 (git sha1 `9e75a4385`); JSON SHA-256 `ad9c1233…64d1c` (N4/EDP0, 18 cells), `8326c317…654f7` (N4/EDP1/DW8, 22 cells), `5e2e8d48…49fafa` (N8/EDP0, 26 cells). All re-verified byte-for-byte this G0; full hashes in `contract.json`. |
| Frozen kernel base | `SilicaMine/Spec/YosysPrimArbiterPpc.lean` (`5916349f…`, 7 theorems), `SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean` (`6869a307…`, facade for EDP1 5 + N8 4 theorems), `SilicaMine/Protocol/RoundRobinArbiter.lean` (`eabfcaf2…`). Additive reuse only; no signature changes. |
| First lemma feasibility (non-kernel probe) | Exact Python replay of the pinned 18-cell closed forms over all top-closed masks × all 16 requests × all `i`: N=4 bounded response holds with worst case `k=3` (bound `k≤4` is safe), N=8 worst case `k=7` (bound `k≤8` is safe), rank-step disjunction failures = 0 in both. This is exploratory evidence only; the kernel `decide` at Stage 3 is the acceptance gate. |

**Classification**: every ingredient is known — top-closed mask induction and backpressure lock (#50/#52), ranking functions for round-robin, `decide` on finite hardware models, and abstract starvation freedom (`RoundRobinArbiter.arbiter_starvation_free`). The narrow new part is the **integration artifact**: an RTL-derived, kernel-checked liveness contract on a pinned external netlist (N=4 and N=8) that transfers the finite-state bounded-response fact to the already-frozen abstract protocol liveness theorems, with vacuity traces, mutants, an independent cross-check and explicit non-claims. No new mathematics; no claim of model-checker novelty.

---

## 2. Frozen headline (after F1)

> For the adapted OpenTitan `prim_arbiter_ppc` netlist at N=4 and N=8, a request bit that stays asserted while `rst_n = true` and `ready = true` is granted within **≤ N** clock edges (N=4: `∃ k : Fin 5`; N=8: `∃ k : Fin 9`), a held request under backpressure keeps its winner via the frozen idx lock and is granted as soon as `ready` rises, and the corresponding abstract `RoundRobinArbiter` requester is eventually granted / never starves / never deadlocks. Every accepted theorem is proved by the Lean kernel with `decide`/existing theorems only.

The rank function `ppcRankN (m) (i) := (i.val + m.popcount) % N` (cut `N − popcount m` to `i` in cyclic distance) is retained **only** as a human-readable certificate for the step disjunction
`granted_i ∨ ppcRankN mask' i < ppcRankN mask i` (requires `hM`, `req_i = true`, `rst_n = true`, `ready = true`). It is **not** used as an induction principle in the kernel: F1 fired, so `decide` over the finite state space discharges both the step lemma and the bounded-response theorem.

---

## 3. Falsifiers (verbatim from #56) and their G0 disposition

- **F1** — *有限状態を全列挙する `decide` で liveness が閉じてしまい、ranking function が不要なら「整礎帰納法の必然性」を取り下げる。* **FIRED** (Stage 1: N4 `16 mask × 8 req(bit i=1) × 5 k` constant-input sequence closes by `decide`; rank step also closes by `decide` over `16×16×4`). **Decision**: remove “well-founded induction is necessary” from the headline, issue title and paper; keep the rank function as an explanatory certificate only; record the measurement in `proof_log.jsonl`. Kernel acceptance remains plain `decide`, not `native_decide`.
- **F2** — *shim／Yosys pin が変わらずに安全性定理だけで liveness が導けるなら、既存 #50/#52 の追記に格下げ。* **Guard retained**: Stage 3 must check whether the frozen safety theorems alone (`primArbiterPpc_first`, `mask_top_step`, `backpressure_lock`, N8 analogues) already imply the bounded-response statement. If yes, no standalone artifact: fold the one-line corollary into the #50/#52 notes and close this task as REFORMALIZATION. Current evidence: those theorems state one-step shape/lock, not an `∃ k` response; the *abstract* starvation theorem exists but its RTL transfer does not.
- **F3** — *新定理が `native_decide` / 新 axiom / 前提追加を要したら不採用。* **Hard reject**: any `native_decide`, axiom outside `[propext, Classical.choice, Quot.sound]`, `sorry`/`admit`, or a new precondition not in the contract kills the affected theorem (in particular, do not add `req ≠ 0` to the headline beyond the per-requester `hi`, and do not change frozen signatures).

---

## 4. G0 corrections / decisions

1. **First lemma frozen** (N=4, exact statement in `contract.json`): with `ppcRun4 s req` the constant-input run `gStep (·) true req true`,
   `theorem ppc_bounded_response4 (s) (req) (i : Fin 4) (hM : maskTopInv s.mask) (hi : req.getLsbD i.val = true) : ∃ k : Fin 5, (gOut (ppcRun4 s req k.val) req true).gnt.getLsbD i.val = true`.
   The Stage 1 phrase “整礎帰納法による有限応答” is rescoped: the theorem is about the *fact* of bounded response; the *method* is `decide`.
2. **Rank step is a disjunction, not a bare `<`**: at the granting step the rank may increase (the mask rotates past the winner), so `grant_i ∨ rank' < rank` is frozen. Backpressure (`ready = false`) is handled separately by the frozen idx-lock theorem, not by the rank.
3. **Abstract transfer map**: `alpha(mask) = if m = 0 then 0 else N − popcount(mask)`, `gnt.getLsbD i ↔ grant i`, one-step commuting + time shift `t ↦ t + 1`; wrappers `eventually_granted` / `no_starvation` are added in a **new** module, `RoundRobinArbiter.lean` stays frozen.
4. **Pono caveat**: do not write “model checkers only prove safety”. Pono 2.0 (FM 2026) explicitly supports liveness; the differentiation is ASIClib's documented safety-only v1 scope plus a kernel-checked transfer from a pinned external RTL, not a claimed capability gap in all SMT model checkers.
5. **Paper**: paper 7 is already `arXiv:2612.05355v1`; any update is v1.1-style (artifact/section update), and **no new arXiv version is auto-published without user approval**.

---

## 5. Prior art (live API verified 2026-12-05)

| Work | API-verified URL | What it does | Boundary vs #56 |
| --- | --- | --- | --- |
| ASIClib SPEC, commit `09e586d` | <https://api.github.com/repos/brentius/asiclib/contents/docs/SPEC.md> → <https://raw.githubusercontent.com/brentius/asiclib/main/docs/SPEC.md> (HTTP 200): “Safety proofs for supported embedded assertions … **Liveness … outside this scope**”, and “Liveness (‘ready eventually rises’) is not a safety property and is not checked.” | Yosys→Lean, projection-first `model_reduce`, pono-backed **safety** assertions | The scope statement is the closest external justification, but it is **ASIClib v1's scope**, not a claim that liveness checking is impossible; no kernel liveness transfer from an external `prim_arbiter_ppc` netlist. No code vendored (Apache-2.0). |
| QiMeng-TheoremV | arXiv API `id_list=2611.36857` → <https://arxiv.org/abs/2611.36857v1> (HTTP 200); API title “QiMeng-TheoremV: Agentic Theorem Proving with Speculated IRs for Large-Scale RTL Formal Verification” | Agentic proof generation, **functional equivalence** focus | No liveness contract, no external OpenTitan pin, no abstract liveness transfer. |
| Pono (CAV 2021) | <https://github.com/stanford-centaur/pono> (HTTP 200), DOI `10.1007/978-3-030-81688-9_22` (Crossref) | SMT model checking, IC3/PDR family | Untrusted tool; not in the TCB of this task. |
| **Pono 2.0 (FM 2026) — caveat** | PDF <https://www.sosy-lab.org/research/pub/2026-FM.Pono_2.0_A_Versatile_SMT-Based_Model_Checker_for_Safety_and_Liveness.pdf> (HTTP 200); Crossref DOI `10.1007/978-3-032-26220-2_1`, title “Pono 2.0: A Versatile SMT-Based Model Checker for Safety and Liveness (Long Tool Paper)” | **Explicitly supports liveness** | Directly refutes “all model checkers are safety-only”; the claim is narrowed to ASIClib's safety-only integration scope and to a kernel-checked artifact on a pinned netlist. No pono code used. |
| Sparkle `ArbiterProps.lean` | GitHub code search `repo:Verilean/sparkle filename:ArbiterProps.lean` (HTTP 200); file `Sparkle/Verification/ArbiterProps.lean` | 2-client **hand-written** FSM with `starvation_free_A/B`, `bounded_wait_A/B`, `round_robin_*` | Liveness for a tiny pure model, not for the RTL-derived N=4/N=8 `ppc` mask/backpressure machine; no external netlist pin or kernel transfer. |
| Rtl2lean | <https://arxiv.org/abs/2607.16855> (arXiv API HTTP 200) | RTL→Lean with hierarchical theorems | Theorems live **inside the generated model**; no link to an independently proved abstract liveness contract. |
| CircuitProver | <https://arxiv.org/abs/2607.27259> (arXiv API HTTP 200) | Agentic Lean proofs from a reusable circuit lemma library | Solves a given theorem; no liveness contract derived from an external pinned netlist. |
| Local base (not external) | `SilicaMine/Protocol/RoundRobinArbiter.lean` (`eabfcaf2…`), `SilicaMine/Spec/YosysPrimArbiterPpc.lean` (`5916349f…`), `SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean` (`6869a307…`); #50 <https://github.com/kyama17/SilicaMine/issues/50>, #52 <https://github.com/kyama17/SilicaMine/issues/52> | Abstract `eventual_grant_from` / `arbiter_starvation_free` already exist; #50/#52 supply one-step safety links | This task adds only wrappers + RTL→abstract transfer + bounded response; the frozen files are inputs, not the claim. |

**Query log**: arXiv `all:"round-robin arbiter" AND all:liveness` → 0 hits; arXiv `all:"prim_arbiter_ppc"` → 0 hits; GitHub code search `prim_arbiter_ppc liveness language:Lean` → 0 hits; GitHub code search `eventual_grant_from language:Lean` → 0 hits outside local repo. Absence of hits is supporting evidence only, not the novelty argument.

---

## 6. Non-claims

1. Not byte-identical upstream RTL: unmodified SV does not parse in Yosys 0.71; only the documented shim/adapted netlist is claimed.
2. No full LTL/model-checking completeness, no claim about all model checkers being safety-only (Pono 2.0 caveat above), and no pono/ASIClib code used or vendored.
3. No CDC/metastability, X/Z semantics, synthesis, timing or SystemVerilog conformance.
4. No new mathematics, no necessity claim for well-founded induction (F1 fired), no claim that the rank function is machine-verified as a termination measure; it is an explanatory certificate checked only through its one-step disjunction.
5. No change to frozen safety definitions or theorem signatures; all reuse is additive.
6. No `native_decide`, custom axiom, `sorry`/`admit` or weakening of hypotheses.
7. No new arXiv version published automatically; paper 7 update must be v1.1-style with user approval.

---

## 7. Gate checklist (G0)

- [x] `mine_map.py check` not `ALREADY_MINED`/`IN_PROGRESS` (`SIMILAR_EXISTS`, exit 12).
- [x] Prior art API-verified; classification `REFORMALIZATION + narrow NEW (artifact)`; Pono 2.0 caveat recorded.
- [x] F1/F2/F3 frozen verbatim with dispositions; **F1 fired** and induction necessity demoted.
- [x] First lemma frozen with exact statement and non-kernel feasibility probe; rank demoted to certificate.
- [x] Non-claims (shim, no full LTL, no CDC/timing, no external code, no auto-publish) recorded.
- [x] `contract.json` + `blueprint.md` created; Stage 3 to create skeleton/audit artifacts only after G1/G2.
