# G0 — Novelty / scoping decision for #50 (`prim_arbiter_ppc` × `model_reduce` × `pono`)

- **Date**: 2026-12-04
- **Issue**: [#50](https://github.com/kyama17/SilicaMine/issues/50); Stage 1 record: [issuecomment-7395945178](https://github.com/kyama17/SilicaMine/issues/50#issuecomment-7395945178)
- **Verdict**: **REFORMALIZATION + narrow NEW integration** (artifact / end-to-end pipeline). Proceed to G1, **not** to Stage 3 yet. No new mathematics, no claim that IC3 is indispensable.

---

## 1. Gate inputs

| Check | Result |
| --- | --- |
| `python3 scripts/mine_map.py check "prim_arbiter_ppc pono spec discovery" --external` | `SIMILAR_EXISTS` (exit 12); related/reusable: `spec_yosys_prim_fifo`, `spec_prim_fifo_observables`, `spec_yosys_arbiter`, `spec_rtl_arbiter`. **Not** `ALREADY_MINED`, **not** `IN_PROGRESS` → G0 passes. |
| Prior art | Live arXiv API + GitHub API, 2026-12-04; table below. No duplicate found. |
| Source executability | Stage 1: pinned commit `d1ab82dc…`, Yosys 0.71, documented shim, 18-cell image, SHA-256 `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`. Re-verified byte-for-byte this G0 (see contract). |
| `pono` availability | `/tmp/opencode/oss/oss-cad-suite/bin/pono`; libexec SHA-256 `bf7a0210414483dfae93313e9244049cf409fd6e45f6d9650dd93ac8e31ac9dc`; engines `mbic3`, `ic3bits`, `bmc`, `ic3ia`, …; `--show-invar` present. |

**Classification**: `REFORMALIZATION` for every individual edge (mutation-driven spec weakness, netlist mutation, invariant synthesis, RTL→Lean, IC3 oracle). The narrow `NEW` part is the **integration**: a two-tier backend (one-step kernel proof first, optional untrusted IC3 invariant oracle only if a surviving candidate needs a multi-cycle invariant) inside an auditable `mutant → survivor → candidate theorem → kernel proof` loop on a *documented-shim* external stateful RTL, with falsifiers, mutants, vacuity and cross-check. This is the same boundary as #48 (`curiosity-blindspot`) extended from a one-cycle single module to a stateful module with a conditional second tier.

---

## 2. Precise claim (frozen)

Starting from an incomplete abstract protocol specification of `prim_arbiter_ppc` (N=4, EnDataPort=0, adapted netlist), deterministic netlist mutants produce distinguishing traces; mutants that violate no frozen theorem are specification blind spots; each surviving mutant yields a pinned theorem candidate; **every accepted theorem is proved in the Lean 4 kernel**, with an optional **untrusted** IC3/PDR invariant proposal re-proved by the kernel (`inv_init`/`inv_step`/`inv_prop`) before use. The deliverable is the auditable loop, its measured one-step/multi-cycle split, the pinned adapted netlist and its mutants, and a benchmark comparison — **not** IC3 being necessary, not new mathematics, not autonomous discovery.

### Falsifiers (verbatim from #50)

- **F1**: 新定理候補がすべて 1 ステップ `bv_decide` で解け、pono 不要なら「IC3 統合の必然性」を取り下げる。
- **F2**: EnDataPort=1 / N=8 で model_reduce 前後に差がなければ性能主張を外す。
- **F3**: pono 出力またはテンプレート合成がカーネルをバイパス／`native_decide` 等で信頼境界を拡大したら不採用。

### Non-claims

1. The claim is about the **adapted netlist** (documented shim + `chparam` instance), **not** byte-identical upstream OpenTitan compilation: unmodified RTL does not parse in Yosys 0.71.
2. No synthesis, timing, X/Z, SystemVerilog conformance, or `prim_assert` assertion claim.
3. `pono`, Yosys, the shim, the Python evaluator and the theorem templates are **untrusted**; the Lean kernel is the only acceptance gate. No `native_decide`/`admit`/`sorry`/custom axiom.
4. No ASIClib code is vendored (Apache-2.0 stays separate); `model_reduce` is reimplemented independently in `SilicaMine/Core/` only if F2 leaves a measurable gap.
5. No autonomous mathematical discovery, no LLM output trusted without a proof.
6. Only N=4/EnDataPort=0 is the frozen headline; N=8, EnDataPort=1, symbolic N and the raw `data_o` datapath are staged extensions, not claimed here.
7. No claim that IC3 is *necessary* (F1 is explicitly expected to fire).

---

## 3. G0 correction to the Stage 1 first lemma (kill on inspection)

Stage 1 proposed “N=4 で `mask` が onehot0-or-zero”. **That subclaim is false** for `prim_arbiter_ppc`: `ppc_out_o` of `prim_leading_one_ppc` is the *prefix-OR* of `arb_req` (`ppc_out[i] = ∨_{j≤i} arb_req[j]`), and `mask_next = {ppc_out[N-2:0], 1'b0}`. Concrete witness at the pinned image:

```
mask = 0000, req_i = 1111, ready_i = 1
→ arb_req = 1111, ppc_out = 1111, mask' = 1110  (popcount 3, not onehot0)
```

Exhaustive Python replay of the RTL semantics from reset gives reachable masks exactly `{0000, 1000, 1100, 1110, 1111}`: a **top-closed** (suffix-of-ones) set, of which `1100/1110/1111` are multi-bit. By contrast `winner = ppc_out ^ {ppc_out[N-2:0],1'b0}` is always one-hot-or-zero, and under held `req`, `valid_o ∧ ¬ready_i` makes `mask' = ppc_out`, preserving the leading-one index (`idx'` = `idx`) — checked for all 16 reachable-mask × 16-request pairs.

**Frozen corrected first lemma** (N=4): `gnt_o` one-hot-or-zero ∧ `mask` top-closed is inductive ∧ backpressure lock (`valid_o ∧ ¬ready_i`, req held ⇒ `idx_o` unchanged next cycle and `mask' = ppc_out`). The Stage 1 phrase “mask onehot0” is retained only as a **killed hypothesis with witness**, and the headline uses `gnt` onehot0 + `mask` top-closed. This is a G0-level sharpening, not a weakening: it records a true invariant and the exact witness that kills the advertised one.

---

## 4. Related work (live API verified 2026-12-04)

| Work | API-verified URL | What it does | Boundary vs #50 |
| --- | --- | --- | --- |
| ASIClib, commit `09e586d` (“Prepare ASIClib 0.1.0 preview”, 2026-12-03), Apache-2.0 | <https://api.github.com/repos/brentius/asiclib/commits/09e586d> → <https://github.com/brentius/asiclib/commit/09e586dea24df6de4caeef96b77e921b3491020e> (HTTP 200); local notes `docs/asiclib_notes.md` | Yosys→Lean, projection-first `model_reduce`, untrusted `pono` invariant oracle; proves **existing** assertions/equivalence | Assumes the specification is complete; **no** mutant-driven blind-spot discovery. We reuse the *idea*, vendor **no** code. |
| MutDafny (ICSE 2026) | <https://arxiv.org/abs/2511.15403> (arXiv API `all:"MutDafny"` → 4 hits, top = this) | 40 mutation operators on Dafny programs; surviving mutant ⇒ weak **spec** | Same “survivor = spec weakness” signal, but software/Dafny and no netlist or kernel re-prove loop. |
| Specmut | <https://apartresearch.com/sprints/projects/specmut-semantic-mutation-testing-for-formal-specification-tightness-hoge> (project page; arXiv query returns 0 hits) | Mutates **specifications**, scores semantic tightness τ | Mutates the spec, not the implementation; no RTL, no Lean-kernel acceptance of a newly synthesized theorem. |
| MCY (Mutation Cover with Yosys) | <https://github.com/YosysHQ/mcy>, <https://github.com/YosysHQ-Docs/AppNote-400>, <https://yosyshq.readthedocs.io/en/latest/appnotes.html> | Post-synthesis netlist mutants + formal equivalence filtering of false positives | Measures **testbench** rigor; we measure **theorem-set** rigor and synthesize the missing theorem. |
| GateTruth | <https://arxiv.org/abs/2608.12635> (arXiv API `ti:"GateTruth"` → 1 hit) | Deterministic RTL mutants audit LLM-design benchmarks; names MCY-style equivalence filtering | Benchmark audit, not specification repair; no theorem synthesis or kernel proof. |
| SMART (Specification Mining of Assertions, Refined via Traces) + CEGIS | <https://www.research.ed.ac.uk/files/564404482/YeEtalFMCAD2025UnlockingHardwareVerification.pdf> (FMCAD 2025); CEGIS: <https://link.springer.com/chapter/10.1007/978-3-319-96145-3_15> | Oracle-guided inductive synthesis of hardware assertions from traces + model-checker negative examples | Produces **untrusted** assertions; #50's candidates are accepted only after Lean kernel re-proof, and the counterexample comes from a *mutant survivor*, not only a model checker. |
| Daikon | <https://plse.cs.washington.edu/daikon/pubs>; Ernst et al., IEEE TSE 27(2), 2001 | Dynamic likely-invariant detection from traces | Known false positives; #50 replaces “likely” with IC3 candidate + kernel-checked `inv_init/inv_step/inv_prop`. |
| CircuitProver | <https://arxiv.org/abs/2607.27259> (arXiv API → 1 hit) | Agentic Lean 4 proofs with reusable circuit lemma library | Solves a **given** theorem; #50 identifies the *missing* theorem from surviving mutants. |
| Rtl2lean | <https://arxiv.org/abs/2607.16855> (arXiv API → 1 hit) | Automated RTL→Lean translation with hierarchical theorems and lemma reuse | Theorems live inside the **generated model**; #50 links to an independent protocol statement and audits completeness. |
| pono (CAV 2021) | <https://github.com/stanford-centaur/pono>, <https://theory.stanford.edu/~barrett/pubs/MIL+21.pdf>; local pin `/tmp/opencode/oss/oss-cad-suite/libexec/pono` SHA `bf7a0210…` | SMT-based model checking, IC3/PDR family (`mbic3`, `ic3bits`) | Used here as an **untrusted** invariant proposer only; never in the TCB. |

Local prior art (not external): #48 `curiosity-blindspot` already closed the one-cycle loop; #46 `opentitan-fifo` and #38/#42 `rr_arbiter` already supply the shim discipline and the decode/table pattern. They are inputs, not the claim.

---

## 5. F1 mitigation (one paragraph, frozen)

Because `Protocol.RoundRobinArbiter.GrantShape`/`grantShape_step` and `Spec.RtlArbiter.rtlArbiterInv_step` are one-step inductive and starvation freedom is **already** proved, F1 has high prior probability. Stage 3 must therefore **first measure** how many surviving-mutant candidate theorems close with plain `simp`/`bv_decide` at one step (record the exact count in `research/logs/proof_log.jsonl` and in the paper). Only candidates that do **not** close in one step are escalated to pono; if that count is zero, we do **not** claim “IC3 integration is necessary” — the headline shrinks to a **conditional** “optional untrusted IC3 fallback”, F1 is recorded as fired, and the contribution is the audited one-step loop plus the measurement. pono's output is in either case only an invariant *candidate*, accepted only after the kernel proves `inv_init`, `inv_step`, `inv_prop`; `#print axioms` must stay in `[propext, Classical.choice, Quot.sound]`.

---

## 6. Gate checklist (G0)

- [x] `mine_map.py check` not `ALREADY_MINED`/`IN_PROGRESS` (`SIMILAR_EXISTS`, use reusable lemmas).
- [x] Prior art API-verified, classified `REFORMALIZATION` + narrow `NEW` integration.
- [x] F1/F2/F3 recorded verbatim; F1 plan frozen as conditional.
- [x] Stage 1 first lemma corrected with a concrete witness.
- [x] Non-claims (adapted netlist, no byte-identical upstream, pono untrusted, no vendoring, no autonomous math) recorded.
- [ ] G1: `contract.json` + `blueprint.md` (this task set) → then Stage 3.
