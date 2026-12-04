# G0 novelty check: `model-reduce-bench` — TCB-free MetaM `model_reduce` and EnDataPort=1 / N=8 regression links (issue #52)

- **Task id**: `model-reduce-bench` (issue [#52](https://github.com/kyama17/SilicaMine/issues/52), continuation of [#50](https://github.com/kyama17/SilicaMine/issues/50))
- **Date**: 2026-12-04
- **Scope**: Stage-1 survey comment [issuecomment-7400136529](https://github.com/kyama17/SilicaMine/issues/52#issuecomment-7400136529), `docs/asiclib_notes.md`, issue #52 "実装内容 / 受け入れ基準 / non-claim"
- **Read**: `SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean`, `SilicaMine/Spec/YosysPrimArbiterPpc.lean`, `scripts/yosys_to_lean.py`, `bench/run_bench.py`, `scripts/benchmark_scaling.py`, `research/tasks/prim-arbiter-curiosity/{G0_novelty.md,contract.json}`, `docs/novelty_ledger.md`
- **Probe**: no Lean build, no worktree (per dispatch). JSON hashes computed from `/tmp/opencode/ppc-probe/*.json` with `sha256sum`; prior art checked against GitHub/arXiv APIs on 2026-12-04 (HTTP 200 recorded below).

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + narrow NEW (engineering / TCB-free tool)** |
| Duplicate? | **No.** The reducer design is public (ASIClib `09e586d`), but no independently implemented SilicaMine MetaM reducer is linked to kernel-checked larger-parameter `prim_arbiter_ppc` regressions with a reproducible benchmark. |
| Proceed to Stage 3? | **Yes, conditionally**: performance is *not* a frozen claim; F2 stays active and may downgrade the contribution to "implementation cleanup". |
| Frozen headline | **A small, independently implemented MetaM reducer that preserves kernel checking (`replaceTargetDefEq`) and enables larger-parameter regression links; benchmark data is reported as evidence, not as a speed claim.** |
| Load-bearing tool property | `g.replaceTargetDefEq t`: the kernel rechecks definitional equality, so the tactic is outside the TCB (no new axiom, no `sorry`/`admit`/`native_decide`). |
| First lemma | EDP=1 datapath at N=4/DW=8: `data_o = data_i[idx]` (`primArbiterPpcData_eq`); fallback N=8 `mask_top_step`. |
| Evidence only | `bench/` run data (3 runs, `/usr/bin/time -v`): wall/User time and max RSS for `simp+decide` vs `model_reduce+cone_eq`. |

The contribution is **not** a theorem and **not** a faster decision procedure. The
algorithm (projection-first delayed head reduction, linear let telescoping,
goal-local hash memoisation, kernel-checked rewrite, three-stage terminal) is
already published in ASIClib. What is new here is the *independently written*
SilicaMine implementation, its TCB audit, and the larger-parameter regression
links (22- and 26-cell images) that were previously out of scope. Because the
frozen terminal is still `decide`-class and G4 import/compile time dominates
(Stage 1: 111–131 s per file), no speedup is promised; F2 is the explicit
decision node that removes the performance claim if the measurement is flat.

## 2. Query log (2026-12-04)

```
python3 scripts/mine_map.py check "TCB-free MetaM model_reduce netlist reducer projection-first let telescoping" --external
Verdict: SIMILAR_EXISTS (exit 12)
Related / reusable targets: spec_yosys_skid_param, spec_yosys_fifo_param, spec_yosys_arbiter
```

The hits are this repository's own width-/parameter-link artifacts, i.e. the
surrounding infrastructure, not a MetaM reducer. `cells_simp` is absent from
Mathlib and SilicaMine sources (Stage 1: full `src` search 0 hits; this G0 recheck
finds it only inside `docs/asiclib_notes.md`, lines 24 and 42).

## 3. Prior art (API-verified)

| Source | API / URL checked | Gives | Does not give |
| --- | --- | --- | --- |
| **ASIClib** `09e586d` ("Prepare ASIClib 0.1.0 preview", 2026-12-03, Apache-2.0) | [commit API 200](https://api.github.com/repos/brentius/asiclib/commits/09e586d), [`lean/ASIClib/Equiv.lean` raw 200](https://raw.githubusercontent.com/brentius/asiclib/09e586d/lean/ASIClib/Equiv.lean), [directory API 200](https://api.github.com/repos/brentius/asiclib/contents/lean/ASIClib) | the complete `model_reduce` design (~80 lines MetaM) and `inv_decide` (`cells_simp` + `bv_decide`), documented in `docs/asiclib_notes.md` §"model_reduce" | code we may reuse (Apache-2.0 is not vendored), SilicaMine kernel-TCB audit, external OpenTitan netlist pins, or a benchmark on EDP=1/N=8 |
| **Lean 4 core `Expr.proj` / `Expr.instantiateRev`** (v4.36.0) | [`src/Lean/Expr.lean` contents API 200](https://api.github.com/repos/leanprover/lean4/contents/src/Lean/Expr.lean?ref=v4.36.0); local toolchain `src/lean/Lean/Expr.lean:469,1459` | the primitives for projection-first field extraction and one-shot `instantiateRev` let telescoping | a reducer, a simplifier set, or any `cells_simp` equivalent |
| **`withReducible` / `MVarId.replaceTargetDefEq`** (v4.36.0) | [`src/Lean/Meta/Basic.lean` API 200](https://api.github.com/repos/leanprover/lean4/contents/src/Lean/Meta/Basic.lean?ref=v4.36.0), [`src/Lean/Meta/Tactic/Replace.lean` API 200](https://api.github.com/repos/leanprover/lean4/contents/src/Lean/Meta/Tactic/Replace.lean?ref=v4.36.0) | `withTransparency .reducible`; kernel-checked target replacement (fresh synthetic opaque mvar + expected-type hint) | a decision procedure; definitional equality is still rechecked by the kernel, which is exactly why the tactic is TCB-free |
| **`bv_decide`** (core, v4.36.0) | [`src/Std/Tactic/BVDecide.lean` API 200](https://api.github.com/repos/leanprover/lean4/contents/src/Std/Tactic/BVDecide.lean?ref=v4.36.0); LRAT checker is kernel-checked | fixed-width terminal for `cone_eq` when `with_reducible rfl` fails | permission to use `native_decide`; the axiom audit must still pass (`#print axioms` in whitelist), otherwise the terminal falls back to `simp`/`decide` |
| **Mathlib MetaM docs and usage** | [Mathlib docs 200](https://leanprover-community.github.io/mathlib4_docs/), [`Mathlib/Tactic/Translate/Expr.lean` API 200](https://api.github.com/repos/leanprover-community/mathlib4/contents/Mathlib/Tactic/Translate/Expr.lean), [`Mathlib/Tactic/Setm.lean` uses `replaceTargetDefEq`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/Setm.lean) | idiomatic MetaM expression traversal and the canonical kernel-checked rewrite pattern | a hardware-cell simplifier (`cells_simp` is ASIClib-specific); Mathlib pin `fc4f59e5…` is fixed by `lake-manifest.json` |
| **Lean 4 system paper** (CADE 2021) | [DOI 10.1007/978-3-030-79876-5_37, resolution 200](https://doi.org/10.1007/978-3-030-79876-5_37) | the metaprogramming/tactic framework the implementation lives in | any claim about netlist reduction or this tool |
| **Rtl2lean** | [arXiv:2607.16855, API 200](https://arxiv.org/abs/2607.16855) | SV → executable Lean 4 model; generated-model-internal theorems | a TCB-free reducer, or an external commit-pinned netlink with regression links |
| **CircuitProver** | [arXiv:2607.27259, API 200](https://arxiv.org/abs/2607.27259) | kernel-checked lemmas for hardware circuits | a MetaM projection/let reducer or a benchmark at EnDataPort=1 / N=8 |

**Gap**: none of the above combines (i) an independently implemented, TCB-free
MetaM reducer built from public core APIs, (ii) kernel-checked regression links
for a commit-pinned external RTL at *larger* parameters with a documented shim,
and (iii) a reproducible timing/memory record whose outcome can downgrade the
contribution. Each part separately is known; the artifact and its honest scope
are the contribution.

## 4. Frozen design decisions (reviewer attack surface)

- **D1 — TCB.** `model_reduce` elaborates as a tactic; it must call
  `replaceTargetDefEq` on the reduced type. It may not introduce an `axiom`,
  `sorry`, `admit`, `native_decide`, or an unsafe escape that bypasses kernel
  checking. `#print axioms` must be inside `[propext, Classical.choice, Quot.sound]`.
- **D2 — No vendoring.** ASIClib is a *design reference* only; no ASIClib file,
  import, module or Apache-2.0 text is copied. The local file
  `docs/asiclib_notes.md` is the description already in the repo.
- **D3 — `cells_simp` gap (explicit).** `cells_simp` does not exist in Mathlib or
  SilicaMine. The three-stage terminal is therefore
  `with_reducible rfl` → (task-local simplifier **or** reuse of `hw_simp` from
  `SilicaMine/Core/Tactics.lean`; **`bv_decide` only if the axiom audit passes**)
  → `Nat.fold` unfolding only when `$pmux` is present. No ASIClib import may be
  added to close the gap. All five probed images have **no `$pmux`**, so the last
  stage is inert on the frozen scope.
- **D4 — Images.** Baseline N=4/EDP=0/DW=32, 18 cells, SHA `ad9c1233…64d1c`
  (unchanged from #50); new N=4/EDP=1/DW=8, 22 cells, SHA `8326c317…654f7`;
  new N=8/EDP=0/DW=32, 26 cells, SHA `5e2e8d48…49fafa`. Both new images use the
  same shim/Yosys 0.71 pin as #50. The 34-cell N=8/EDP=1/DW=8 image
  (`50f096f9…9ec3`) is **out of scope**. The EDP=1 emitter needs a law change:
  `data_o = data_i[idx]` replaces the all-ones constant and `data_i` must be
  enumerated completely.
- **D5 — Benchmark.** `bench/run_bench.py` + `scripts/benchmark_scaling.py`;
  raw data at `research/tasks/model-reduce-bench/data/timing-raw.jsonl` with
  ≥3 runs per group on the same machine/olean and `/usr/bin/time -v` fields
  (User time, Maximum resident set size). Minimum per group is compared.
  Result is evidence; no threshold is frozen as a success criterion.
- **D6 — Regression links.** Seven existing `decide +revert` theorems in
  `SilicaMine/Spec/YosysPrimArbiterPpc.lean` are the baseline; EDP=1/N=8
  counterparts are added, with `primArbiterPpcData_eq` first.

## 5. Honest first lemma (Stage 1 shape, G0-frozen)

```lean
theorem primArbiterPpcData_eq (s : GState) (req : BitVec 4)
    (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
    (gOut s req data true).data =
      data ⟨(gOut s req data true).idx.toNat, by omega⟩ := by
  model_reduce
  cone_eq
```

This presumes the EDP=1 emitter gives `gOut` a `data` argument; otherwise Stage 3
must report `STUCK` and apply the fallback: prove the N=8 `mask_top_step` law
with `model_reduce; cone_eq` first. Neither lemma is a performance claim.

## 6. Corrections / notes to Stage 1

1. Full SHA-256 values were computed from the probe files; they replace the
   16-hex prefixes in Stage 1 (see `contract.json`).
2. Cell census for the new images is the same 8-type inventory as #50
   (`$mux` 7→11 at EDP=1, 11 and `$or` 3→7 at N=8); the 34-cell both-on image is
   excluded rather than merged into the claim.
3. Stage 1's `cells_simp` step is unavailable; this G0 makes the gap a frozen
   contract obligation (D3) instead of assuming the ASIClib terminal imports.
4. Stage 1's F2 estimate is retained verbatim in substance: G4 wall time is
   import/verification dominated, so a visible gain is unlikely; the F2
   downgrade is mandatory, not optional.

## 7. Falsifiers (verbatim)

* **F2 (no measurable gain → drop performance claim)**:
  "EnDataPort=1 / N=8 で model_reduce 前後に差がなければ性能主張を外す。"
  Record the measured ratio in `data/timing-raw.jsonl` / blueprint F2 node and
  explicitly relabel the contribution "実装上の整理 / implementation cleanup"
  in `contract.json`, notes and paper. Do not stretch the data.
* **F3 (TCB expansion → reject)**:
  "タクティクがカーネルをバイパスし、独自 axiom / sorry / admit / native_decide 等で信頼境界を拡大したら不採用。"
  Any `#print axioms` result outside `[propext, Classical.choice, Quot.sound]`
  is a hard kill for that proof, not a reason to widen the whitelist.

## 8. Non-claims

* No ASIClib code is vendored; no Apache-2.0 text enters `SilicaMine/`.
* No pono / IC3 call in this task (that is #50 Phase 3 and a separate contract).
* No completeness claim for `model_reduce`, no general simplifier, no claim that
  `cells_simp` was reproduced; it is an explicit gap with a task-local shim.
* No adaptation shim beyond the documented `#50` shimA; upstream RTL is an
  adapted netlist, not a byte-identical upstream compile.
* No synthesis, timing, or physical-design claim; no `native_decide`.
* No autonomous mathematical discovery; no new theorem beyond the concrete
  kernel-checked regression laws at the pinned parameters.
* No claim that `model_reduce` is faster. The benchmark may be flat and F2 may
  downgrade the whole contribution to implementation cleanup.

## 9. Artifacts

| Path | Role |
| --- | --- |
| `research/tasks/model-reduce-bench/G0_novelty.md` | this file |
| `research/tasks/model-reduce-bench/contract.json` | frozen contract (G1) |
| `research/tasks/model-reduce-bench/blueprint.md` | leaf-first DAG + F2 decision node |
| `research/tasks/model-reduce-bench/data/timing-raw.jsonl` | benchmark raw data (Stage 3) |
| `SilicaMine/Core/…` (exact path at G3) | independently implemented `model_reduce` / `cone_eq` |
| `SilicaMine/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean` | generated EDP=1/DW=8 defs (Stage 3) |
| `SilicaMine/Spec/Gen/PrimArbiterPpcN8Edp0.lean` | generated N=8/EDP=0 defs (Stage 3) |
| `SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean` | link + regression theorems (Stage 3) |

## Stage 4 contract amendment (2026-12-05, issue #52)

During Stage 4 the reviewer found that the frozen first lemma
`data_o = data_i[idx] : BitVec 8` is **false of the pinned artifact**: the shim
declares `input [DW-1:0] data_i` (one 8-bit word, not `[N]` words), so
`data_i[idx]` is a single bit and `data_o[7:1]` are constant zero. Refuting
state: `data[0]=0x0f`, `data[1]=0xf0`, `req=0011`, `ready=true` gives
`data_o=0x01`, not `0x0f`. We re-run G0 on the corrected claim and re-freeze
the first lemma as the faithful zero-extended bit law

```
theorem primArbiterPpcData_eq (s : GState4) (req : BitVec 4)
    (data : Fin 4 -> BitVec 8) (hreq : req != 0) :
    (gOut4 s req data true).data =
      data ⟨(gOut4 s req data true).idx.toNat, by omega⟩ &&& 1 := by
  model_reduce
  cone_eq
```

This is a **correction of a false frozen statement**, not a weakening: the
quantifiers and hypotheses are unchanged, the signature is preserved, and the
RHS is the exact netlist truth. No shim/JSON/Yosys pin changed. Classification
(REFORMALIZATION + narrow NEW), prior art, F2/F3 falsifiers and non-claims are
unchanged. `mine_map.py check` remains SIMILAR_EXISTS (not ALREADY_MINED /
IN_PROGRESS). All other nine theorems are untouched.
