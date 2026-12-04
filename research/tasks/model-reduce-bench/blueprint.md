# Blueprint: `model-reduce-bench`

## Goal

Independently implement a small TCB-free MetaM reducer (`model_reduce` +
`cone_eq`) in SilicaMine, use it to close kernel-checked regression laws for a
commit-pinned external `prim_arbiter_ppc` at **EnDataPort=1/DW=8 (22 cells)** and
**N=8/EDP=0 (26 cells)**, and record an A/B timing/memory benchmark as
*evidence*. The headline is the TCB-free tool and the larger-parameter links,
**not** speed. F2 may downgrade the whole contribution to implementation
cleanup; F3 rejects any TCB expansion.

## Non-goal

No ASIClib code/import, no `cells_simp` vendoring, no `native_decide`, no pono,
no symbolic N, no 34-cell both-on image, no synthesis/timing claim, no
completeness claim for the tactic, no Lean build or worktree at Stage 2.

## Artifacts (frozen inputs → created at Stage 3)

| Path | Kind | Contents |
| --- | --- | --- |
| `research/tasks/model-reduce-bench/contract.json` | frozen | hashes, pins, first lemma, falsifiers |
| `research/tasks/model-reduce-bench/G0_novelty.md` | frozen | classification + prior art |
| `/tmp/opencode/ppc-probe/n4_edp1_dw8.json` | probe → data | 22 cells, SHA `8326c317…654f7` |
| `/tmp/opencode/ppc-probe/n8_edp0_dw32.json` | probe → data | 26 cells, SHA `5e2e8d48…49fafa` |
| `research/tasks/model-reduce-bench/data/timing-raw.jsonl` | evidence | 3 runs × 2 arms, `/usr/bin/time -v` |
| `SilicaMine/Core/... (path fixed at G3)` | tool | `model_reduce`, `cone_eq` |
| `SilicaMine/Spec/Gen/PrimArbiterPpcN4Edp1Dw8.lean` | generated | defs only, no hand edits |
| `SilicaMine/Spec/Gen/PrimArbiterPpcN8Edp0.lean` | generated | defs only, no hand edits |
| `SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean` | bridge | aliases + regression theorems |
| `research/tasks/model-reduce-bench/audit/*` | audit | vacuity, 3 mutants, 2 independent |
| `scripts/crosscheck/model-reduce-bench.py` | audit | exact Python netlist model |

## Leaf-first DAG

```
L0 tactic primitives (G2/G3)
   │  Expr.proj, instantiateRev, IO.Ref HashMap, withReducible
   ▼
L1 model_reduce (leaf): projection-first + linear let telescope + memo
   │  mandatory: g.replaceTargetDefEq t (kernel rechecks defeq)
   ▼
L2 cone_eq (leaf): with_reducible rfl → (task-local simp / hw_simp; bv_decide
   │  only under axiom audit) → Nat.fold only if $pmux (inert here)
   ▼
L3 EDP=1 emitter (leaf): pinned JSON 8326c317…654f7 (22 cells)
   │  EDP=1 law: data_o = data_i[idx], data_i enumerated; gOut takes data
   ▼
L4 N=8 emitter (leaf): pinned JSON 5e2e8d48…49fafa (26 cells)
   │  8-bit req/gnt/$adff, 3-bit idx, scan 512 → 131072
   ▼
L5 link theorems (leaf-first, each closes by model_reduce; cone_eq)
   │  F1 primArbiterPpcData_eq (EDP=1 N=4/DW=8)
   │  F2 mask_top_step EDP=1, gnt_onehot0 EDP=1, idx/gnt agree EDP=1
   │  F3 backpressure lock EDP=1
   │  N1 mask_top_step N=8, N2 gnt_onehot0 N=8, N3 idx/gnt agree N=8,
   │  N4 backpressure lock N=8
   ▼
L6 benchmark (evidence, not a gate): 3 runs × 2 arms, minima, F2 node
   ▼
L7 audit (G4): vacuity, 3/3 mutants, 2/2 independent, crosscheck,
   │  #print axioms, faithfulness, verify.sh 0
   ▼
L8 integration (G5): imports, indexes, counts/claims/paper, push
```

Dependencies are strictly leaf-first: L1/L2 are probed with a minimal skeleton
before any emitter change; L3 and L4 are independent of each other and may be
interleaved; L5 waits for both emitters; L6 waits for L5 (same theorem set in
both arms); L7 waits for L6 (the axiom audit must see the terminal actually
used by the timed proofs); L8 waits for L7.

## Gate schedule

| Gate | Exit criterion |
| --- | --- |
| **G0** (done) | `G0_novelty.md` classification REFORMALIZATION + narrow NEW; full JSON hashes; prior-art APIs checked; F2/F3 written before implementation |
| **G1** (done) | `contract.json` lints: non-empty `nl_spec`, no `True`/`False`/`sorry`/`admit` in the frozen statement, hashes and pins present |
| **G2** | `sketches/Skeleton.lean` (outside `SilicaMine/`) typechecks the frozen signatures with `set_option autoImplicit false`; no production module contains `sorry` |
| **G3** | `lake build` of both generated modules + link module + tactic module exits 0; zero `sorry`/`admit`/custom axiom; `replaceTargetDefEq` present in the tactic source; baseline emitter `--check` byte-identical |
| **G4** | `audit_runner.py`: vacuity passes, 3/3 mutants killed, 2/2 independent mutants killed, crosscheck passes, axioms within whitelist, faithfulness check passes; benchmark data present with ≥3 runs per group |
| **G5** | `bash scripts/verify.sh` 0, indexes rebuilt, counts/claims/paper synchronized, worktree clean, committed and pushed |

## L1/L2: tactic sketch (leaf proof obligations)

* `model_reduce`: descend the goal type; at `Expr.proj` unfold only the
  constructor head and project the single field; collect a chain of `let`s into
  an `Array Expr`, substitute once via `Expr.instantiateRev`; memoise reduced
  subterms in `IO.Ref (Std.HashMap Expr Expr)` local to the goal.
* Finish with `g.replaceTargetDefEq t` where `t` is the reduced type: the kernel
  revalidates definitional equality, so no axiom is introduced and the tactic
  is outside the TCB. If `t` is not defeq, the tactic fails — it must not
  weaken the target or fall back to an unsafe cast.
* `cone_eq` terminal order is fixed: `with_reducible rfl`; else a **task-local**
  small primitive simplifier or reuse of `hw_simp` (`SilicaMine/Core/Tactics.lean:6`);
  then `bv_decide` only if `#print axioms` stays in the whitelist; then unfold
  `Nat.fold` only when `$pmux` is present. All five images have no `$pmux`, so
  the last stage is inert. **`cells_simp` is unavailable** — no ASIClib import
  may be added; the gap is part of the contribution boundary.
* Escalation: 3 consecutive compile retries without progress on one lemma ⇒
  `STUCK: <file> <lemma> <error>` to the Foreman; split the lemma rather than
  weakening the statement.

## L3/L4: emitter obligations

* Copy the two probe JSONs under `research/tasks/model-reduce-bench/data/` and
  re-verify the full SHA-256; refuse on a mismatch. Keep the baseline JSON and
  all seven baseline theorems byte-identical (`--check`).
* EDP=1: replace the all-ones `data_o` rule with `data_i[idx]` and enumerate
  `data_i` completely; `gOut` gains a `data : Fin 4 → BitVec 8` argument.
* N=8: 8-bit `req_i`/`gnt_o`/`$adff`, 3-bit `idx_o`, scan points 512 → 131072.
* Freeze the emitted files at G3 exit; no hand edits afterwards.

## L5: first lemma and fallbacks

Frozen first lemma (verbatim in `contract.json`):

```lean
theorem primArbiterPpcData_eq (s : GState) (req : BitVec 4)
    (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
    (gOut s req data true).data =
      data ⟨(gOut s req data true).idx.toNat, by omega⟩ := by
  model_reduce
  cone_eq
```

Fallbacks: if the emitter's `gOut` has no `data` argument, report `STUCK` and
prove the N=8 `mask_top_step` law with `model_reduce; cone_eq` first; if
`cone_eq` needs `bv_decide` but the axiom audit fails, drop to `simp`/`decide`
and mark the A/B arm as confounded in the benchmark. Never switch to
`native_decide`, never add an axiom to widen the whitelist.

## L6: F2 decision node (mandatory, not an acceptance threshold)

1. Run both arms on the **same seven theorems**, same oleans, same machine,
   3 runs each; capture `/usr/bin/time -v` User time and max RSS in
   `data/timing-raw.jsonl` with the schema in `contract.json`.
2. Compute per-group minima and
   `ratio = min_user_time(simp+decide) / min_user_time(model_reduce+cone_eq)`.
   A group whose terminals differ (e.g. `bv_decide` on only one arm) is
   **confounded** and cannot support a tactic-only claim.
3. **F2 fires** if the gain is not clear (`ratio ≤ 1.10`, inside run-to-run
   noise, RSS regression, or any confounded group). Then: record the measured
   ratio in the JSONL and this node; **explicitly downgrade** the contribution
   to "実装上の整理 / implementation cleanup" in `contract.json`, notes, paper
   and the issue; remove the performance headline. Stage 1 expects this is
   likely because G4 wall time is import/verification dominated (111–131 s per
   file), so do not stretch flat data into a speed claim.
4. If F2 does not fire, still report absolute numbers and the confound flags;
   no asymptotic or general-machine claim follows from one host.

## L7: audit

* Vacuity: five concrete witnesses in `audit/vacuity.lean` (EDP=1 data mux at
  `data[0]=0x0f, data[1]=0xf0`; backpressure; N=8 mask; N=8 idx/gnt;
  non-top-closed mask), each by `decide`, none by `rfl`.
* Mutants (all must fail): `mut_edp1_data_mux_wrong_index`,
  `mut_n8_mask_wrap`, `mut_n8_idx_gnt_mismatch`; plus 2 Stage-4
  reviewer-authored `indep_*.lean` from the contract alone.
* Cross-check: independent Python model of the three images + sabotage run.
* Faithfulness: reverse-translate `primArbiterPpcData_eq` against `nl_spec`;
  check `hreq` is present and no field was silently replaced.
* Axioms: `#print axioms` inside `[propext, Classical.choice, Quot.sound]`;
  anything else fires F3 and rejects the proof.

## Risks and mitigations

| Risk | Mitigation |
| --- | --- |
| `cells_simp` absent | task-local simplifier / `hw_simp`; gap documented in G0 and contract; no ASIClib import |
| TCB expansion via `native_decide`/unsafe | `replaceTargetDefEq` mandatory; axiom gate; F3 hard kill |
| EDP=1 emitter shape mismatch (`gOut` lacks `data`) | `STUCK` + N=8 `mask_top_step` fallback |
| `bv_decide` timing variance at N=8 | 3-run minima + confound flags; no ratio promised |
| Flat benchmark | F2 node fires; downgrade to implementation cleanup |
| Baseline drift | `--check` byte-identical; frozen hashes; unchanged seven theorems |
| CI counts/paper drift | rebuild `lemma_index.json`, `mine_map render`, sync counts/claims/paper |

## Honest scope

The reducer is a MetaM implementation detail; the kernel remains the only
acceptance gate. The evidence covers three pinned images at fixed parameters,
not a general RTL-reducer theorem. What is verified is the definitional-equality
rewrite and the concrete regression laws; timing is a local measurement that
may legitimately say "no gain".
