# Blueprint — `arbiter-liveness` (issue #56)

Leaf-first lemma DAG for the RTL-derived liveness contract. Every accepted node
is a Lean 4 kernel theorem; external tools (Yosys, Python replay) are outside
the TCB. Frozen inputs: `contract.json`; classification, falsifiers and the F1
demotion decision: `G0_novelty.md`.

---

## 0. Fixed inputs (do not renegotiate at Stage 3)

- Source: OpenTitan `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, documented
  three-item shim, N=4/EDP=0 (18 cells, `ad9c1233…64d1c`) and N=8/EDP=0
  (26 cells, `5e2e8d48…49fafa`); N4/EDP1 (`8326c317…654f7`) is pin-only.
- Frozen kernel base: 7 N4 theorems, 5 EDP1 + 4 N8 theorems, and
  `RoundRobinArbiter.lean` (`eabfcaf…`) — additive reuse, no edits, hashes in
  `contract.json`.
- New modules authored at G3: `SilicaMine.Spec.ArbiterLiveness` (N4 run/rank/
  bounded response), `SilicaMine.Spec.ArbiterLivenessLarge` (N8 lift),
  `SilicaMine.Spec.ArbiterLivenessAbstract` (wrappers + transfer). Split only
  along these module boundaries if the host OOMs; statements are frozen.
- Headline: `ppc_bounded_response4` (exact statement in `contract.json`).
- Axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
  `native_decide`, custom `axiom`, or changed hypotheses.
- F1 is **already resolved**: no necessity claim for well-founded induction;
  the rank is a human-readable certificate, kernel acceptance is `decide`.

---

## 1. Lemma DAG (leaves first)

```
R0  pinned image + frozen hashes [leaf]
    (18/26-cell JSON SHA, shim hashes, all frozen Lean hashes match)
     |
     +--> S1  reused safety facts [leaves, already proved in #50/#52]
     |        maskTopInv/8 inductive, gnt onehot0, idx-gnt agree, backpressure lock,
     |        reset, EDP1 5, N8 4; NOT re-proved, imported and instantiated
     |
     +--> N1  ppcRun4_total [leaf]
     |        (constant-input run: gStep (·) true req true; state is 4-bit mask only)
     |
     +--> N2  ppcRank4 [leaf]
     |        ((i.val + m.popcount) % 4; certificate, not an induction principle)
     |
     +--> N3  ppc_rank_step4       <- R0, S1, N1, N2
     |        (grant_i OR rank' < rank, under hM, hi, rst_n=true, ready=true;
     |         bare '<' is false at the granting cycle; 16x16x4 decide)
     |
     +--> N4  ppc_bounded_response4 <- N1, N3 (and S1 for backpressure)
              (FIRST LEMMA: exists k : Fin 5, grant_i; 16x16x4x5 decide;
               exploratory worst case k = 3, bound k<=4 not sharpened)
     |
     +--> A1  eventually_granted [leaf wrapper]
     |        (thin wrapper of RoundRobinArbiter.arbiter_starvation_free;
     |         frozen abstract file untouched)
     |
     +--> A2  no_starvation        <- A1
     |        (shift input by t0: t -> t0+t, keep N+2 bound)
     |
     +--> A3  ppc_liveness_transfer <- N4, N1, A1, A2
              (alpha(mask)=if m=0 then 0 else N-popcount(m);
               gnt.getLsbD i <-> grant i; one-step commute + time shift;
               N clients vs N+1 abstract clients mapped explicitly)

Scale branch (after N4 and A3 compile):
     P1  N8 generated image pinned (26 cells, 9 reachable top-closed masks)
       -> P2  ppcRun8 / ppcRank8 / ppc_rank_step8
       -> P3  ppc_bounded_response8 (exists k : Fin 9; worst case k = 7)
       -> P4  N8 transfer, reusing the four frozen N8 safety theorems

Audit branch (G4, after the theorem DAG):
     V1  three vacuity traces (idle / grant / backpressure-then-release)
     M1  mut_rotation_dropped   -> killed by N4 / N3
     M2  mut_winner_lost_backpressure -> killed by frozen lock + N4
     M3  mut_rank_nondecreasing -> killed by N3 / P2
     I1  reviewer-authored indep_*.lean (Stage 4, contract only, >= 1)
     C1  scripts/crosscheck/arbiter-liveness.py: stdlib replay + BFS, sabotage must fail
```

**Leaf-first rule**: R0 and the G2 skeleton must typecheck before N1–N4 are
attempted. N3/N4 precede A1–A3: the RTL fact is established before its
abstract transfer. P1–P4 start only after the N4 module builds cleanly.

---

## 2. Phase mapping and gates

### Phase 1 — Freeze + skeleton (G1/G2)
- Verify all `frozen_hashes` byte-for-byte and the three JSON SHAs; refuse a
  mismatch (no silent re-pin).
- `sketches/Skeleton.lean` outside `SilicaMine/`: frozen signatures for
  `ppcRun4/8`, `ppcRank4/8`, `ppc_rank_step4/8`, `ppc_bounded_response4/8`,
  `eventually_granted`, `no_starvation`, `ppc_liveness_transfer`.
- **Gate G1**: contract lint — no `True`/`False`/`sorry`/`admit` in target
  statements, non-empty `nl_spec`, all hashes present, falsifiers frozen.
- **Gate G2**: `lake env lean research/tasks/arbiter-liveness/sketches/Skeleton.lean`
  exits 0 with `set_option autoImplicit false`.

### Phase 2 — N4 first lemma (G3)
- Import the generated N4 model; define `ppcRun4`; prove `ppcRank4`,
  `ppc_rank_step4`, then `ppc_bounded_response4` with plain `decide +revert`.
- Record the exact n-one-step measurement in `research/logs/proof_log.jsonl`.
- **Gate G3**: `lake build SilicaMine.Spec.ArbiterLiveness` exits 0; zero
  `sorry`/`admit`/custom axiom; no `native_decide` anywhere in the new files.

### Phase 3 — Abstract liveness + N8 lift (G3)
- Add the two wrappers and the transfer in
  `SilicaMine.Spec.ArbiterLivenessAbstract`; do not edit
  `RoundRobinArbiter.lean` (hash frozen).
- Lift to N8 in `SilicaMine.Spec.ArbiterLivenessLarge`. If the full
  `decide` enumeration is too costly, first prove the 9-state reachable-mask
  table and exhaust over that set; do not add new hypotheses to the theorem.
- **Gate G3b**: both modules build; `#print axioms` inside the whitelist.

### Phase 4 — Adversarial audit (G4)
- `audit/vacuity.lean`: the three concrete traces from `contract.json`, with
  the backpressure trace instantiating the bounded-response witness at k=1.
- `audit/mutants/`: the three named mutants must all FAIL `lake env lean`;
  Stage 4 adds >= 1 `indep_*.lean` written from `contract.json` alone.
- `scripts/crosscheck/arbiter-liveness.py`: independent stdlib replay and BFS
  over 5/9 masks x 16/256 requests x 4/8 indices; sabotage switch must make it
  fail; the pass result is a G4 requirement.
- **Gate G4**: `python3 scripts/audit_runner.py research/tasks/arbiter-liveness
  --require-independent-mutants 1` passes (vacuity + 3/3 + independent + crosscheck).

### Phase 5 — Integration (G5)
- Wire imports in `SilicaMine.lean` and `#print axioms` in
  `scripts/check_axioms.lean`; run `bash scripts/verify.sh` (exit 0);
  `lemma_index.py build`, `mine_map.py render`, append `proof_log.jsonl` /
  `failures.jsonl`; open the PR and move #56 to `stage:4-review`.
- Paper 7 (`arXiv:2612.05355v1`) update is v1.1-style; **no new arXiv version
  without explicit user approval**.

---

## 3. F1 decision node — already resolved at G0

> Entry would have been: “`decide` closes the liveness facts, so is induction
> needed?” Stage 1 answered YES-to-`decide`; G0 accepts the answer.

1. F1 is recorded as **fired**: N4 constant-input run closes with
   `∃ k : Fin 5` by `decide`; the rank step closes by `decide` over 16×16×4.
2. **Demotion**: the headline states bounded response/no starvation/no
   deadlock as facts; `ppcRank4/8` remain explanatory certificates for the
   step disjunction only. No “well-founded induction is necessary” wording in
   the issue, contract, PR or paper; no new induction principle in the kernel.
3. Stage 3 still records the `decide` timing/case counts as an artifact
   measurement (mandatory even though the decision is already made).
4. If F3 fires (`native_decide`, new axiom or a new precondition), reject that
   route entirely rather than widening the whitelist.

---

## 4. Fallbacks

| Risk | Fallback |
| --- | --- |
| `decide` blows up on N8 (256 masks × 256 requests) | Prove the 9 reachable top-closed masks as a table and enumerate only those; keep theorem statements unchanged. If still too costly, split `ppc_bounded_response8` into its own module and use `model_reduce`/`hw_simp` on the one-step lemma only. |
| Bare rank `<` fails | Already anticipated: freeze the disjunction `grant_i ∨ rank' < rank`. A bare `<` is false at the grant step; do not “fix” by adding a precondition. |
| Backpressure case not covered by rank | Use the frozen idx-lock theorem; do not fold `ready=false` into the rank lemma. |
| F2 fires (safety theorems alone imply liveness) | Drop the standalone artifact; append the one-line corollary to the #50/#52 notes and close #56 as REFORMALIZATION. No paper section. |
| Mutant survives | Strengthen the vacuity witness/trace table, not the theorem statement; if the mutant is unobservable, replace it with an observable control-path mutant and record the swap. |
| Abstract N vs N+1 client mismatch | Prove the index map explicitly in A3; if it does not commute, limit the abstract claim to the wrapped `eventually_granted`/`no_starvation` without the RTL transfer and mark the transfer as a non-claim. |
| Paper / arXiv | Update paper 7 in-place as v1.1-style only; never auto-publish a new arXiv version. |
