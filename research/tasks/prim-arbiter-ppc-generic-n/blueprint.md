# Blueprint — `prim-arbiter-ppc-generic-n` (issue #66)

Leaf-first lemma DAG for the reusable `∀ N` Lean API over `Fin N`. Every accepted
node is a Lean 4 kernel theorem; `decide` is used only on concrete small `N`
probes and the per-N bridges, never as the proof of a `∀ N` lemma. Frozen inputs:
`contract.json`; classification, falsifiers and kill criterion: `G0_novelty.md`.

---

## 0. Fixed inputs (do not renegotiate at Stage 3)

- New module authored at G3: `SilicaMine.Spec.PpcArbiterGeneric`
  (`SilicaMine/Spec/PpcArbiterGeneric.lean`), namespace
  `SilicaMine.Spec.PpcArbiterGeneric`. Do not rename or split without a new G0.
- Headline / **first lemma**: `ppcMaskTop_step` (exact statement in `contract.json`).
- Frozen existing files (hashes in `contract.json`, re-verified 2026-12-09):
  `SilicaMine/Protocol/RoundRobinArbiter.lean` `eabfcaf2…`
  (`arbiter_starvation_free : ∀ N`), `SilicaMine/Spec/YosysPrimArbiterPpc.lean`
  `5916349f…`, `SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean` `091b66a2…`,
  `SilicaMine/Spec/YosysPrimArbiterPpcEdp1Link.lean` `4f8f8c67…`, the N=8 base/
  mask/gnt/idxgnt/lock/helpers files (`57441df7…`, `22cca5d7…`, `93143bfd…`,
  `70b39fdd…`, `670b8de5…`, `ed7f06cc…`). Additive reuse only; no edits.
- Source pin inherited: OpenTitan `d1ab82dc…`, documented shim, N=4/EDP=0
  (18 cells `ad9c1233…64d1c`) and N=8/EDP=0 (26 cells `5e2e8d48…49fafa`).
  **No new pin** in this contract.
- Axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
  `native_decide`, custom `axiom`, or changed hypotheses.
- F1 already fired (#56): no “well-founded induction is necessary” claim; the
  rank is a human-readable certificate for the step disjunction only.

---

## 1. Lemma DAG (leaf-first, layers 1 → 5)

```
Layer 1 — generic definitions [leaves, authored at G2/G3]
  D1  PpcState N / PpcOut N            (Fin N-indexed state and output records)
  D2  ppcMaskTop N m                   (∀ i : Fin (N-1), m[i] -> m[i+1]; trivial N<=1)
  D3  ppcStep N / ppcRun N             (arbReq, prefix-OR ppc, winner = ppc ^^^ (ppc<<<1),
                                       maskNext rotate-on-ready / hold-under-backpressure)
  D4  ppcOut N                         (gnt, idx; one-hot-or-zero winner)
  D5  ppcRank N m i                    ((i.val + (BitVec.cpop m).toNat) % N; certificate)
        |
        v
Layer 2 — FIRST LEMMA [G3 target]
  L1  ppcMaskTop_step                  <- D1,D2,D3
      ∀ N [NeZero N] (s) (req) (ready) (hM : ppcMaskTop N s.mask),
        ppcMaskTop N (ppcStep N s true req ready).mask
      PROOF: Fin N prefix-OR induction over the generic maskNext closed form.
      NOT a re-instantiation of primArbiterPpc_mask_top_step (N=4) or
      primArbiterPpcN8MaskTopStep (N=8). Those are layer-4 bridge checks only.
        |
        v
Layer 3 — rank and bounded response
  L2  ppcRank_step                     <- D1,D3,D4,D5,L1
      gnt_i ∨ ppcRank N mask' i < ppcRank N s.mask i,
      under hM and req[i]=true. The disjunct is MANDATORY: at the granting
      cycle the mask rotates past the winner and a bare '<' is FALSE (#56).
  L3  ppc_bounded_response             <- L1,L2,D3,D4,D5
      ∃ k : Fin (N+1), gnt_i at ppcRun N s req k.val.
      Fin (N+1) generalizes N=4 -> Fin 5 and N=8 -> Fin 9 from #56.
      No full-state decide for symbolic N; no native_decide anywhere.
        |
        v
Layer 4 — per-N bridges to existing generated models (N=4, N=8 only)
  B4  ppcStep_bridge4 / ppcOut_bridge4 <- D1..D4, L1, frozen N4 file
      one-step equality with gStep/gOut; reuses primArbiterPpc_mask_top_step
      and primArbiterPpc_backpressure_lock; no new pin.
  B8  ppcStep_bridge8 / ppcOut_bridge8 <- D1..D4, L1, frozen N8 files
      one-step equality with gStep8/gOut8; reuses primArbiterPpcN8MaskTopStep.
      These instantiate the frozen theorems; they do NOT prove L1.
        |
        v
Layer 5 — abstract transfer (frozen abstract file untouched)
  T1  alpha map                        <- D5
      alpha(mask) = if m = 0 then 0 else N - (BitVec.cpop m).toNat
  T2  ppc_liveness_transfer            <- L3,T1, frozen arbiter_starvation_free
      one-step commute of alpha with gnt.getLsbD i <-> grant i, time shift
      t -> t+1. N RTL clients vs N+1 abstract clients: prove the index map
      explicitly, do not assume it. See G0_novelty.md non-claims.
```

**Leaf-first rule**: layer 1 definitions and the G2 skeleton must typecheck
before L1 is attempted. L1 must build cleanly (G3) before L2/L3 start; the
per-N bridges B4/B8 start only after L3 is proved generically, so there is no
temptation to prove the generic lemma by specialization. T1/T2 run last.

---

## 2. Phase mapping and gates

### Phase 1 — Freeze + skeleton (G1/G2)
- Verify all `frozen_hashes` byte-for-byte (`sha256sum`); refuse a mismatch
  (no silent re-pin). Leave `docs/paper_radar.md` (pre-existing user edit) alone.
- `sketches/Skeleton.lean` outside `SilicaMine/`: frozen signatures for
  `PpcState`, `PpcOut`, `ppcMaskTop`, `ppcStep`, `ppcOut`, `ppcRank`, `ppcRun`,
  `ppcMaskTop_step`, `ppcRank_step`, `ppc_bounded_response`, `ppcStep_bridge4/8`,
  `ppc_liveness_transfer`.
- **Gate G1**: contract lint — no `True`/`False`/`sorry`/`admit` in target
  statements, non-empty `nl_spec`, all hashes present, falsifiers frozen.
- **Gate G2**: `lake env lean research/tasks/prim-arbiter-ppc-generic-n/sketches/Skeleton.lean`
  exits 0 with `set_option autoImplicit false`.
- **Pre-G2 probe**: check the generic closed forms at `N ∈ {1,2,3,4,5,8}` in
  exact Python arithmetic (non-kernel evidence only). If the form is false at
  any of these widths, K2 fires → `status:blocked`, not a patched hypothesis.

### Phase 2 — First lemma (G3)
- Prove `ppcMaskTop_step` by `Fin N` prefix-OR induction. If a Miner reports
  `STUCK` for 3 consecutive compile retries, the Geologist splits the lemma
  (e.g. separate the `mask &&& req = 0` branch from the merge branch) — never
  by adding a hypothesis to the frozen statement.
- Record the induction shape and the concrete-width probe counts in
  `research/logs/proof_log.jsonl`.
- **Gate G3a**: `lake build SilicaMine.Spec.PpcArbiterGeneric` exits 0; zero
  `sorry`/`admit`/custom axiom; no `native_decide` in the new files;
  the proof term contains no `primArbiterPpc*_MaskTopStep` instantiation.

### Phase 3 — Rank, bounded response, bridges, transfer (G3)
- Add `ppcRank_step` (disjunctive), then `ppc_bounded_response` over `Fin (N+1)`.
  Do not replace the disjunction with a bare `<` at the granting cycle.
- Add B4/B8 one-step bridges to the frozen per-N models; the generic proofs are
  already done, so these are import + one-step equality only.
- Add T1/T2 transfer to the frozen `arbiter_starvation_free : ∀ N`.
- **Gate G3b**: full module builds; `#print axioms` inside whitelist.

### Phase 4 — Adversarial audit (G4)
- `audit/vacuity.lean`: the four concrete traces in `contract.json`, including
  the `N=1` trivial case, `N=3` non-power-of-two case, the N=4 bridge with
  backpressure hold, and the N=8 grant-cycle refutation of the bare rank `<`.
- `audit/mutants/`: `mut_prefix_or_dropped`, `mut_top_closed_off_by_one`,
  `mut_rank_bare_lt` must all FAIL `lake env lean`; Stage 4 adds ≥1 `indep_*.lean`
  written from `contract.json` alone.
- `scripts/crosscheck/prim-arbiter-ppc-generic-n.py`: independent stdlib replay of
  the prefix-OR/winner/rank closed forms at N ∈ {1,2,3,4,5,8}; sabotage switch
  must make it fail.
- **Gate G4**: `python3 scripts/audit_runner.py research/tasks/prim-arbiter-ppc-generic-n
  --require-independent-mutants 1` passes (vacuity + 3/3 + independent + crosscheck).

### Phase 5 — Integration (G5)
- Wire the new import in `SilicaMine.lean` and `#print axioms` in
  `scripts/check_axioms.lean`; run `bash scripts/verify.sh` (exit 0);
  `lemma_index.py build`, `mine_map.py render`, append `proof_log.jsonl` /
  `failures.jsonl`; open the PR and let the controller move #66 to
  `stage:4-review`. **This subagent does not move labels or commit.**
- Paper 7 (`arXiv:2612.05355v1`) update is v1.1-style fold-in only; no new arXiv
  version without explicit user approval.

---

## 3. Explicitly out of this contract

| Candidate | Status | Reason |
| --- | --- | --- |
| **A3** — `EnDataPort=1` data gate, `dataOut i = data_i[idx] &&& 1` (one word) | **Separate candidate** | The issue-version `dataOut i = 0` does not type against the shim's one-word `data_i`; the faithful form is the #52 one-word `&&& 1`. The full-word form is killed by #52's counterexample. Not needed for `ppcMaskTop_step`. |
| **A4** — N=16 / N=32 generated netlist plus new JSON pin, `model_reduce`/`cone_eq`, reachable-mask case split | **Out of scope (size L)** | No new pin in this contract; without one there is no RTL claim. Cannot substitute for the `∀ N` proof. Needs its own G0 and host budget. |
| **A5** — large facade registry `[MINING]` → `[VERIFIED]` integration | **Out of scope (integration task)** | No new theorem; only import wiring / `check_axioms` / `mine_map render` / registry refresh. Handle after G5 of this contract if the bridges are present. |

---

## 4. Fallbacks and kill nodes

| Risk | Fallback / disposition |
| --- | --- |
| `ppcMaskTop_step` collapses to a re-instantiation of N=4/8 theorems or 1–2 lines of `simp` | **F1 / K1 fires**: demote to an engineering note; no reusable API was added. Close #66 as REFORMALIZATION. |
| Generic closed form false at N=1/3 or non-power-of-two N | **K2 fires**: `status:blocked`; STUCK/kill, do not add a `N ≠ 3` hypothesis. |
| Bare rank `<` proposed as a simplification | Reject: freeze `gnt_i ∨ rank' < rank`; the bare `<` is false at the grant cycle (#56). A mutant must kill this. |
| `Fin (N+1)` bound fails for a concrete probe | Keep the theorem unchanged; investigate the closed form. Do not shrink or enlarge the bound silently. |
| N=4/8 one-step bridge does not commute | Limit the claim to the generic `∀ N` API plus the abstract transfer; mark the per-N bridge as a non-claim and record it in the ledger. |
| Mutant survives | Strengthen the vacuity witness/trace table, not the theorem statement. If a mutant is unobservable, replace it with an observable control-path mutant and record the swap. |
| Host OOM on symbolic N proofs | Split layer-3/4 proofs into separate modules; do not raise heartbeats globally or use `native_decide`. |
| Paper / arXiv | Update paper 7 in place as v1.1-style only; never auto-publish a new arXiv version. |
