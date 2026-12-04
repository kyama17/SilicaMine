# Blueprint — `prim-arbiter-curiosity` (issue #50)

Leaf-first lemma DAG for the end-to-end auditable loop.  Every accepted node is
a Lean 4 kernel theorem; `pono` (if used) only *proposes* a predicate at the
dashed edge and is outside the TCB.  Frozen contract: `contract.json`;
classification and falsifiers: `G0_novelty.md`.

---

## 0. Fixed inputs (do not renegotiate at Stage 3)

- Source: OpenTitan `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, `prim_arbiter_ppc.sv`
  + `prim_leading_one_ppc.sv`, three-item shim, N=4, DW=32, EnDataPort=0.
- Image: Yosys 0.71+164, 18 cells, SHA-256 `ad9c1233…64d1c`; regeneration
  command in `contract.json` (verbatim; `shimA/` path and `delete t:$scopeinfo`
  are part of the pin).
- Modules: `SilicaMine.Spec.Gen.PrimArbiterPpcN4` (generated),
  `SilicaMine.Spec.YosysPrimArbiterPpc` (link + proofs).
- Headline: `primArbiterPpc_first` (exact statement in `contract.json`).
- Axioms: `[propext, Classical.choice, Quot.sound]` only; no `sorry`, `admit`,
  `native_decide`, custom `axiom`.

---

## 1. Lemma DAG (leaves first)

```
L0  yosys_image_pinned
    (18-cell JSON SHA matches; cell census exact; emitter --check byte-identical)
     |
     +--> L1  gen_step_total
     |        (GState has exactly one 4-bit $adff mask; step/decoded ports total)
     |
     +--> L2  decode_ports
              (req_i bit k = requester k; gnt_o/idx_o/valid_o/ready_i LE decode)
     |
     +--> B1  winner_onehot0  [leaf]
     |        (winner = ppc_out ^ {ppc_out[2:0],0}; kernel by bv_decide/simp, 16 req)
     |
     +--> B2  ppc_out_is_prefix_or  [leaf]
              (ppc_out[i] = OR_{j<=i} arb_req[j]; 16 cases)
     |
     +--> B3  mask_top_closed_def  [leaf]
              (maskTopInv m := ∀ i:Fin 3, m.getLsbD i → m.getLsbD (i+1);
               reachable set = {0000,1000,1100,1110,1111}, enumerated)
     |
     +--> B4  reset_clears_mask  [leaf]
              (gStep s false req ready = gInit, mask = 0000)
     |
     +--> I1  mask_top_step    <- B2, B3
     |        (valid∧ready: mask' = ppc_out<<1; valid∧¬ready: mask'=ppc_out;
     |         else held; all preserve top-closed under hM)
     |
     +--> I2  gnt_onehot0      <- B1
     |        (gnt = winner if ready else 0)
     |
     +--> I3  idx_gnt_agree    <- B1, L2
     |        (req≠0 -> gnt = 1 << idx; kills mut_idx_gnt_mismatch)
     |
     +--> I4  backpressure_lock <- B2, B3
              (req held, valid∧¬ready -> mask'=ppc_out contains the leading one
               -> idx' = idx; kills mut_lock_dropped)
     |
     +--> H   primArbiterPpc_first <- I1, I2, I4
              (headline; one-step, no invariant beyond maskTopInv)

Survivor branch (only if a mutant survives I1–I4):
     S1  distinguishing_trace (concrete state/input/cycle, exact Python replay)
       -> S2  pinned template -> candidate theorem C
          -> [one-step bv_decide/simp]  --closes--> H' (kernel theorem)
          |                             --stuck--> F1 decision node (§3)
          -> [dashed, untrusted] pono mbic3/ic3bits --show-invar -> inv candidate
             -> K1 inv_init, K2 inv_step, K3 inv_prop (kernel re-prove)
                -> S3 always_of_inv -> H' (kernel theorem)

Scale branch (F2, after G4 of H):
     P1  N=8 / EDP=0 (26 cells) + N=4 / EDP=1 (22 cells) images pinned by SHA
       -> P2  model_reduce-style tactic timing/memory vs simp/bv_decide
       -> P3  performance claim included ONLY if a difference is measured.
```

**Leaf-first rule**: Stage 3 may not start B1–B4 until `L0` and the G2 skeleton
typecheck cleanly with `set_option autoImplicit false`.  The mutant theorems
(`I3`, `I4`, `I1` killers) are proved **before** the survivor branch so their
killing witnesses are available to the filter.

---

## 2. Phase mapping and gates

### Phase 1 — Freeze + skeleton (G1/G2)
- Materialise the three shim files and the upstream files under
  `external/opentitan/` (manifest + patch + shim only; upstream tree read-only).
  Regenerate the JSON with the pinned command; refuse a SHA/census mismatch.
- `sketches/Skeleton.lean` outside `SilicaMine/`: frozen signatures for
  `GState`, `step`, `out`, `init`, `maskTopInv`, `onehot0`, and all theorem
  statements above. Typecheck with `lake env lean …`; exit 0 required.
- **Gate G1**: contract lint (no `True`/`False`/`sorry`/`admit` in target
  statement, non-empty `nl_spec`, all hashes present or explicitly PENDING).
- **Gate G2**: skeleton elaborates with `autoImplicit false`.

### Phase 2 — Generated model + first kernel lemma (G3)
- Emit `SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean` from the checked-in JSON;
  `--check` byte-identical; only the 18-cell rules are accepted, no blackbox.
- Prove `L1`, `L2`, `B1`–`B4`, `I1`–`I4`, `H`. First attempt: `simp`,
  `bv_decide`, `omega`, `interval_cases` on 4-bit words (16–256 cases).  No
  pono call in this phase.
- **Gate G3**: `lake build SilicaMine.Spec.YosysPrimArbiterPpc` exit 0;
  zero `sorry`/`admit`/custom `axiom`.

### Phase 3 — Blind-spot loop + F1 decision (G3/G4)
- Extend `scripts/spec_blindspot/` (v2) to the stateful netlist: deterministic
  mutants of the 18-cell JSON, exhaustive trace space over 5 reachable masks ×
  16 requests × 2 ready values (plus 2-cycle traces for the lock), filter by
  “differs from baseline but violates no frozen theorem”, rank by exact
  rationals (`scripts/spec_blindspot/score.py` unchanged), synthesize from
  pinned templates.
- Prove each surviving candidate with the two-tier backend (§3); add the three
  required mutants from `contract.json` to `audit/mutants/` and the reviewer's
  two `indep_*.lean` at Stage 4.
- **Gate G4**: `audit/vacuity.lean` exit 0, 3/3 (+2 independent) mutants killed,
  `scripts/crosscheck/prim-arbiter-ppc.py` passes, axioms within whitelist, and
  `#print axioms` shows no pono-dependent axiom.

### Phase 4 — Scale probe + integration (G5)
- Pin the N=8 and EnDataPort=1 images (26 / 22 cells) with their own SHA-256;
  measure `model_reduce`-style tactic vs `simp`/`bv_decide`.  Apply F2.
- Wire imports into `SilicaMine.lean` and `scripts/check_axioms.lean`; run
  `bash scripts/verify.sh` (exit 0), refresh `lemma_index.py build` and
  `mine_map.py render`, append to `proof_log.jsonl`/`failures.jsonl`.
- **Gate G5**: clean verify, clean worktree removal, committed and pushed.

---

## 3. F1 decision node (frozen)

> Entry: a surviving mutant yields candidate theorem `C` that does **not** close
> at one step with `simp`/`bv_decide` — or, symmetrically, **all** candidates do
> close.

1. **Measure first.** Record `n_one_step` (candidates closed at one step) and
   `n_stuck` (candidates not closed) in `research/logs/proof_log.jsonl` with the
   exact tactic/script versions. This measurement is mandatory even when
   `n_stuck = 0`.
2. If `n_stuck = 0`: **F1 fires.** Do not claim IC3 necessity; publish the
   headline as “one-step auditable blind-spot loop with an *optional* untrusted
   IC3 fallback (not exercised here)”. The paper states the measurement and
   that `GrantShape`/`rtlArbiterInv_step` were already one-step inductive.
3. If `n_stuck > 0`: for each stuck candidate, emit BTOR2 with explicit sort
   ids, run `pono -e mbic3 --show-invar` (10 s probe, then full timeout), fall
   back to `ic3bits`; parse SMT-LIB `INVAR:` into a Lean predicate `inv`.
4. Kernel re-proves `inv_init`, `inv_step`, `inv_prop` with `bv_decide`/`simp`;
   any failure rejects the candidate (no weakening of the theorem statement).
   `always_of_inv` concludes the all-cycles theorem.  `#print axioms` must stay
   within the whitelist.  F3 fires if any output bypasses the kernel or uses
   `native_decide` → reject that route entirely.

---

## 4. Fallbacks

| Risk | Fallback |
| --- | --- |
| Generated emitter rejects 18-cell JSON (unsupported cell) | Keep the netlist as a hand-transcribed but `--check`-validated model; co-sim is evidence only; record the trusted-base change explicitly in the paper. |
| `maskTopInv` too weak for a survivor | Strengthen with the exact reachable set `{0000,1000,1100,1110,1111}` proved as a 5-way `bv_decide` table; do not silently add an ad-hoc hypothesis. |
| pono times out / rejects invariants that promote inputs to state | Try `ic3bits`; if both fail, record F1 for that candidate and keep the candidate unproved (not accepted). No axiom added. |
| EDP=0 makes a datapath mutant unobservable | Replace with the observable `idx_o`/`gnt_o` mismatch mutant (already in `contract.json`); defer the data-path mutant to the EDP=1 extension. |
| F2 (no timing difference) | Drop the performance claim; keep correctness/loop claim; do not vendor ASIClib. |
| Host WIP / build time (~7 min) | Stage 3 uses incremental `lake env lean` on the single module; full `verify.sh` only at G5. |
