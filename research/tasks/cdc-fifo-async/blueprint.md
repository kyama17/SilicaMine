# Blueprint — `cdc-fifo-async` (issue #58)

Leaf-first lemma DAG for the RTL-derived CDC safety contract. Every accepted
node is a Lean 4 kernel theorem; Yosys, the emitter and the Python cross-check
are outside the TCB. Frozen inputs: `contract.json`; classification, falsifiers
and the F1/F2/F3 dispositions: `G0_novelty.md`.

---

## 0. Fixed inputs (do not renegotiate at Stage 3)

- Source: OpenTitan `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, two-item shim
  (`prim_flop_2sync` minimal two-flop stub `8b4b6368…04cd`, plus the unchanged
  `vbits` stub `121c9e80…d920`), `Depth=4, Width=8`, `PTR_WIDTH=3`, 59-cell
  JSON SHA `290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08`.
  The JSON and shim file must be checked in verbatim at G3; no re-elaboration
  with a different Yosys or directory layout.
- Frozen reusable base: `Protocol.CdcFifo` (`65237bea…`), `Protocol.CdcLatency`
  (`39e077b9…`), `Spec.YosysPrimFifo` (`8f6e31c9…`),
  `Spec.PrimFifoObservables` (`23378361…`), `shim/prim_util_pkg.sv`
  (`121c9e80…`). Additive reuse, no signature/hash changes.
- New modules authored at G3: `SilicaMine.Spec.Gen.PrimFifoAsyncD4W8`
  (emitted), `SilicaMine.Spec.PrimFifoAsyncModel` (hand model + `resolve`),
  `SilicaMine.Spec.CdcFifoAsync` (link + headline theorems). Split only along
  these boundaries if the host OOMs; statements are frozen.
- Headline layers L1/L2/L3 with exact statements in `contract.json`; first
  lemma `primFifoAsync_bin2gray_roundtrip`.
- Axioms `[propext, Classical.choice, Quot.sound]`; no `sorry`, `admit`,
  `native_decide`, custom `axiom`, or changed hypotheses.
- **F1 partially fired**: Gray arithmetic is demoted to a supporting lemma;
  there is no proof-method necessity claim. `resolve` remains an explicit
  semantic premise. **F2 is a live decision node** (§4). **F3 is a hard reject**.

---

## 1. Lemma DAG (leaves first)

```
R0  pinned image + frozen hashes [leaf]
    (59-cell JSON SHA, two shim hashes, four frozen Lean hashes, no patched SV)
    |
    +--> G1  netlist conversion closed forms [leaf, from the JSON]
    |        dec2gray/gray2dec at PTR_WIDTH=3; $xor/$mux/$sub cells;
    |        copied by the emitter into the generated module, not hand-edited
    |
    +--> G2  primFifoAsync_conversion_matches_protocol <- R0, G1
    |        (decide over 8 inputs: netlist forms == Protocol.CdcFifo.gray/grayDecode)
    |
    +--> R1  primFifoAsync_bin2gray_roundtrip        <- G2 (FIRST LEMMA)
    |        (Fin 8 -> BitVec 3 -> Fin 8; grayDecode_gray is reused)
    |
    +--> R2  primFifoAsync_gray_hamming_le_one       <- G2
             (all 8 cyclic steps, including 7->0 wrap, popcount = 1)

M0  hamming / resolve definitions [leaf]
    hamming a b := (a ^^^ b).popcount
    resolve g_old g_new mask := (g_old &&& ~~~mask) ||| (g_new &&& mask)
    |
    +--> M1  primFifoAsync_resolve_holds_old_or_new <- M0
    |        (h : hamming g_old g_new ≤ 1; 8*8*8 = 512 decide cases;
    |         NOT a novelty claim — F1 demotion, but the premise is required)
    |
    +--> M2  primFifoAsync_no_ghost_pointer         <- M0, M1
             (specialize g_new = g ^^^ (1 <<< k.val))

T0  AsyncState / asyncRun [leaf]
    two clocks Clock.writer / Clock.reader; wptr,rptr : Fin 8;
    rsync,wsync : BitVec 3; mem : Fin 4 -> BitVec 8; pops : List (BitVec 8)
    |
    +--> T1  sync stage update <- T0, M1, R2
    |        next_stage := resolve old new mask, admitted only under
    |        hamming old new ≤ 1 (R2 supplies it for Gray pointers)
    |
    +--> T2  primFifoAsync_stale_invariant <- T0, T1
    |        stale p sync := exists k ≤ 2, sync = p - k (mod 8);
    |        induction on t with time_split from Protocol.CdcFifo
    |
    +--> T3a primFifoAsync_full_conservative  <- T2
    |        (full flag compares wptr with decoded wsync ^ 4; occ ≤ 4)
    +--> T3b primFifoAsync_empty_conservative <- T2
    |        (empty flag compares rptr with decoded rsync; occ ≤ 2)
    |
    +--> T4  data integrity / kth_pop <- T2, T3a, T3b
             (transfer to Protocol.CdcFifo.kth_pop through the abstraction map;
              no new FIFO mathematics, wrappers only)

Audit branch (G4, after T4 compiles):
    V1  three vacuity traces (idle / write-burst across wrap / stale read burst)
    MUT1 mut_gray_removed          -> killed by R1/R2/M2 (ghost 2 at 3->4)
    MUT2 mut_2sync_single_stage    -> killed by T2 (stale k ≤ 2 violated)
    MUT3 mut_stale_premise_broken  -> killed by T3a/T3b (future synced pointer)
    I1  reviewer-authored indep_*.lean (Stage 4, contract only, >= 1)
    C1  scripts/crosscheck/cdc-fifo-async.py: stdlib replay + F2 switch,
        sabotage must fail
```

**Leaf-first rule**: R0 and the G2 skeleton must typecheck before R1–R2 are
attempted. R1/R2 precede M1/M2: the RTL Gray fact is established before it is
used as the resolution premise. T0–T2 precede T3/T4: stale before flags before
data integrity. Audit nodes start only after T4 builds cleanly.

---

## 2. Phase mapping and gates

### Phase 1 — Freeze + skeleton (G1/G2)
- Verify every `frozen_hashes` byte-for-byte; check in the shim and JSON with
  the pinned SHA; refuse a mismatch (no silent re-pin).
- `research/tasks/cdc-fifo-async/sketches/Skeleton.lean` (outside `SilicaMine/`)
  carries the frozen signatures for R1/R2, M1/M2, T2/T3a/T3b/T4 with
  `set_option autoImplicit false`.
- **Gate G1**: contract lint — no `True`/`False`/`sorry`/`admit` in target
  statements, non-empty `nl_spec`, all hashes present, F1/F2/F3 frozen.
- **Gate G2**: `lake env lean research/tasks/cdc-fifo-async/sketches/Skeleton.lean`
  exits 0.

### Phase 2 — L1 first lemma (G3)
- Add the emitter mode for the 59-cell JSON; emit `Gen.PrimFifoAsyncD4W8`.
- Prove G2, R1, R2 with plain `decide`; reuse `grayDecode_gray` and
  `gray_step_oneBit` from the frozen `Protocol.CdcFifo`.
- Record the exact case counts in `research/logs/proof_log.jsonl`.
- **Gate G3a**: emitted module + `Spec.PrimFifoAsyncModel` build, zero
  `sorry`/`admit`/`native_decide`/custom axiom.

### Phase 3 — L2 + L3 (G3)
- Prove M1/M2, then T0/T1/T2, T3a/T3b, T4. Do **not** add hypotheses to the
  frozen statements; if `decide` over the async state blows up, prove a
  reachable-state table first and enumerate that set instead.
- Transfer to `Protocol.CdcFifo.kth_pop` via wrappers only; the frozen file is
  untouched.
- **Gate G3b**: all three new modules build; `#print axioms` inside whitelist.

### Phase 4 — Adversarial audit (G4)
- `audit/vacuity.lean`: the three concrete two-clock traces from `contract.json`.
- `audit/mutants/`: three named mutants must all FAIL `lake env lean`;
  Stage 4 adds >= 1 `indep_*.lean` written from `contract.json` alone.
- `scripts/crosscheck/cdc-fifo-async.py`: stdlib replay of the conversion,
  resolve and three traces; the F2 deterministic-simulation switch is run and
  its result recorded; the sabotage switch must make it fail.
- **Gate G4**: `python3 scripts/audit_runner.py research/tasks/cdc-fifo-async
  --require-independent-mutants 1` passes (vacuity + 3/3 + independent + crosscheck).

### Phase 5 — Integration (G5)
- Wire imports in `SilicaMine.lean` and `#print axioms` in
  `scripts/check_axioms.lean`; run `bash scripts/verify.sh` (exit 0);
  `python3 scripts/lemma_index.py build`, `python3 scripts/mine_map.py render`
  and append `proof_log.jsonl`. Paper 7 gets a v1.1-style section only.
- **Gate G5**: clean verify, clean worktree removal, committed and pushed to
  `origin/main`.

---

## 3. F1 decision node

F1 is **partially fired** and must not be re-litigated at G3:

- Keep: R1/R2/M1 as ordinary `decide` facts over 8 or 512 cases; document the
  counts as evidence, not as a contribution.
- Drop: any wording about the *necessity* of a particular proof method or the
  novelty of Gray arithmetic / no-ghost-by-decide.
- Retain: `resolve` as an explicit premise. The binary mutant's ghost codes are
  semantic (6 of 8 masks at the 3->4 wrap), so removing the premise would make
  the killer mutant unstatable, not merely harder to prove.

If a Stage 3 miner claims F1 fully fired (i.e. wants to remove `resolve`),
escalate to the Foreman: that is a contract change and requires a new G0.

---

## 4. F2 decision node (live at G3)

Run the pinned deterministic two-clock replay in the stdlib crosscheck and
record the result next to the mutant audit:

- **Not killed** (expected from the G0 probe): keep the headline differentiation
  “deterministic simulation passes, nondeterministic resolution kills” and cite
  the concrete witness `resolve 3 4 1 = 2`.
- **Killed**: F2 fires. Drop the differentiation sentence from the headline,
  G0 note, contract and paper; keep the artifact as an RTL-link + audit
  contribution only. Do not hide the deterministic witness.
- Either way, MUT1 must still be killed by M2 in the kernel audit; F2 changes
  the *claim*, not the acceptance condition.

A downstream variant: the upstream `prim_generic_flop_2sync` has a
`SIMULATION`-only `prim_cdc_rand_delay`. A replay that enables that branch is
**not** a clean deterministic simulation; label it explicitly if used.

---

## 5. F3 reject node

Any of the following at G3/G4 rejects the affected theorem and triggers a
Foreman/Geologist escalation, never a silent patch:

- analog convergence/MTBF/probability wording in theorem statements or paper;
- `native_decide`, an axiom outside `[propext, Classical.choice, Quot.sound]`,
  `sorry`/`admit`;
- a weakened premise: replacing `hamming ≤ 1` with a stronger hypothesis,
  changing `stale k ≤ 2`, or adding a precondition to the frozen statements.

---

## 6. Fallbacks

1. **Emitter cannot recognize `$memrd`/`$memwr_v2`**: keep the 59-cell JSON
   pinned and prove L1/L2 at the netlist *conversion* cone only; represent the
   storage by a frozen `mem : Fin 4 → BitVec 8` table in `AsyncState`. Do not
   fall back to the `Depth=2` 45-cell image (different Gray path).
2. **`decide` over AsyncState too costly**: prove a reachable-state lemma first
   (`occ ≤ 4`, `stale k ≤ 2`) and enumerate only reachable states; keep the
   theorem statements unchanged.
3. **Round-trip closed forms disagree with `Protocol.CdcFifo.gray`** (unexpected:
   G0 replay shows the same sequence `0,1,3,2,6,7,5,4`): stop and re-open G0;
   do not adjust the pin or the abstraction silently.
4. **Mutant survives**: the specification is too weak. Add the missing
   kernel-checked protocol theorem inside the three frozen headlines (no new
   axioms/premises), or demote the artifact to an engineering note and record
   the survivor in `research/logs/proof_log.jsonl`.
5. **F2 fires and F1 fully fires together**: no differentiation remains; close
   the task as a REFORMALIZATION note appended to `research/tasks/cdc-fifo/`
   and notify the issue before Stage 4.
