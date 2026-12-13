# G0 Novelty Report — issue #79: journal recovery with nondeterministic crash

- Task directory: `research/tasks/journal-crash-recovery/`
- Stage: G0 (novelty gate), agent: Stage 2 novelty subagent
- Date: 2026-12-13
- Source issue: https://github.com/kyama17/SilicaMine/issues/79

## Decision: **KILL** — do not mine

The candidate theme (`journal_recovery_preserves_committed`) is KILLED at G0 by
**kill criterion (ii)**, verified by direct experiment below: the intended theorem
closes by `simp` **without using the pending-drop crash transition**, and the
Stage-1 falsifier mutant (crash that *keeps* pending) is **not killed**. The
proposition is a tautology of the model construction, not a crash-semantics lemma.

Per the G0 protocol, **no `contract.json` and no `blueprint.md` are created**. This
document is the sole deliverable. Classification is downgraded from Stage 1's
conditional `REFORMALIZATION / artifact extension` to `DUPLICATE / engineering
note` (no artifact worth a mining task). `docs/novelty_ledger.md` is
controller-owned and was NOT touched.

## 1. The intended claim (one sentence, now refuted)

> In a minimal crash model `Log α := {committed, pending, applied}`, an explicit
> nondeterministic `crash` that drops `pending` cannot make recovery lose the
> `committed` log: `s.committed ⊆ (recover (crash s)).applied`, with recovery
> folding `committed` into `applied`.

## 2. Decisive feasibility probe (kill criterion ii)

Temporary probe files under `/tmp/opencode/` (NOT in the repo), run read-only from
the main checkout:

```
cd /home/yamamoto/SilicaMine
lake env lean /tmp/opencode/journal_probe.lean      # combined
lake env lean /tmp/opencode/p_T1.lean               # T1 intended
lake env lean /tmp/opencode/p_T2.lean               # T2 no crash
lake env lean /tmp/opencode/p_T3.lean               # T3 falsifier mutant
```

Model under probe (`set_option autoImplicit false`, universe `u`):

```lean
structure Log (α : Type u) where
  committed : List α
  pending   : List α
  applied   : List α
def crash {α} (s : Log α) : Log α := { s with pending := [] }         -- real: drops pending
def recover {α} (s : Log α) : Log α :=
  { s with applied := s.committed ++ s.applied, pending := [] }        -- fold committed -> applied
```

| Case | Statement | Tactic | Result |
| --- | --- | --- | --- |
| T1 intended | `s.committed ⊆ (recover (crash s)).applied` | `simp [crash, recover]` | **exit 0**, closes |
| T2 no crash (kill ii) | `s.committed ⊆ (recover s).applied` | `simp [recover]` | **exit 0**, closes — crash predicate is dead |
| T3 falsifier mutant | `s.committed ⊆ (recover (crash_keeps s)).applied`, `crash_keeps s := s` | `simp [crash_keeps, recover]` | **exit 0**, closes — pending-drop mutant NOT killed |
| T4 clears-committed | `s.committed ⊆ (recover (crash_clear s)).applied`, `crash_clear s := {s with committed := []}`, `h : committed ≠ []` | `simp [crash_clear, recover]` | exit 1, unsolved goal `s.committed ⊆ s.applied` — this mutant is killed, but only by the immutability of `committed`, not by crash semantics |

Exact combined-probe output excerpt (the only error is T4):

```
/tmp/opencode/journal_probe.lean:42:66: error: unsolved goals
⊢ s.committed ⊆ s.applied
/tmp/opencode/journal_probe.lean:46:57: warning: Variable name `h` is not explicitly referenced.
EXIT=1
```

Isolated exits: `T1_EXIT=0`, `T2_EXIT=0`, `T3_EXIT=0`.

**Conclusion:** T2 proves the crash transition is irrelevant, T3 proves the
Stage-1 falsifier ("crash keeps pending" mutant must be killed) fails. Criterion
(ii) fires. T4 shows the only mutant that dies does so because `committed` is an
immutable field — which is precisely the circularity/vacuity problem, not a
substantive result.

## 3. Circularity check (kill criterion iii)

`committed` is NOT defined as "whatever survives recovery" — in the probe it is
a primitive immutable field and `recover` *reads* it. This avoids literal
circularity, **but it is the source of the triviality**: preservation is
guaranteed by the definition of `recover` (`applied := committed ++ applied`),
not by any crash law. Making it non-trivial would require recovery to
reconstruct `committed` from a lossy crash state, at which point `committed`
becomes "whatever recovery salvages" — exactly the forbidden circular
definition. The theme is trapped between triviality and circularity; both horns
are kill-worthy.

## 4. Exact query log (from Stage 0/1, 2026-12-13, live APIs)

- arXiv API: `all:"Crash Hoare"` 0; `all:FSCQ` 1;
  `all:"crash consistency" AND all:"persistent memory"` 18;
  `all:"crash consistency"` 35; `all:journaling AND all:"file system"` 4;
  `all:"persistent memory" AND all:"formal verification"` 0;
  `all:NVMe AND all:"persistence protocol"` 0; `all:RVWMO` 1;
  `all:CXL AND all:coherence AND all:formal` 2. **Final batch of 4 queries =
  HTTP 429** (skipped — bounded negative evidence, not absence proof).
- arXiv abs VERIFIED: `2410.15908`, `2003.04892`, `2011.15013`, `2012.06086`,
  `2406.09649`, `2504.17554`, `1810.02904`, `2204.03289`, `1710.04259`,
  `2304.03714`.
- OpenAlex: `crash consistency formal verification Lean Coq` 121;
  `persistent memory formal verification crash consistency` 6438 (Spirea
  `W4387674148`, Memento `10.1145/3591232`, Towards Verifying Crash Consistency
  `10.1145/3763077`); `RVWMO formal memory model` 23;
  `CXL.mem coherence formal verification` 12.
- Crossref: CrashHoare/FSCQ DOI `10.1145/2815400.2815402` confirmed; RVWMO exact
  DOI UNVERIFIED.
- GitHub API + raw README: `mit-pdos/perennial` branch `lean` (Lean 4 + iris-lean,
  `Crash`, `RealCrashNsteps`, `goose_crash_adequacy`, toy FS `crash_safety`, and an
  explicit warning against `bv_decide`/`native_decide`); `substratum-labs/harmonia`
  (Lean 4, inductive invariants, forward simulation, **durable/volatile state
  with crash recovery**, `fenced_commit_safety`).
- Local `mine_map` re-run this stage:
  `python3 scripts/mine_map.py check "journal_recovery_preserves_committed"`
  → `CLEAR_TO_MINE (exit 0)` both with and without `--external`. This only means
  no registry/worktree name collision — it is NOT a global novelty proof.
- Local lemma index re-check: real names `invariant_holds`
  (`SilicaMine/Core/Circuit.lean`, sha256 of full file
  `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b`),
  `pushed_len_mono` (`SilicaMine/Protocol/CdcLatency.lean`), `pushed_ok_step`
  (`SilicaMine/Protocol/CdcFifo.lean`), `approxRefines_trans`,
  `LatencyRefines`, `CostRefines` — all synchronous-prefix / timing lemmas;
  **no crash-recovery lemma exists** in the index.

**Stage-1 correction carried forward:** Stage 0's "Lean 4 examples not found" was
WRONG. Perennial `lean` and harmonia DO formalize crashes in Lean 4 (API-verified
above). The exact lemma name and the "journal/mapping-table recovery" object were
not hit in searchable indices (negative evidence only).

## 5. Prior-art table (~11 verified works)

| Work | Source / status | Relevance | Bearing on novelty |
| --- | --- | --- | --- |
| FSCQ / CrashHoare (`10.1145/2815400.2815402`) | Crossref VERIFIED | Coq CHL: crash condition + recovery procedure; `log_recover` idempotent | Journal recovery already formalized in Coq — direct prior art |
| Spirea (`10.1145/3622820`) / durable opacity (`2011.15013`) | Crossref / abs VERIFIED | CSL for weak PM; durable extension + refinement | Durable-state crash reasoning formalized |
| Flashix (`10.1007/978-3-030-76020-5_14`) | Crossref VERIFIED | KIV concurrent crash-safe FS | Independent crash-safe FS formalization |
| CertiFlash (`2609.10347`) | abs VERIFIED | Rocq FTL as deterministic state machine + global invariant, refinement to block device; **no crash events** | Adjacent, but our claim is not about FTL |
| CrashLang (`10.1145/3763077`) | Crossref VERIFIED | Trace with crash events; Def 6.2 realizable trace, Thm 6.3 trace induction; **null recovery** | Trace-induction shape is prior art; our "recovery" is different but not headline novel |
| GoJournal / Argosy (`10.1145/3314221.3314585`) | PDF / DOI VERIFIED | Coq/Perennial journaling (pre/post/crash conditions, idempotent recovery); WAL over replicated disk recovery refinement | Closest match — Coq journaling recovery already done |
| Perennial-lean (`mit-pdos/perennial` branch `lean`) | GitHub API + raw README VERIFIED | Lean 4 + iris-lean: `Crash`, `RealCrashNsteps`, `goose_crash_adequacy`, `crashfs` `crash_safety` | Lean 4 crash formalism exists; exact lemma not hit |
| harmonia (`substratum-labs/harmonia`) | GitHub API + README VERIFIED | Lean 4 state machine, inductive invariants, forward simulation, durable/volatile state, `fenced_commit_safety` | Lean 4 crash-recovery library exists |
| Robust NVM / Memento (`10.1145/3591232`) | OpenAlex VERIFIED | Crash-consistent NVM specification | Methodological prior art |
| RealityCheck (`2003.04892`) / C11-Isabelle (`2004.02983`) / ACL2 (`1406.1563`) | abs VERIFIED | Memory-model litmus formalization | Context only (rejected candidate 5) |
| Formalising CXL Cache Coherence (`2410.15908`) | abs + DOI VERIFIED | Direct prior art for rejected candidate 4 | Context only |

Classification: **DUPLICATE / engineering note** at G0 (downgraded from
Stage 1's conditional `REFORMALIZATION / artifact extension`). There is no
mathematical novelty and no remaining engineering certainty worth mining once
the pending-drop transition is shown irrelevant.

## 6. Four kill criteria — status

1. Same Lean 4 claim already exists. **NOT TRIGGERED** (exact lemma name not hit;
   Perennial-lean / harmonia are close but distinct).
2. Closes by `simp` without the pending-drop crash transition. **TRIGGERED —
   decisive** (T1/T2/T3 all exit 0; falsifier mutant not killed).
3. `committed` defined circularly as "whatever recovery survives". **NOT
   LITERALLY TRIGGERED**, but the immutability of `committed` makes the theorem
   true by construction — the vacuity horn (see §3).
4. Paraphrase of CHL / CrashLang trace induction. **NOT TRIGGERED as headline**
   (already scoped as REFORMALIZATION), and moot after criterion (ii) fires.

## 7. Strict boundaries vs. other tasks

- **#8 (ECC-retry)**: KILL already recorded; no overlap — ECC retry is a
  code-retry refinement, not crash recovery.
- **#27 (deadline/cost)**: timing/cost refinement; disjoint from persistence.
- **Paper 3 (CdcFifo / CdcLatency)**: provides only the synchronous prefix lemmas
  (`pushed_len_mono`, `pushed_ok_step`); recovery itself would be new induction —
  but the induction is trivial here, so no reuse is justified.
- **#70 / #73 / #74 (X-shadow, timing, etc.)**: disjoint artifacts; no shared
  definitions.
- **rtllink / Yosys link**: RTL-level; no crash semantics.

## 8. Out of scope (even had it survived)

No NAND/FTL timing, no full FTL implementation, no `bv_decide`/`native_decide`
(both Perennial-lean README and our toolchain convention forbid them in the
claim), no publication (no arXiv version, no Zenodo deposit, no external posting
without explicit user approval), no edit to frozen definitions/theorems, no
label/issue/PR writes, no commit or push.

## 9. Controller handoff note

Stage 2 recommends the controller mark issue #79 `stage:done` (or `status:blocked`
with a KILL note) without advancing to `stage:3-mining`. No contract, no skeleton,
no mutants, no crosscheck were produced. The probe files remain only in
`/tmp/opencode/` and are outside the repository.
