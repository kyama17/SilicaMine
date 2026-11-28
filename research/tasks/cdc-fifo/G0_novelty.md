# G0 novelty check: C05 — two-clock FIFO with Gray-coded pointers

- **Task id**: `cdc-fifo`
- **Date**: 2026-11-29
- **Source candidate**: `docs/survey_next_themes.md` C05
- **Original candidate claim**: "For two clock domains and an asynchronous FIFO,
  Gray-pointer single-bit change, non-destructive occupancy and data integrity
  hold at arbitrary relative speed."

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **ENGINEERING** (library / benchmark contribution) |
| Duplicate? | **No** — local check is `CLEAR_TO_MINE`; no Lean 4 two-clock FIFO was found |
| Proceed to G1? | **Yes**, with the explicit non-claims in §5 |
| Kill criterion from the survey | **Not triggered**: the model is an arbitrary interleaving (`Nat → Clock`), not two synchronous clocks and not a fixed rational ratio |

The survey already rates C05 as low-novelty engineering: CDC FIFOs and Gray
pointers are textbook (Cummings, SNUG 2002, is the standard reference).  The
contribution is therefore scoped as *a machine-checked interleaving model plus
its safety and data-integrity proofs*, exactly like the rest of the protocol
library.  No mathematical novelty is claimed.

## 2. Query log

Local registry:

```
python3 scripts/mine_map.py check "CDC asynchronous FIFO Gray code two clock domains" --external
Verdict: CLEAR_TO_MINE (exit 0)
```

Live sources (2026-11-29):

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `"asynchronous FIFO" AND verification`; `"Gray code" AND formalization` | no formal/CICD proof hit (empty result set for the query strings used) |
| Crossref | formal verification asynchronous FIFO clock domain crossing | CDC formal verification is an established engineering topic: e.g. *Conclusive formal verification of clock domain crossing properties*, *A Formal Model of Clock Domain Crossing and Automated Verification of Time-Triggered Hardware* (FMCAD 2007), *Advanced Structural and Semi-Formal Verification Flow for CDC* |
| Local survey | `docs/survey_itp_hardware.md`, `docs/survey_llm_fv_and_approx.md` | CDC FIFO is listed as textbook engineering; no Lean 4 artifact appears in either survey |

## 3. Prior art and the gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| Cummings, *Simulation and Synthesis Techniques for Asynchronous FIFO Design* (SNUG 2002) | Gray pointers, one-bit change, two-flop synchronizers, full/empty tests | Engineering methodology; no machine-checked model or proofs |
| FMCAD 2007 CDC formal model | Model and automated verification of CDC properties | Synchronizer-level property checking, not a Lean 4 FIFO with data integrity |
| Industrial CDC formal flows (Crossref hits) | Structural/formal CDC checks in EDA tools | Tool-specific, closed; not a reusable proof library |
| SilicaMine `Protocol.SyncFifo` | Single-clock FIFO, valid/ready, data integrity | One clock domain; no CDC, no Gray pointer |
| SilicaMine `Protocol.*` | Skid buffer, RR arbiter, AXI4-Lite, TileLink-UL | Same single-`Nat` time base as `SeqCircuit` |

## 4. What the survey's kill criterion rules out

The survey says: abort if the model can only handle "both clocks synchronous"
or "a fixed rational ratio", because then the CDC content disappears.  The
model here is a *schedule* `Nat → Clock` with no constraint on the number of
consecutive ticks per domain, so every relative speed and every stutter is
included; `time_split` proves the two local times still partition global time.
No assumption on a ratio appears in any statement.

## 5. Re-scoped claim (what is actually frozen)

Proved in `SilicaMine/Protocol/CdcFifo.lean`:

1. `gray_inj_on` — Gray coding is injective on `[0, 2^W)`;
2. `gray_step_oneBit` — consecutive codes differ in exactly one bit;
3. `sample_old_or_new`, `grayDecode_sample` — a sample that can only be
   corrupted in that one bit decodes to the old or the new pointer;
4. `sampled_pointer_conservative` — such a sample never runs ahead of the true
   pointer;
5. `time_split` — arbitrary interleaving of the two domains;
6. `no_overflow`, `no_underflow` — for every schedule the occupancy stays
   within the depth and no pop occurs on an empty FIFO;
7. `pops_prefix`, `kth_pop` — the emitted sequence is a prefix of the accepted
   writes, and the `k`-th pop is the `k`-th input, independent of the schedule.

## 6. Explicit non-claims

- Pointers are `Nat`, so **wrap-around is not modelled**.  A `BitVec W` version
  would need the modular comparison lemmas; `gray_inj_on` is already stated on
  `[0, 2^W)` so the finite-range part is in place.
- The two-flop synchronizer is *not* a stateful circuit in this module: its
  effect is the hypothesis that a sample differs from the old code in at most
  the changing bit.  That hypothesis is exactly what `sample_old_or_new` turns
  into "old or new pointer", which is the deterministic abstraction of
  metastability used by the engineering literature.
- Payloads are an arbitrary type and the memory is a ghost list (`pushed` /
  `pops`); dual-port RAM indexing is not modelled.
