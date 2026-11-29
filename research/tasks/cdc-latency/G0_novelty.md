# G0 novelty check: `cdc-latency` — end-to-end latency of a two-clock FIFO under a bounded reader gap

- **Task id**: `cdc-latency` (issue [#7](https://github.com/kyama17/SilicaMine/issues/7))
- **Date**: 2026-11-29
- **Source**: issue #7 "[theme] CDC FIFO の end-to-end 潜時・スループット"
- **Stage-1 survey**: [issue comment 7250437140](https://github.com/kyama17/SilicaMine/issues/7#issuecomment-7250437140)
- **Model base**: `SilicaMine/Protocol/CdcFifo.lean`
  (SHA-256 `65237beafd6219e55e0a9ad3b14352234e3a13a3ee08a565acf7e974f402be30`)
- **Relation layer**: `SilicaMine/Core/LatencyRefinement.lean` (`LatencyRefines`)

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (engineering / systems contract) |
| Duplicate? | **No** — no machine-checked latency theorem for an arbitrary-interleaving two-clock FIFO was found (§3) |
| Mathematical novelty | **None claimed**: the inequality is the discrete rate-latency (gap) server bound of network calculus, specialised to a FIFO |
| Artifact novelty | (i) a **machine-checked** `delay ≤ depth·P − 1` for a two-clock FIFO with *arbitrary* interleaving and a bounded reader gap; (ii) the **sharpness witnesses** (1 at `depth=1,P=2`; 5 at `depth=2,P=3`) and the exact sharpness region (`P ≥ 3`); (iii) the **impossibility** theorem: with no gap hypothesis no depth-only bound exists; (iv) the `P = 2` refinement `delay ≤ 1`, which shows the headline constant is *not* uniformly sharp |
| Proceed to Stage 3? | **Yes**, with the non-claims in §8 |
| Kill criterion (§9) | **Not triggered** — the bound is not a restatement of `occupancy ≤ depth` (§6.1) and it is unprovable without the gap hypothesis (§6.3) |

The Stage-1 question was whether anything survives once average clock-speed
arguments are discarded.  It does: the minimal assumption is a **bounded gap**
on the reader clock, and under it the FIFO delay has a sharp per-item bound that
is strictly stronger than the safety invariant the repository already has.  The
result is a re-formalisation, not new mathematics, and the claim is scoped as
such.

## 2. Query log (2026-11-29)

| # | Source | Query | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check … --external` | `CDC FIFO bounded gap end-to-end latency sharp bound` | `SIMILAR_EXISTS`; related: `proto_cdc_fifo`, `proto_sync_fifo`, `approx_systolic`, `approx_mxfp8_systolic`, `approx_mx_scale_gap` — all safety/Gray-code or approximation-error, **none has a timing theorem** |
| 2 | arXiv API | `all:"CDC FIFO"` | 1 hit: `1910.04907` (metastability-resilient SFQ synchroniser FIFO) — device/synchroniser, no bound |
| 3 | arXiv API | `all:"asynchronous FIFO" AND all:"latency"` | **0 hits** |
| 4 | arXiv API | `all:"clock domain crossing" AND all:"FIFO"` | 5 hits: SFQ FIFOs, LLM coverage closure, SPI readout, `2604.05983` (Arch HDL: CDC *typing*, no timing theorem) |
| 5 | arXiv API | `all:"latency insensitive" AND all:"formal"` | 2 hits: `2102.06326` (model checking of LI deadlock/input validity), `2401.02570` (latency-abstract interfaces) — qualitative, no quantitative bound |
| 6 | arXiv API | `all:"network calculus" AND all:"formal"` | 5 hits, none formalising a FIFO state machine or a CDC FIFO |
| 7 | OpenAlex | `CDC FIFO end-to-end latency formal` | store-and-forward CDC packet transmission (2019), CDC verification flow (2024), AXI bandwidth note (2025) — none a theorem |
| 8 | OpenAlex | `asynchronous FIFO latency bound proof assistant` | unrelated (distributed algorithms, async circuits with relative timing) |
| 9 | OpenAlex | `clock domain crossing FIFO throughput theorem` | `2603.03470` *Bisynchronous FIFOs and the FITO Category Mistake* (**survey**, argues bisynchronous FIFOs are a silicon-proven existence proof; no timing theorem), `Liquid Clocks` (2015, refinement types for stream functions — no CDC FIFO bound) |
| 10 | Crossref | DOIs `10.1007/978-3-642-39634-2_37`, `10.1109/wfcs.2008.4638728`, `10.1109/43.945302`, `10.1007/3-540-48683-6_13` | resolved; titles/venues match §3 |
| 11 | GitHub code search | `CdcFifo` | 441 hits, all Verilog/VHDL/Scala/C — **no Lean/Coq/Isabelle timing statement** |
| 12 | GitHub code search | `clock domain crossing language:Lean` | 78 hits (`atlas-lean` circuit-delay files, `obend` HDL) — none a CDC FIFO or a scheduler-indexed latency bound |
| 13 | GitHub code search | `cdcStep`, `ReaderGap` | 217 / 1288 hits, all unrelated (databases, web apps) |
| 14 | GitHub (Sparkle) | tree + `Sparkle/Verification/CDCProps.lean`, `Sparkle/Library/Queue/QueueProps.lean`, `Sparkle/Library/Queue/SyncFIFO.lean` | theorem lists inspected: occupancy/underflow/rollback/index-isolation only (§3.4) |
| 15 | GitHub code search | `FIFO repo:isabelle-prover/mirror-afp-devel` | 154 hits, all data structures (`Collections/ICF/impl/Fifo.thy`, `Prpu_Maxflow`, `TLA/Buffer`) — **no CDC/timing entry** |

## 3. Prior art

### 3.1 Closest work

| Work | Venue / year | id | What it gives | What is still missing |
| --- | --- | --- | --- | --- |
| Mabille, Boyer, Fejoz, Merz, *Towards Certifying Network Calculus* | ITP 2013 | `10.1007/978-3-642-39634-2_37` | Isabelle/HOL: min-plus algebra, arrival/service curves, **delay upper bounds proved in a proof assistant** | continuous time, curve-based; no FIFO state machine, no clock schedule, no CDC. Does not contain a `depth·P − 1` statement |
| *Tightening end to end delay upper bound for AFDX network calculus with rate latency FIFO servers* | WFCS 2008 | `10.1109/wfcs.2008.4638728` | the rate-latency **FIFO server** end-to-end delay bound, i.e. the analytic ancestor of our inequality | analysis only, continuous time, no machine check, no hardware/clock-domain model |
| Boyer et al., *Improved delay bound for a service curve element with known transmission rate* | arXiv 2019 | `1905.04956` | sharpening of FIFO delay bounds — the research area is active | same: analysis, not a formalised state machine |
| Carloni, McMillan, Sangiovanni-Vincentelli, *Latency Insensitive Protocols* / *Theory of LID* | CAV 1999 / IEEE TCAD 2001 | `10.1007/3-540-48683-6_13`, `10.1109/43.945302` | latency-insensitive equivalence, throughput preservation | synchronous shell only, no CDC, no machine-checked quantitative bound |
| Cummings, *Simulation and Synthesis Techniques for Asynchronous FIFO Design* | SNUG 2002 | no DOI | Gray pointers, two-flop synchroniser, design rules | no bound, no proof (MTBF heuristics) |
| Sparkle (Lean 4 HDL), `Verification/CDCProps.lean` + `Library/Queue/QueueProps.lean` | GitHub, 2026 | `Verilean/sparkle` | 12 CDC theorems: `spsc_no_overflow`, `spsc_no_underflow`, `push_preserves_nonempty`, `pop_frees_space`, `rollback_guarantee`, `consume_preserves_write_idx`, … | **safety only** — occupancy bounds, rollback, index isolation. No scheduler, no latency/throughput statement (theorem list checked, query 14) |
| *Bisynchronous FIFOs and the FITO Category Mistake* | arXiv 2026 | `2603.03470` | survey of Chapiro/Cummings/Chelcea–Nowick/STARI/NVIDIA pausible clocks | a survey; explicitly historical, no timing theorem |
| Arch HDL | arXiv 2026 | `2604.05983` | compile-time CDC *typing* | type-level discipline, no cycle bound |

### 3.2 What the search establishes

- The **inequality** is not new: it is the discrete, FIFO-specialised rate-latency
  server bound (Cruz 1991; Le Boudec–Thiran network calculus; WFCS 2008 for the
  FIFO server variant).  We therefore make **no** mathematical novelty claim.
- The **machine-checked artefact** is new as far as these queries reach: Lean,
  Coq and Isabelle (incl. AFP) appear to contain no end-to-end latency theorem
  for a two-clock FIFO with an explicit scheduler hypothesis, and the only
  formal CDC FIFO development we found (Sparkle, and this repository's own
  `CdcFifo.lean`) proves safety only.
- The two facts that carry the claim are therefore (i) the exact hypothesis
  (`ReaderGap`), without which the statement is **false** (§6.3), and (ii) the
  exact sharpness region (`P ≥ 3`, with `P = 2` collapsing to delay ≤ 1, §6.2).

## 4. Frozen model

Reuse `SilicaMine/Protocol/CdcFifo.lean` verbatim (frozen by hash in
`contract.json`):

```lean
inductive Clock | writer | reader
structure CdcState (α : Type) where
  pushed : List α      -- accepted writes, oldest first
  pops   : List α      -- emitted reads, oldest first
def cdcStep (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) (t : Nat) (s : CdcState α) : CdcState α
def cdcRun  (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) : Nat → CdcState α
```

Semantics (unchanged): on a writer step the next input is accepted iff
`pushed.length - pops.length < depth`; on a reader step the oldest pending value
is emitted iff one exists.  `inp` is indexed by `pushed.length`, so the accepted
writes are exactly `inp 0, inp 1, …` and `kth_pop` identifies item `k` with
`inp k` — **no item identity is lost even though blocked writes are silently
discarded**.  Consequently the frozen model needs **no `drops` counter** for a
latency statement, and the throughput companion below is stated about *accepted*
writes (see §8).

New definitions (all in `SilicaMine/Protocol/CdcLatency.lean`):

```lean
/-- Every `P` consecutive global steps contain at least one reader tick.
This is the discrete rate-latency (gap) hypothesis; it replaces any assumption
on the average ratio of the two clocks. -/
def ReaderGap (sched : Nat → Clock) (P : Nat) : Prop :=
  ∀ s, ∃ t', s ≤ t' ∧ t' < s + P ∧ sched t' = Clock.reader

/-- Number of accepted-but-unread values. -/
def occupancy {α : Type} (s : CdcState α) : Nat := s.pushed.length - s.pops.length

/-- `DelayLe depth sched inp t k Δ`: the write accepted at step `t` (item `k`)
has been emitted by the state after `t + Δ + 1` steps, i.e. its end-to-end
delay is at most `Δ` global steps. -/
def DelayLe {α : Type} (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k Δ : Nat) : Prop :=
  k + 1 ≤ (cdcRun depth sched inp (t + Δ + 1)).pops.length

/-- The least such `Δ` (noncomputable, total on the hypothesis that a bound exists). -/
noncomputable def delay {α : Type} (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k : Nat) (h : ∃ Δ, DelayLe depth sched inp t k Δ) : Nat := Nat.find h

/-- `k` writer ticks then one reader tick, period `k+1` (sharpness family and
concrete witnesses). -/
def blockSched (k : Nat) : Nat → Clock :=
  fun t => if t % (k + 1) = k then Clock.reader else Clock.writer
```

`DelayLe` is the relational form of "delay ≤ Δ" and is what the contract
freezes; `delay` is its `Nat.find` minimum and is only used in the blueprint's
derived corollary, so the headline never carries a dependent proof argument.

## 5. Frozen statements (quantifiers)

**Headline** (`α` arbitrary, **all** depths, **all** gaps, **all** schedules
with the gap property, **all** inputs, **all** acceptance steps):

```lean
theorem cdc_delay_bound {α : Type} (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth) :
    DelayLe depth sched inp t k (depth * P - 1)
```

Reading: *if item `k` is accepted at global step `t` (there is room, and the
step is a writer tick), then it is emitted within `depth * P - 1` further global
steps* — uniformly in the input alphabet, the schedule and the relative clock
ratio, under the sole hypothesis that a reader tick occurs in every `P`
consecutive steps.

**Companions** (frozen, same module):

| Name | Statement | Role |
| --- | --- | --- |
| `service_within_window` | nonempty at `t` ⇒ `pops.length t + 1 ≤ pops.length (t+P)` | the Stage-1 first lemma; work-conserving + gap |
| `first_pop_within` | a write is accepted at step `t` ⇒ `pops.length t + 1 ≤ pops.length (t+P)` | the sharp first window: `sched t = writer` forces the reader into `[t+1, t+P-1]`, so no `+P` slack |
| `pops_advance_while_pending` | `j ≤ k+1-pops.length t` ⇒ `pops.length t + j ≤ pops.length (t + j*P)` | `j` pops within `j·P` steps, index-bounded |
| `cdc_delay_attained_d1_p2` | `∃ sched inp`, gap 2, item accepted at step 0, `DelayLe … 1` **and not** `DelayLe … 0` | sharpness at `depth=1,P=2`, delay exactly 1 |
| `cdc_delay_attained_d2_p3` | same at `depth=2,P=3`, step 3, item 2, delay exactly 5 | sharpness at `depth=2,P=3` |
| `cdc_delay_P2` | `P = 2` ⇒ `DelayLe … t k 1` (independent of `depth`) | the headline constant is **not** sharp at `P=2` |
| `cdc_delay_unbounded` | `∀ B, ∃ sched` (which even satisfies `ReaderGap sched (B+2)`) `, ¬ DelayLe … 0 0 B` | no depth-only bound without the gap hypothesis |
| `cdc_depth_sizing` | `W ≤ pushed.length t` ⇒ `W ≤ depth + rTime sched t` | `W ≤ depth + R` depth sizing, no drops counter |

## 6. Sharpness and impossibility

### 6.1 The bound is not a restatement of `no_overflow`

`no_overflow` says `occupancy ≤ depth` at every time.  A delay bound needs the
*service rate* of the reader, which `CdcFifo.lean` says nothing about: the
reader may be ticked arbitrarily rarely.  §6.3 makes this quantitative — the
delay is unbounded when the gap hypothesis is dropped — so the headline is
strictly stronger than the existing invariant.

### 6.2 Exact worst case (exhaustive state-space search)

Delay of the item accepted at step `t` with occupancy `n` (including itself) is
the `n`-th pop after `t`; the search below enumerates **all** schedules with
`ReaderGap P` via the finite state `(ages of pending items, steps since last
reader)` — no horizon, no sampling.

| `P` \ `depth` | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| 1 | – | – | – | – | – |
| 2 | 1 | 1 | 1 | 1 | 1 |
| 3 | 2 | **5** | 8 | 11 | 14 |
| 4 | 3 | 7 | 11 | 15 | 19 |
| 5 | 4 | 9 | 14 | 19 | 24 |

- `P = 1`: `ReaderGap sched 1` forces *every* step to be a reader tick
  (`readerGap_one`), so nothing is ever written — the theorem is vacuous there,
  which is why the contract carries `2 ≤ P`.
- `P = 2`: the maximum is **1 for every depth** (two consecutive writer ticks
  would violate the gap, so occupancy never exceeds 1).  The headline bound
  `depth·P − 1 = 2·depth − 1` is therefore valid but **not sharp**; the sharp
  value is 1 and is frozen as `cdc_delay_P2`.
- `P ≥ 3`: the table is exactly `depth·P − 1` in every cell, attained by the
  periodic schedule `blockSched (P−1)` = `(W^{P−1} R)^ω` (recovered from the
  search for `(depth,P) ∈ {1..5}²`).  The two witness rows required by the
  Stage-1 comment are the `(1,2)` and `(2,3)` cells; both were re-checked by
  brute-force enumeration of all `2^8`, `2^9` schedules and by `decide` in Lean
  (`sketches/` is not needed at G0: the numbers reduce by kernel computation).

Consequence for the claim: the constant `depth·P − 1` is the exact worst case
**for `P ≥ 3`** and an upper bound for `P = 2`; the contract states both, and
the prose must say "sharp for `P ≥ 3`", never "sharp".

### 6.3 Without the gap hypothesis no finite bound exists

For the schedule "writer for steps `0..B`, reader afterwards" (depth 1) the item
accepted at step 0 is emitted at step `B+1`, so its delay is `B+1`; the schedule
even satisfies `ReaderGap (B+2)`.  Hence for every `B` there is a schedule
(which *does* have reader ticks) with delay `> B`: no bound depending only on
`depth` holds, and the gap parameter cannot be eliminated.  This is
`cdc_delay_unbounded`.

The stronger Stage-1 observation — **average rates are irrelevant** — is
reproduced numerically (adversarial check, not a frozen theorem): the block
schedule `W^k R^k` (equal numbers of writer and reader ticks in every block, so
"average speed 1:1") has delay exactly `k` for every depth, i.e. the delay grows
with the block length at constant average ratio.  Only the *maximal gap* is what
bounds the delay; a rate-latency server with rate 1 and latency `P−1` is the
right continuous-time analogue.

### 6.4 Sharpness witness construction (for Stage 3)

`blockSched k` has period `k+1`, so `ReaderGap (blockSched k) (k+1)` is a short
modular-arithmetic proof (verified: `s + (k - s % (k+1))` is the first reader
tick at or after `s`; ~10 lines, `Nat.div_add_mod` + `Nat.mul_add_mod`).  The
concrete delays then reduce by `decide`.  A general
`cdc_delay_attained_periodic` (`P ≥ 3` ⇒ `blockSched (P−1)` attains
`depth·P − 1`) is a **stretch** companion: the computational evidence is the
table in §6.2 and the proof is an induction over `depth` blocks (see
`blueprint.md` §5); it is *not* part of the frozen headline.

## 7. Lean feasibility (exact names)

Present on `main` (all verified in this G0):

| Item | File | Use |
| --- | --- | --- |
| `Clock`, `Clock.writer`, `Clock.reader` | `Protocol/CdcFifo.lean` | schedule alphabet |
| `wTime`, `rTime`, `time_split` | `Protocol/CdcFifo.lean` | `rTime` feeds `cdc_depth_sizing`; `time_split` gives `wTime + rTime = t` |
| `CdcState`, `cdcStep`, `cdcRun` | `Protocol/CdcFifo.lean` | frozen semantics |
| `Bounded`, `PushedOk`, `PopsOk` | `Protocol/CdcFifo.lean` | invariants, reused in the monotonicity lemmas |
| `no_overflow`, `no_underflow` | `Protocol/CdcFifo.lean` | `occupancy ≤ depth`; feeds the `n ≤ depth` step of the headline |
| `pops_prefix`, `kth_pop` | `Protocol/CdcFifo.lean` | pop order = push order (item identity) |
| `getElem?_range_map`, `pushed_ok_run`, `pops_ok_run` | `Protocol/CdcFifo.lean` | list plumbing for `pops`/`pushed` monotonicity |
| `stale_pointer_no_overflow`, `stale_pointer_nonempty` | `Protocol/CdcFifo.lean` | not needed by the latency layer (pointer sampling is out of scope) |
| `LatencyRefines`, `latencyRefines_seq`, `pipeApprox_latency` | `Core/LatencyRefinement.lean` | **not** used by the headline; see §8 |

To be added (`SilicaMine/Protocol/CdcLatency.lean`): `ReaderGap`, `occupancy`,
`DelayLe`, `delay`, `blockSched`, plus

1. `pops_len_mono`, `pushed_len_mono` (a step never shrinks either list);
2. `occupancy_step` (writer with room ⇒ `+1`, reader nonempty ⇒ `−1`, else unchanged);
3. `service_within_window` — `Nat.find` on the gap window, minimality gives
   "no reader before `t'`", so `pops` is constant on `[t,t')` while `pushed` is
   monotone; hence `cdcStep` at `t'` pops;
4. `first_pop_within` — `sched t = writer` makes the gap reader `t'` satisfy
   `t+1 ≤ t' ≤ t+P-1`, and the item accepted at step `t` is in the queue at
   `t'`, so the first pop lands one step earlier than `service_within_window`
   alone would give.  This `-1` is where the sharp constant comes from;
5. `pops_advance_while_pending` — induction on `j` with the split
   `pops.length (t+jP) ≤ k` / `> k`; the naive "`m` items drain in `m·P` steps"
   form is **false** (an empty queue can absorb reader ticks), which is why the
   chain is bounded by the target index `k+1-pops.length t`, not by `occupancy`;
6. `cdc_delay_bound` — `n := occupancy` after the push, `n ≤ depth` by
   `no_overflow`, `n·P ≤ depth·P`, `pops_len_mono` to extend the horizon;
7. `cdc_delay_P2` — `ReaderGap sched 2` forbids two consecutive writers, so the
   reader at `t+1` pops item `k`;
8. `cdc_delay_unbounded`, `cdc_depth_sizing` (`pops.length ≤ rTime` + `no_overflow`);
9. the two `decide` sharpness witnesses on `blockSched 1` / `blockSched 2`.

**No change to `CdcFifo.lean` is required**, and in particular **no synchroniser
stage is added**: `cdcStep`'s reader branch reads `pushed[pops.length]?`
directly, so the model has *zero* sampling latency.  A two-flop synchroniser
theorem would be **false** in this model (the item would be visible on the next
reader tick), so it is deferred to the Stage-3 second layer described in
`blueprint.md` §6 (`sampleLag` field + `syncDelay` theorem, separate module and
separate contract amendment).  `LatencyRefines` is likewise not used: it indexes
a `SeqCircuit` observation by a constant `l`, whereas here the delay is a
*state-dependent* quantity (`n·P − 1`) derived from the schedule.

Feasibility checks run during this G0 (all `lake env lean`, exit 0):
`ReaderGap` definition, `Nat.find` over a gap window, `readerGap_mono`,
`readerGap_one`, the modular gap lemma for `blockSched`, and the `decide`
computations for the two witnesses (`pops.length` at the horizon and one step
before it).

## 8. Non-claims

- **No mathematical novelty**: discrete rate-latency/gap server bound (network
  calculus).  The contribution is the machine-checked CDC instance.
- **No synchroniser latency**: the frozen model has no sampling stage and no
  metastability; "two-flop sync costs 2 reader ticks (+1)" is a *different*
  model (§7) and is not claimed here.
- **No probabilistic clock assumption**: `ReaderGap` is a worst-case
  deterministic hypothesis, not a rate or a distribution.  No MTBF, no jitter.
- **No offered-load throughput**: `cdcStep` silently discards writes when full,
  and `inp` is indexed by the accepted count, so the frozen model has no
  notion of a dropped item.  `cdc_depth_sizing` is about **accepted** writes
  (`W ≤ depth + R`); no statement is made about offered traffic, and no `drops`
  counter is introduced.
- **No sharpness at `P = 2`**: the headline constant is sharp only for `P ≥ 3`;
  at `P = 2` the sharp value is 1 (`cdc_delay_P2`).  The general
  `P ≥ 3` attainment lemma is a stretch companion, not part of the headline.
- **No pointer-width / wrap-around claim**: pointers are `Nat` (as in
  `CdcFifo.lean`); Gray-code correctness is the existing safety layer.
- **No RTL / cycle-accurate link**: the model is a global-step interleaving, not
  RTL; the RTL↔model transfer is issue #9 and is trusted, not proved, there.
- **No weighted/fair arbitration, no multiple readers or writers.**

## 9. Falsifier and kill criterion

**Falsifier** (what would show the result is not new): a machine-checked
statement, in Lean/Coq/Isabelle (incl. AFP), of an end-to-end latency bound for
a two-clock FIFO with arbitrary interleaving under a bounded-gap or rate-latency
scheduler hypothesis — or a proof that such a bound follows from the safety
invariant alone.  A continuous-time network-calculus theorem (Mabille 2013,
WFCS 2008) is **not** a falsifier: it is the cited analytic layer, and the
discrete FIFO instantiation plus its sharpness/impossibility pair is the gap.

**Kill criterion** (any one):

1. a prior machine-checked CDC FIFO timing theorem is found (then the task is
   `DUPLICATE`);
2. the sharpness witnesses do not reproduce — i.e. `(1,2)` does not give 1 or
   `(2,3)` does not give 5 on the frozen `cdcRun` (the bound would then be a
   loose restatement and loses its claim);
3. the headline turns out provable **without** `ReaderGap` (then it is a
   corollary of `no_overflow` and carries no content);
4. `cdc_delay_P2` contradicts the headline (a broken model, not a broken proof);
5. in Stage 3, the headline needs an additional hypothesis that makes the delay
   independent of `depth` (the constant would degenerate).

None of 1–4 is triggered at G0: queries in §2 found no such theorem, the
witnesses reproduce (brute force + `decide`), and §6.3 exhibits the
counterexample schedule that breaks the gap-free statement.

## 10. Deliverables and hand-off

- `research/tasks/cdc-latency/contract.json` — frozen contract, 3 mutants,
  vacuity plan, budget.
- `research/tasks/cdc-latency/blueprint.md` — lemma DAG, proof sketches, the
  two-flop `sampleLag` extension as a separate layer.
- Stage 3 adds `SilicaMine/Protocol/CdcLatency.lean`, wires it into
  `SilicaMine.lean` and `scripts/check_axioms.lean`, and runs
  `scripts/audit_runner.py research/tasks/cdc-latency`.
- `docs/novelty_ledger.md` row for #7 updated with this verdict.
