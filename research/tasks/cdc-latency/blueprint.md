# Blueprint: `cdc-latency` — bounded-gap end-to-end latency of the two-clock FIFO

## 1. Goal

On the frozen CDC FIFO of `SilicaMine/Protocol/CdcFifo.lean` (arbitrary
global-step interleaving of the two clocks, `pushed`/`pops` lists, silent
discard when full), prove

> if item `k` is accepted at global step `t` and every `P` consecutive global
> steps contain a reader tick, then the item is emitted within `depth * P - 1`
> further global steps,

together with (i) the two sharpness witnesses (`depth=1,P=2` → 1,
`depth=2,P=3` → 5), (ii) the `P=2` refinement `delay ≤ 1` (the headline constant
is *not* sharp there), (iii) the impossibility of a depth-only bound without the
gap hypothesis, and (iv) the accepted-write depth sizing `W ≤ depth + R`.

The `-1` and the `P = 2` caveat are the whole content: the inequality itself is
the discrete rate-latency server bound of network calculus.

## 2. Frozen definitions (`SilicaMine/Protocol/CdcLatency.lean`)

```lean
/-- Every `P` consecutive global steps contain at least one reader tick. -/
def ReaderGap (sched : Nat → Clock) (P : Nat) : Prop :=
  ∀ s, ∃ t', s ≤ t' ∧ t' < s + P ∧ sched t' = Clock.reader

/-- Accepted-but-unread values. -/
def occupancy {α : Type} (s : CdcState α) : Nat := s.pushed.length - s.pops.length

/-- The write accepted at step `t` (item `k`) is emitted by the state after
`t + Δ + 1` steps: its end-to-end delay is at most `Δ` global steps. -/
def DelayLe {α : Type} (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k Δ : Nat) : Prop :=
  k + 1 ≤ (cdcRun depth sched inp (t + Δ + 1)).pops.length

/-- Least delay (only used for the derived `delay_le` corollary). -/
noncomputable def delay {α : Type} (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (t k : Nat) (h : ∃ Δ, DelayLe depth sched inp t k Δ) : Nat :=
  Nat.find h

/-- `k` writer ticks then one reader tick, period `k+1`. -/
def blockSched (k : Nat) : Nat → Clock :=
  fun t => if t % (k + 1) = k then Clock.reader else Clock.writer
```

Conventions frozen with the contract:

- `t` is the **step index** of the accepting writer tick; delay is measured in
  global steps from `t`, so "delay ≤ Δ" ⇔ "popped during steps `t..t+Δ`" ⇔
  `DelayLe … t k Δ` (state index `t+Δ+1`).  This avoids every `Nat` subtraction
  in the headline.
- `Readergap` is closed: no ratio, average rate, jitter or distribution.
- `2 ≤ P`: `P = 1` forces every step to be a reader tick (`readerGap_one`), so
  nothing is ever written and the headline is vacuous.
- `depth ≥ 1`: `depth = 0` accepts nothing.
- **No `drops` counter.** `cdcStep` discards blocked writes and `inp` is indexed
  by `pushed.length`, so accepted writes are exactly `inp 0, inp 1, …`
  (`kth_pop`).  Item identity is preserved without extra state, and the
  throughput companion is about *accepted* writes only.

## 3. Frozen statements

```lean
theorem cdc_delay_bound {α : Type} (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth) :
    DelayLe depth sched inp t k (depth * P - 1)                       -- headline
```

Companions (all frozen):

| Name | Shape |
| --- | --- |
| `service_within_window` | nonempty at `t` ⇒ `pops.length t + 1 ≤ pops.length (t+P)` |
| `first_pop_within` | write accepted at step `t` ⇒ `pops.length t + 1 ≤ pops.length (t+P)` |
| `pops_advance_while_pending` | `j ≤ k+1-pops.length t` ⇒ `pops.length t + j ≤ pops.length (t+jP)` |
| `cdc_delay_attained_d1_p2` | ∃ schedule on `blockSched 1`, gap 2, `DelayLe … 0 0 1` ∧ ¬ `DelayLe … 0 0 0` |
| `cdc_delay_attained_d2_p3` | ∃ schedule on `blockSched 2`, gap 3, `DelayLe … 3 2 5` ∧ ¬ `DelayLe … 3 2 4` |
| `cdc_delay_P2` | `ReaderGap sched 2` ⇒ `DelayLe … t k 1` (any `depth ≥ 1`) |
| `cdc_delay_unbounded` | `∀ B, ∃ sched, ReaderGap sched (B+2)` ∧ item 0 not emitted within `B` |
| `cdc_depth_sizing` | `W ≤ pushed.length t` ⇒ `W ≤ depth + rTime sched t` |
| `delay_eq_natFind` | `DelayLe … t k Δ` ⇒ `delay … ≤ Δ` (the `Nat.find` interface) |

## 4. Lemma DAG (leaf-first)

```
L0 ReaderGap, occupancy, DelayLe, delay, blockSched        (defs, frozen)
 │
 ├── L1 pops_len_mono, pushed_len_mono, pops_const_of_no_reader
 │        │
 │        ├── L2 service_within_window ......... Nat.find on the gap window
 │        │        │
 │        │        └── L4 pops_advance_while_pending ... j-induction
 │        │                 │
 │        │                 └── L5 cdc_delay_bound ..... headline (n ≤ depth)
 │        │                          ├── L6 cdc_delay_P2 ........... P=2 corner
 │        │                          └── L7 delay_eq_natFind ...... Nat.find corollary
 │        └── L3 first_pop_within ............ sharp first window (-1)
 │
 ├── L8 blockSched_gap ............... modular arithmetic, ReaderGap (blockSched k) (k+1)
 │        └── L9 cdc_delay_attained_d1_p2, …_d2_p3 ....... decide
 ├── L10 cdc_delay_unbounded ......... prefix schedule, induction on steps
 └── L11 cdc_depth_sizing ........... pops.length ≤ rTime + no_overflow
```

## 5. Proof sketches

**L1 monotonicity.** `cdcStep` only ever appends to `pops` / `pushed` (both
branches are `{s with … ++ [x]}` or `s`), so a step never shortens either list;
induct on `t` with `by_cases sched t = Clock.writer` and `split` on the
`getElem?` match.  `pops_const_of_no_reader`: if `sched j ≠ reader` for all
`j ∈ [s, s')` then `pops.length s' = pops.length s` — induction on `s'`, using
`pops_len_mono` for the `≥` direction and the reader branch being the only one
that appends.

**L2 `service_within_window`.** Let `t' := Nat.find (hgap t)`; get
`t ≤ t' < t+P`, `sched t' = reader` from `Nat.find_spec`, and from
`Nat.find_min'` that no `j < t'` with `j ≥ t` is a reader tick.  Hence
`pops.length t' = pops.length t` (L1) and, by `pushed_len_mono`,
`pops t' < pushed t'`, so `cdcStep` at `t'` takes the `some d` branch and
appends.  Then `pops.length (t'+1) = pops t + 1` and `t'+1 ≤ t+P`, closed with
`pops_len_mono`.

**L3 `first_pop_within`.** Same `t'`, but the hypothesis "nonempty at `t`" is
replaced by "a write is accepted at step `t`": `sched t = writer` gives
`t' ≠ t`, hence `t+1 ≤ t'`; the accepted item is in `pushed` by time `t'`, and
`pushed.length t' ≥ k+1 > pops.length t = pops.length t'`.  So the pop happens
at `t' ≤ t+P-1`, i.e. the pop is complete by state `t+P`.  The only alternative
would be to start the window at `t+1` (the queue is nonempty there), which gives
state `t+1+P`; **the one-step difference between `t+P` and `t+1+P` is the entire
sharpness of the constant** — without it the bound would be `depth*P`, not
`depth*P - 1`.

**L4 `pops_advance_while_pending`.** Induction on `j ≤ n := k+1-pops.length t`.

- `j = 0`: reflexivity.
- `j+1`: split on `pops.length (t+jP) ≤ k`.
  - **still pending**: `pushed.length (t+jP) ≥ k+1` (L1), so the queue is
    nonempty; apply L2 (for `j ≥ 1`) or L3 (for `j = 0`) at `s = t+jP` to get
    `pops.length (s+P) ≥ pops.length s + 1 ≥ pops t + j + 1` by the IH.
  - **already past**: `pops.length (t+jP) ≥ k+1 ≥ pops t + j + 1` because
    `j+1 ≤ n = k+1-pops t`; extend with `pops_len_mono` to `t+(j+1)P`.

  Note the naive form "`m` items drain in `m·P` steps" is **false** (reader
  ticks on an empty queue absorb windows), which is why the chain is bounded by
  the target index and not by `occupancy`.  This is the main trap of the task.

**L5 headline.** With `hpushed`, after step `t` we have `pushed.length = k+1`, so
`n := k+1-pops.length t = occupancy` after the push and `n ≤ depth` by
`no_overflow`.  L4 at `j = n` gives `pops.length t + n ≤ pops.length (t+nP)`,
i.e. `k+1 ≤ pops.length (t+nP)`; `nP ≤ depth*P` and `pops_len_mono` extend the
horizon (both uses need `P ≥ 1`; `hP` supplies `2 ≤ P`).  `hroom` is what makes
`n ≤ depth` (otherwise `n` can exceed `depth`, e.g. `k` large with a full queue
but no room — the item is not accepted at all).

**L6 `cdc_delay_P2`.** `ReaderGap sched 2` applied at `t` gives a reader in
`{t, t+1}`; `hsched` excludes `t`, so `sched (t+1) = reader` and the queue is
nonempty (`k+1 ≤ pushed`), hence a pop at step `t+1`.  Therefore
`DelayLe … t k 1` **independently of `depth`** — the headline constant
`2*depth-1` is therefore an upper bound but not sharp at `P = 2`.  This is the
"honesty lemma": the contract must say "sharp for `P ≥ 3`".

**L8 `blockSched_gap`.** `t' := s + (k - s % (k+1))` is the first reader tick at
or after `s`:
`(k+1) * (s/(k+1)) + s % (k+1) = s` (`Nat.div_add_mod`) gives
`t' = (k+1) * (s/(k+1)) + k`, and
`Nat.mul_add_mod` + `Nat.mod_eq_of_lt` give `t' % (k+1) = k`.
Verified in Lean during G0 (~10 lines, exit 0).

**L9 sharpness witnesses.** `blockSched 1` = `W R W R …` with `depth = 1`:
item 0 is accepted at step 0 and popped at step 1, so delay exactly 1.  The item
is *not* popped at step 0 (`DelayLe … 0` fails), so 1 is exact.
`blockSched 2` = `W W R W W R …` with `depth = 2`: item 2 is accepted at step 3
and popped at step 8 (delay 5); `DelayLe … 4` fails.  Both are closed by
`decide` on `cdcRun` (checked during G0: the four `pops.length` values reduce in
the kernel; `native_decide` is **not** used, it would add an axiom outside the
whitelist).

**L10 `cdc_delay_unbounded`.** `schedB B := fun t => if t ≤ B then writer else
reader`, `depth` arbitrary, item 0.  Steps `0..B` are writer ticks, so the first
reader tick is `B+1` and item 0 is emitted there; nothing is emitted by state
`B+1`, so `¬ DelayLe … 0 0 B`.  `ReaderGap schedB (B+2)`: every window of length
`B+2` contains a step `> B`.  Hence the gap parameter cannot be eliminated.

**L11 `cdc_depth_sizing`.** Auxiliary `pops_le_rTime : pops.length t ≤ rTime
sched t` (each pop consumes a distinct reader tick; induction on `t`, the reader
branch increments both).  With `no_overflow`, `pushed.length ≤ pops.length +
depth ≤ rTime + depth`.  This is the Stage-1 `W ≤ depth + R` statement, without
a `drops` field and without any offered-load claim.

## 6. The two-flop synchroniser is a separate layer (not this contract)

`cdcStep`'s reader branch is `s.pushed[s.pops.length]?` — the reader sees the
writer's list **immediately**, i.e. the model has sampling lag zero.  A theorem
of the form `delay = syncLatency + …` is therefore **false** in the frozen
model, not merely unproved.  Do not weaken or restate the headline to fake it.

Stage-3 second layer (separate module, separate contract amendment, only after
the first layer is merged):

```lean
structure CdcStateLag (α : Type) where
  pushed  : List α
  pops    : List α
  visible : Nat          -- reader sees pushed.take visible; visible ≤ pushed.length

def cdcStepLag (depth lag : Nat) … : CdcStateLag α → CdcStateLag α
-- reader branch: pop only if pops.length < min visible (pushed.length - lag)
```

Expected shape: the item becomes *visible* only after `lag` reader ticks, each
at most `P` global steps apart, and then the first layer applies to the visible
prefix; the candidate bound is `(depth + lag) * P - 1` (or
`lag*P + depth*P - 1`, whichever the recomputed worst case supports).  The
sharpness witnesses of this contract do **not** transfer: with `lag ≥ 1` the
`(1,2)` witness becomes delay 2, so the constant must be recomputed from
scratch, and `cdc_delay_P2` changes.  Treat the extension as a new G0, not as a
remark.

`Core/LatencyRefinement.lean` (`LatencyRefines`, `latencyRefines_seq`,
`pipeApprox_latency`) is also **not** used: it indexes a `SeqCircuit`
observation by a *constant* `l`, whereas the FIFO delay here is state-dependent
(`occupancy * P - 1`) and the FIFO is not a `SeqCircuit` (its input is consumed
conditionally).  Forcing it in would produce a weaker statement with a constant
latency equal to the worst case, i.e. a restatement of the headline without the
sharpness.

## 7. Acceptance plan (G4)

### 7.1 Vacuity (`audit/vacuity.lean`)

Every instance must satisfy the hypotheses (so `ReaderGap` is inhabited, `2 ≤ P`,
`1 ≤ depth`, and the acceptance preconditions hold) and exercise a non-trivial
conclusion:

| instance | schedule | `depth,P` | claim exercised |
| --- | --- | --- | --- |
| sharp, `(1,2)` | `blockSched 1` | 1, 2 | `delay = 1` exactly (the headline is tight) |
| sharp, `(2,3)` | `blockSched 2` | 2, 3 | `delay = 5` exactly; `6 = depth*P` horizon |
| non-tight corner | `blockSched 1` | 2, 2 | headline bound 3 holds, actual delay 1 (`cdc_delay_P2`) |
| gap-free counterexample | `fun t => if t ≤ 3 then writer else reader` | 1, (gap 5) | delay 4 > 3, `cdc_delay_unbounded 3` |
| depth sizing | `blockSched 2` | 2, — | `pushed.length 9 = 4 ≤ 2 + rTime 9 = 5` |

The `(2,3)` row also witnesses that `occupancy = depth = 2` is reachable at the
accepting step (`pushed.length 3 = 2`, `pops.length 3 = 1`), so `n ≤ depth` is
exercised with equality, not vacuously.

### 7.2 Mutants (`audit/mutants/*.lean`, each MUST fail `lake env lean`)

| File | False claim | Killed by |
| --- | --- | --- |
| `mutant_no_gap.lean` | headline with `ReaderGap` deleted, instantiated at `depth=1` on the prefix schedule (`W` for steps `0..5`, then `R`), asserting `DelayLe 1 sched inp 0 0 1` | item 0 is emitted at step 6 → delay 6, so `pops.length 2 = 1` is false (`decide` fails) |
| `mutant_bound_minus_one.lean` | `(2,3)` witness with `DelayLe 2 sched inp 3 2 4` instead of 5 | item 2 is emitted at step 8, delay exactly 5 → kills an off-by-one constant and proves the `-1` is needed |
| `mutant_sharp_at_P2.lean` | the overclaim that the headline constant is attained at `depth=2,P=2`, i.e. `¬ DelayLe 2 sched inp t k 2 ∧ DelayLe 2 sched inp t k 3` | at `P=2` writers and readers alternate, worst delay 1 (`cdc_delay_P2`) → kills "uniformly sharp" |

All three are concrete propositions closed (attempted) by `decide`; the audit
runner requires `lake env lean` to fail on each file.

### 7.3 Build and purity

- `lake build SilicaMine.Protocol.CdcLatency` (and `bash scripts/verify.sh`) → 0;
- no `sorry`/`admit`, no custom `axiom`, no `native_decide`
  (`#print axioms cdc_delay_bound` ⊆ `[propext, Classical.choice, Quot.sound]`);
- `python3 scripts/audit_runner.py research/tasks/cdc-latency` → pass;
- wire into `SilicaMine.lean` and `scripts/check_axioms.lean`;
- `lemma_index.py build`, `mine_map.py render`.

## 8. Risks

| Risk | Mitigation |
| --- | --- |
| the naive "drain `m` items in `m·P`" lemma is false (empty queue absorbs windows) | frozen companion is index-bounded (`pops_advance_while_pending`); §5 L4 |
| off-by-one in "delay" | `DelayLe` fixes the step-index convention; witnesses assert both `Δ` and `Δ-1` |
| overclaiming sharpness | `cdc_delay_P2` is part of the contract; prose must say "sharp for `P ≥ 3`" |
| `P = 1` emptiness | `2 ≤ P` in the headline; `readerGap_one` records why |
| `Nat.find` in the headline makes statements depend on proofs | headline is the `DelayLe` relation; `delay` only in the derived corollary |
| reviewer asks for the two-flop latency | §6: false in this model, separate layer, separate G0 |
| reviewer asks for offered-load throughput | §8 of `G0_novelty.md`: no `drops` field; claim is about accepted writes |
| `decide` on `blockSched` is slow or fails | verified during G0: the four `pops.length` values reduce; fall back to `simp [cdcRun, cdcStep, blockSched]` + `norm_num` |

## 9. Stage-3 deliverables

1. `SilicaMine/Protocol/CdcLatency.lean` with the definitions and all statements
   of §3 (namespace `SilicaMine.Protocol`, `set_option autoImplicit false`).
2. `audit/vacuity.lean` and three mutants per §7.
3. `bash scripts/verify.sh` → 0; `audit_runner.py` → pass; axioms within the
   whitelist.
4. Registry/ledger/bookkeeping refresh (`lemma_index.py build`,
   `mine_map.py render`, `research/logs/proof_log.jsonl`).
5. PR body: background → technical problem → prior art → idea → result →
   novelty, with the sharpness region stated as "sharp for `P ≥ 3`, delay ≤ 1 at
   `P = 2`".
