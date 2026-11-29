# G3 amendments to the frozen companion statements

The headline `cdc_delay_bound` is used exactly as frozen in `contract.json`
(same hypotheses, same conclusion).  Two *companion* statements of the G1
contract were found to be refutable during G3; they are amended by adding
hypotheses only (no conclusion is weakened).  `contract.json` records this under
`amendments`, and `sketches/Skeleton.lean` carries the amended signatures.

## 1. `first_pop_within` needs `1 ≤ depth`

Frozen:

```lean
theorem first_pop_within (depth P : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (hP : 2 ≤ P) (hgap : ReaderGap sched P) (t k : Nat)
    (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k) :
    (cdcRun depth sched inp t).pops.length + 1 ≤
      (cdcRun depth sched inp (t + P)).pops.length
```

Refutation: `depth = 0`.  `cdcStep` never accepts a write (`0 - 0 < 0` is
false), so `pushed = pops = []` forever.  Take any schedule with `ReaderGap`
(e.g. `fun _ => Clock.reader`, `P = 2`) and `t = k = 0`.  The conclusions reads
`0 + 1 ≤ 0`, which is false.  `hd : 1 ≤ depth` is exactly what the proof needs:
a writer tick either has room (and then the fresh item makes the queue
nonempty) or is blocked (and then the occupancy is `depth ≥ 1`, so the queue is
nonempty).  The amended statement is proved in the module.

## 2. `pops_advance_while_pending` needs `1 ≤ depth` and `hroom`

Frozen:

```lean
theorem pops_advance_while_pending (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hP : 2 ≤ P) (hgap : ReaderGap sched P) (t k : Nat)
    (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k) (j : Nat)
    (hj : j ≤ k + 1 - (cdcRun depth sched inp t).pops.length) :
    (cdcRun depth sched inp t).pops.length + j ≤
      (cdcRun depth sched inp (t + j * P)).pops.length
```

Refutation (`depth = 1`, `P = 3`): the schedule

```
step : 0 1 2 3 4 5 6 7 8 …
clock: W R W W R R R R R …
```

has `ReaderGap … 3` (every window of three consecutive steps from `t = 3` on
contains a reader tick) and `sched 3 = writer`.  At `t = 3` the queue is full
(`pushed = 2`, `pops = 1`, `occupancy = 1 = depth`), so item `k = 2` is **not**
accepted, and all later steps are readers.  With `j = 2` the hypothesis
`j ≤ k + 1 - pops.length t = 3 - 1 = 2` holds, but the conclusion asks for
`1 + 2 ≤ pops.length 9 = 2`, which is false.

The missing hypothesis is precisely the acceptance precondition
`occupancy (cdcRun depth sched inp t) < depth`: "while pending" only makes
sense when item `k` actually entered the queue.  With it, `pushed (t+1) = k+1`
and the window induction of `pops_ge_min_accepted` applies.  `hd` is kept for
uniformity with the headline (`hroom` already implies `depth ≥ 1`, so it is
redundant in this companion).

## 3. The headline is unchanged

`cdc_delay_bound` already carries `hd`, `hroom` and `hpushed`, so the failure
mode above is excluded by its hypotheses; it is proved exactly as frozen.  The
same holds for `cdc_delay_P2` (which has `hroom`).

## 4. Reproduce

```bash
cd /path/to/worktree
lake env lean SilicaMine/Protocol/CdcLatency.lean    # amended statements, exit 0
python3 scripts/audit_runner.py research/tasks/cdc-latency
```
