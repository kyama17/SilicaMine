# Blueprint: `cdc-fifo`

## Goal

Model a FIFO whose writer and reader run on unrelated clocks and prove, for
**every** interleaving, that (a) Gray-coded pointers cross the boundary safely,
(b) the occupancy stays within the depth, (c) no pop occurs on an empty FIFO,
and (d) emitted data is the input data in order.

The survey's kill criterion is explicit: if the model only supports synchronous
clocks or a fixed rational ratio, the CDC content is gone and the task must be
abandoned.  The schedule model below admits every sequence of domain ticks.

## Frozen definitions (`SilicaMine/Protocol/CdcFifo.lean`)

```lean
def gray (n : Nat) : Nat := n ^^^ (n >>> 1)

inductive Clock | writer | reader

def wTime (sched : Nat → Clock) : Nat → Nat   -- writer ticks in [0, t)
def rTime (sched : Nat → Clock) : Nat → Nat   -- reader ticks in [0, t)

structure CdcState (α : Type) where
  pushed : List α
  pops : List α

def cdcStep (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) (t : Nat)
    (s : CdcState α) : CdcState α :=
  match sched t with
  | Clock.writer =>
      if s.pushed.length - s.pops.length < depth then
        { s with pushed := s.pushed ++ [inp s.pushed.length] }
      else s
  | Clock.reader =>
      match s.pushed[s.pops.length]? with
      | some d => { s with pops := s.pops ++ [d] }
      | none => s

def cdcRun (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) : Nat → CdcState α
```

Data is indexed by the **acceptance count** (`inp s.pushed.length`), so a
stalled writer delays data instead of reordering or dropping it; this is what
makes the `k`-th pop equal to `inp k` regardless of the schedule.

## Lemma DAG

Gray code (`L1`–`L5`):

- **L1 `testBit_gray`**: bit `i` of `gray n` is `n_i xor n_{i+1}`.
- **L2 `xor_succ_eq_mask`**: `n ^^^ (n+1) = 2^k - 1` (carry run).
- **L3 `gray_inj_on`**: `gray` is injective on `[0, 2^W)`.
  - descending bit induction (`Nat.decreasingInduction`) from bit `W` down,
    using L1.
- **L4 `gray_step_oneBit`**: `gray (n+1) ^^^ gray n = 2^k` for some `k`.
  - even/odd split: `gray_even` (xor cancels the shared `m`),
    `gray_odd` (mask lemmas `xor_succ_eq_mask`, `mask_xor_mask_succ`).
- **L5 `sample_old_or_new` / `grayDecode_sample` /
  `sampled_pointer_conservative`**: a sample differing from `gray n` only in
  the changing bit is `gray n` or `gray (n+1)`; decoding (via `Classical.choose`
  of L3) gives `n` or `n+1`, hence at most the current pointer.

Clock model (`L6`):

- **L6 `time_split`**: `wTime sched t + rTime sched t = t`, by induction on `t`
  and case analysis on `sched t`.  No ratio assumption.

FIFO (`L7`–`L10`):

- **L7 `pushed_ok_step`**: `pushed = (range pushed.length).map inp` is preserved.
  - writer branch: `range (n+1) = range n ++ [n]` and the push is `inp n`.
- **L8 `pops_ok_step`**: `pops = (range pops.length).map inp` is preserved.
  - reader branch: the head of the pending suffix is `inp pops.length`
    (`getElem?_range_map`), and the occupancy invariant is used for the index.
- **L9 `bounded_step`**: `pops.length ≤ pushed.length` and
  `pushed.length - pops.length ≤ depth` are preserved; the writer only pushes
  when there is room, the reader only pops when a value exists.
- **L10 `pushed_ok_run` / `pops_ok_run` / `bounded_run`**: induction on `t`.

Corollaries (`T1`–`T4`, the contract):

- **T1 `no_underflow`**, **T2 `no_overflow`** — from L10.
- **T3 `pops_prefix`**: `pops = pushed.take pops.length`
  (`take_range` + `min_eq_left`).
- **T4 `kth_pop`**: `pops[k] = inp k`.
- **T5 `stale_pointer_no_overflow` / `stale_pointer_nonempty`**: comparing
  against a stale pointer is conservative.

## Acceptance

- `lake build` and `bash scripts/verify.sh` exit 0.
- `#print axioms` for T1–T4 shows only
  `{propext, Classical.choice, Quot.sound}`.
- G4: vacuity compiles with a concrete interleaved run; three mutants are
  rejected:
  (a) "the Gray increment always flips bit 0" (false at `1 -> 2`),
  (b) "the FIFO needs no depth guard" (overflow on a two-write run at depth 1),
  (c) "the synchronizer always delivers the old pointer" (false: it may deliver
      the new one).

## Honest scope

- No pointer wrap-around: pointers are `Nat`.  `gray_inj_on` is stated on
  `[0, 2^W)` so the finite-range part of a `BitVec W` port is available.
- The two-flop synchronizer is abstracted by the single-bit-corruption
  hypothesis, not modelled as a stateful metastability circuit.
- The FIFO memory is a ghost list, not a dual-port RAM with modular indexing.
- Novelty is engineering: CDC FIFOs and Gray pointers are textbook; the claim
  is the machine-checked arbitrary-interleaving model and its proofs.
