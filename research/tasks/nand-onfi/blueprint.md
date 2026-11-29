# Blueprint: `nand-onfi`

## Goal

Give a NAND controller a machine-checked **worst-case timing contract** derived
from the public ONFI 6.0 specification.  The controller clock is the time unit;
the datasheet gives an upper bound on the array busy window (`tR`, `tPROG`,
`tERS`).  Every theorem quantifies over the actual busy window `b` subject to
that bound, so the digital wait logic (polling, timer, timeout) determines the
observed latency and the datasheet only supplies a hypothesis.

Reference: ONFI 6.0 (2025-12-18), Table 6-1 (commands), §6.13 (status field),
Table 4-29 (array timing), §6.9/§6.14/§6.16 (erase/read/program).

## Frozen definitions (`SilicaMine/Spec/OnfiTiming.lean`)

```lean
inductive OnfiCmd | read | readConfirm | program | programConfirm
                  | erase | eraseConfirm | readStatus | reset

def OnfiCmd.code : OnfiCmd → Nat   -- 0x00, 0x30, 0x80, 0x10, 0x60, 0xD0, 0x70, 0xFF

structure OnfiProfile where
  tR tPROG tERS : Nat              -- array timing limits, in controller cycles
  cmdCycles addrCycles : Nat
  pageBytes cyclePerByte : Nat
  statusCycles maxRetry : Nat

def dataCycles (p) := p.pageBytes * p.cyclePerByte
def issueCycles (p) := p.cmdCycles + p.addrCycles
def readLatency (p) (wait) := issueCycles p + wait + dataCycles p
def programLatency (p) (wait) := issueCycles p + dataCycles p + wait + p.statusCycles
def eraseLatency (p) (wait) := issueCycles p + wait + p.statusCycles

def pollWait (busy poll) := ((busy + poll - 1) / poll) * poll
def timerWait (timer) := timer
def timeoutWait (busy poll timeout) := if busy ≤ timeout then pollWait busy poll else timeout
```

## Lemma DAG

- **L1 `pollWait_ge`**: `busy ≤ pollWait busy poll` (no early completion).
  - `Nat.div_lt_iff_lt_mul` with `q < q + 1`, then `Nat.succ_mul` and `omega`.
- **L2 `pollWait_lt`**: `pollWait busy poll < busy + poll` (overshoot < period).
  - `Nat.div_mul_le_self` and `omega`.
- **L3 `pollWait_le`**: `pollWait busy poll ≤ busy + poll - 1` (quantisation
  overhead ≤ `poll - 1`).  - L2 and `omega`.
- **L4 `pollWait_dvd`**: the waiting instant is a multiple of `poll`.
- **L5 `pollWait_zero`**: a ready device needs no wait.
- **L6 `pollWait_mono`**: monotone in the busy window.
- **L7 `pollWait_least`**: it is the *least* safe aligned instant.
  - write `w = poll * c`, show `q < c + 1`, hence `q ≤ c`.
- **L8 `timer_covers` / `Premature` / `not_premature_iff`**: the open-loop
  timer is correct exactly when `tR ≤ timer`.
- **L9 `timeout_safe`**: a timeout ≥ busy never fires early.
- **L10 `timeout_bounded`**: a timed-out controller stops by `timeout + poll - 1`.
- **T1 `read_poll_wcet`** (contract): L3 with `b ≤ tR`.
- **T2 `read_timer_wcet`**: an open-loop reader costs the timer.
- **T3 `erase_poll_wcet`**, **T4 `program_poll_wcet`**: L3 with `tERS`/`tPROG`.
- **T5 `programLoop_eq` / `program_retry_wcet`**: the retry loop costs
  `(r + 1)` attempts, and `r ≤ maxRetry` bounds it by `(maxRetry + 1)` attempts.
- **T6 `readBound_mono_tR` / `programBound_mono_tPROG`**: datasheet revisions
  only weaken or strengthen a hypothesis.

## Acceptance

- `lake build` and `bash scripts/verify.sh` exit 0.
- `#print axioms` for T1–T6 shows only `{propext, Classical.choice, Quot.sound}`.
- G4: vacuity instantiates a concrete datasheet profile; three mutants are
  rejected:
  (a) "polling adds no quantisation" (`pollWait b poll = b`),
  (b) "the retry loop costs `r` attempts" (off by one),
  (c) "a timeout never fires" (`timeoutWait = pollWait` for all windows).

## Honest scope

- `tR`, `tPROG`, `tERS` are controller-cycle parameters converted from the
  datasheet; the conversion is a profile-boundary concern, not a theorem.
- `busy ≤ tR` is a device assumption.  The analogue array is not modelled.
- Multi-plane, cache program, SCA and the ECC retry *policy* are out of scope;
  the retry *bound* is in scope.
- No RTL: the model is anchored to the public ONFI 6.0 document instead of a
  fabricated implementation.  A future controller RTL can be connected by
  one-step co-simulation without changing these statements.
