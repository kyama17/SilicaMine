import Mathlib.Tactic

/-!
# ONFI 6.0 timing contract for a NAND controller

This module formalises the timing part of the ONFI command protocol that a
controller relies on, and proves the worst-case latency bounds that follow from
it.  The reference is the ONFI 6.0 specification (December 2025), conventional
protocol: the command set of Table 6-1, the status field of §6.13, the array
timing parameters of Table 4-29, and the read/program/erase definitions of
§6.9, §6.14 and §6.16.

The modelling boundary is deliberate.  A controller cannot observe the analog
array time (`tR`, `tPROG`, `tERS`) directly: it only sees a busy indication
(`R/B_n`, or the status register) and it decides *when* to look again.  So the
digital side fixes the **quantisation** of the wait (a poll period, a fixed
timer, a timeout), while the datasheet supplies the **upper bound** on the busy
window.  The theorems below make that split explicit:

* `pollWait` rounds a busy window up to the next polling instant and
  `pollWait_le` proves the quantisation overhead is at most `poll - 1` cycles;
* `read_poll_wcet` / `program_poll_wcet` / `erase_poll_wcet` bound a whole
  transaction for *any* busy window within the datasheet limit;
* `read_timer_wcet` covers the open-loop case (a fixed timer), with
  `timer_covers` / `not_premature_iff` stating the correctness obligation
  `tR ≤ timer`;
* `timeout_safe` / `timeout_bounded` cover polling with a timeout;
* `program_retry_wcet` bounds the retry loop by `(maxRetry + 1)` attempts;
* `readBound_mono_tR` / `programBound_mono_tPROG` show that the bounds are
  monotone in the datasheet parameters, so a datasheet revision changes a
  hypothesis rather than invalidating the proof.

Scope: times are in controller clock cycles (the profile boundary converts the
datasheet nanoseconds), the four-plane / cache / SCA (separate command address)
extensions are not modelled, and the analog array behaviour is an assumption
(`busy ≤ tR`) rather than a theorem.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

/-! ## ONFI command set (conventional protocol) -/

/-- The ONFI 6.0 conventional-protocol commands used by the timing model:
read (`00h`/`30h`), page program (`80h`/`10h`), block erase (`60h`/`D0h`),
read status (`70h`) and reset (`FFh`). -/
inductive OnfiCmd where
  | read
  | readConfirm
  | program
  | programConfirm
  | erase
  | eraseConfirm
  | readStatus
  | reset
  deriving DecidableEq, Repr

/-- Opcode of a command, as in ONFI 6.0 Table 6-1. -/
def OnfiCmd.code : OnfiCmd → Nat
  | .read => 0x00
  | .readConfirm => 0x30
  | .program => 0x80
  | .programConfirm => 0x10
  | .erase => 0x60
  | .eraseConfirm => 0xD0
  | .readStatus => 0x70
  | .reset => 0xFF

/-- The read transaction issues `00h` then `30h`. -/
def readSequence : List OnfiCmd := [.read, .readConfirm]

/-- The page-program transaction issues `80h` then `10h`. -/
def programSequence : List OnfiCmd := [.program, .programConfirm]

/-- The block-erase transaction issues `60h` then `D0h`. -/
def eraseSequence : List OnfiCmd := [.erase, .eraseConfirm]

theorem readSequence_codes : readSequence.map OnfiCmd.code = [0x00, 0x30] := rfl

theorem programSequence_codes : programSequence.map OnfiCmd.code = [0x80, 0x10] := rfl

theorem eraseSequence_codes : eraseSequence.map OnfiCmd.code = [0x60, 0xD0] := rfl

/-! ## Device profile and transaction costs -/

/-- A device timing profile, in controller clock cycles: the array timing
limits `tR`, `tPROG`, `tERS` (ONFI 6.0 Table 4-29), the controller-side command
and address issue cost, the page geometry, the status-read cost and the program
retry limit. -/
structure OnfiProfile where
  tR : Nat
  tPROG : Nat
  tERS : Nat
  cmdCycles : Nat
  addrCycles : Nat
  pageBytes : Nat
  cyclePerByte : Nat
  statusCycles : Nat
  maxRetry : Nat
  deriving Repr

/-- Cycles needed to move one page over the data bus. -/
def dataCycles (p : OnfiProfile) : Nat := p.pageBytes * p.cyclePerByte

/-- Cycles needed to issue the command and address phases. -/
def issueCycles (p : OnfiProfile) : Nat := p.cmdCycles + p.addrCycles

/-- A read transaction: issue, wait for the array, transfer the page. -/
def readLatency (p : OnfiProfile) (wait : Nat) : Nat :=
  issueCycles p + wait + dataCycles p

/-- A page-program transaction: issue, data-in, wait, status check. -/
def programLatency (p : OnfiProfile) (wait : Nat) : Nat :=
  issueCycles p + dataCycles p + wait + p.statusCycles

/-- A block-erase transaction: issue, wait, status check. -/
def eraseLatency (p : OnfiProfile) (wait : Nat) : Nat :=
  issueCycles p + wait + p.statusCycles

/-! ## Polling quantisation -/

/-- The first polling instant at or after a busy window of `busy` cycles:
the busy window is rounded up to a multiple of the poll period. -/
def pollWait (busy poll : Nat) : Nat := ((busy + poll - 1) / poll) * poll

/-- Polling never finishes before the device is ready. -/
theorem pollWait_ge {busy poll : Nat} (hp : 0 < poll) :
    busy ≤ pollWait busy poll := by
  unfold pollWait
  have h : busy + poll - 1 < ((busy + poll - 1) / poll + 1) * poll :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h' : busy + poll - 1 < (busy + poll - 1) / poll * poll + poll := by
    simpa [Nat.succ_mul] using h
  omega

/-- Polling overshoots the busy window by strictly less than one poll period. -/
theorem pollWait_lt {busy poll : Nat} (hp : 0 < poll) :
    pollWait busy poll < busy + poll := by
  unfold pollWait
  have h := Nat.div_mul_le_self (busy + poll - 1) poll
  omega

/-- The quantisation overhead of polling is at most `poll - 1` cycles. -/
theorem pollWait_le {busy poll : Nat} (hp : 0 < poll) :
    pollWait busy poll ≤ busy + poll - 1 := by
  have h := pollWait_lt (busy := busy) hp
  omega

/-- The polling instant is aligned to the poll period. -/
theorem pollWait_dvd (busy poll : Nat) : poll ∣ pollWait busy poll :=
  ⟨(busy + poll - 1) / poll, by unfold pollWait; rw [Nat.mul_comm]⟩

/-- A device that is already ready needs no wait. -/
theorem pollWait_zero (poll : Nat) : pollWait 0 poll = 0 := by
  unfold pollWait
  by_cases hp : poll = 0
  · simp [hp]
  · have hp' : 0 < poll := Nat.pos_of_ne_zero hp
    rw [Nat.div_eq_of_lt (by omega)]
    simp

theorem pollWait_mono (poll : Nat) {busy busy' : Nat} (h : busy ≤ busy') :
    pollWait busy poll ≤ pollWait busy' poll := by
  unfold pollWait
  have h' : busy + poll - 1 ≤ busy' + poll - 1 := by omega
  have hd : (busy + poll - 1) / poll ≤ (busy' + poll - 1) / poll :=
    Nat.div_le_div_right (c := poll) h'
  exact Nat.mul_le_mul_right poll hd

/-- The polling instant is the *least* aligned instant at or after the busy
window: no earlier multiple of the poll period is safe. -/
theorem pollWait_least {busy poll w : Nat} (hp : 0 < poll) (hb : busy ≤ w)
    (hd : poll ∣ w) : pollWait busy poll ≤ w := by
  obtain ⟨c, rfl⟩ := hd
  unfold pollWait
  have h2 : busy + poll - 1 < poll * c + poll := by omega
  have h2' : busy + poll - 1 < c * poll + poll := by
    rw [Nat.mul_comm poll c] at h2
    exact h2
  have h3 : busy + poll - 1 < (c + 1) * poll := by
    simpa [Nat.succ_mul] using h2'
  have h4 : (busy + poll - 1) / poll < c + 1 := (Nat.div_lt_iff_lt_mul hp).mpr h3
  have h5 : (busy + poll - 1) / poll ≤ c := by omega
  calc (busy + poll - 1) / poll * poll ≤ c * poll := Nat.mul_le_mul_right _ h5
    _ = poll * c := Nat.mul_comm _ _

/-! ## Open-loop waiting: a fixed timer -/

/-- Open-loop wait: the controller waits exactly `timer` cycles. -/
def timerWait (timer : Nat) : Nat := timer

/-- A timer at least `tR` covers the read busy window. -/
theorem timer_covers (p : OnfiProfile) {timer : Nat} (h : p.tR ≤ timer) :
    p.tR ≤ timerWait timer := h

/-- A timer shorter than `tR` would read before the array is ready. -/
def Premature (p : OnfiProfile) (timer : Nat) : Prop := timer < p.tR

/-- The safety condition of an open-loop timer is exactly `tR ≤ timer`. -/
theorem not_premature_iff (p : OnfiProfile) (timer : Nat) :
    ¬ Premature p timer ↔ p.tR ≤ timer := by
  unfold Premature
  omega

/-! ## Closed-loop waiting: polling with a timeout -/

/-- Polling with a timeout: finish at the first polling instant when the device
is ready, otherwise abort at `timeout`. -/
def timeoutWait (busy poll timeout : Nat) : Nat :=
  if busy ≤ timeout then pollWait busy poll else timeout

/-- A timeout at least as large as the busy window never fires early. -/
theorem timeout_safe {busy poll timeout : Nat} (h : busy ≤ timeout) :
    timeoutWait busy poll timeout = pollWait busy poll := by
  unfold timeoutWait
  rw [if_pos h]

/-- A timeout controller finishes within `timeout + poll - 1` cycles. -/
theorem timeout_bounded {busy poll timeout : Nat} (hp : 0 < poll) :
    timeoutWait busy poll timeout ≤ timeout + poll - 1 := by
  unfold timeoutWait
  split
  · have := pollWait_le (busy := busy) hp
    omega
  · omega

/-! ## Worst-case transaction latency -/

/-- **Read WCET.**  For any busy window `b` within the datasheet limit `tR`,
a polling reader finishes within `issue + tR + (poll - 1) + data` cycles: the
only cost of polling on top of the datasheet time is at most one poll period. -/
theorem read_poll_wcet (p : OnfiProfile) (poll b : Nat) (hp : 0 < poll)
    (hb : b ≤ p.tR) :
    readLatency p (pollWait b poll) ≤
      issueCycles p + p.tR + (poll - 1) + dataCycles p := by
  unfold readLatency
  have := pollWait_le (busy := b) hp
  omega

/-- An open-loop reader with a timer costs exactly the timer. -/
theorem read_timer_wcet (p : OnfiProfile) (timer : Nat) :
    readLatency p (timerWait timer) ≤ issueCycles p + timer + dataCycles p := by
  unfold readLatency timerWait
  omega

/-- **Erase WCET.** -/
theorem erase_poll_wcet (p : OnfiProfile) (poll b : Nat) (hp : 0 < poll)
    (hb : b ≤ p.tERS) :
    eraseLatency p (pollWait b poll) ≤
      issueCycles p + p.tERS + (poll - 1) + p.statusCycles := by
  unfold eraseLatency
  have := pollWait_le (busy := b) hp
  omega

/-- **Program WCET.** -/
theorem program_poll_wcet (p : OnfiProfile) (poll b : Nat) (hp : 0 < poll)
    (hb : b ≤ p.tPROG) :
    programLatency p (pollWait b poll) ≤
      issueCycles p + dataCycles p + p.tPROG + (poll - 1) + p.statusCycles := by
  unfold programLatency
  have := pollWait_le (busy := b) hp
  omega

/-! ## Retry loop -/

/-- One program attempt, including the status check. -/
def programAttempt (p : OnfiProfile) (wait : Nat) : Nat :=
  programLatency p wait

/-- The program retry loop; `r` is the number of failed attempts, so the cost
covers `r + 1` attempts. -/
def programLoop (p : OnfiProfile) (wait : Nat) : Nat → Nat
  | 0 => programAttempt p wait
  | r + 1 => programAttempt p wait + programLoop p wait r

/-- The retry loop costs `(r + 1)` attempts. -/
theorem programLoop_eq (p : OnfiProfile) (wait r : Nat) :
    programLoop p wait r = (r + 1) * programAttempt p wait := by
  induction r with
  | zero => simp [programLoop]
  | succ r ih =>
      simp [programLoop, ih]
      ring

/-- **Program retry WCET.**  A loop that fails at most `maxRetry` times costs
at most `(maxRetry + 1)` attempts. -/
theorem program_retry_wcet (p : OnfiProfile) (wait r : Nat)
    (hr : r ≤ p.maxRetry) :
    programLoop p wait r ≤ (p.maxRetry + 1) * programAttempt p wait := by
  rw [programLoop_eq]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ## Monotonicity in the datasheet parameters -/

/-- The read bound as a function of the profile. -/
def readBound (p : OnfiProfile) (poll : Nat) : Nat :=
  issueCycles p + p.tR + (poll - 1) + dataCycles p

/-- Increasing `tR` (a slower device) can only increase the read bound. -/
theorem readBound_mono_tR (p : OnfiProfile) (poll dt : Nat) :
    readBound p poll ≤ readBound { p with tR := p.tR + dt } poll := by
  unfold readBound issueCycles dataCycles
  simp

/-- The program bound as a function of the profile. -/
def programBound (p : OnfiProfile) (poll : Nat) : Nat :=
  issueCycles p + dataCycles p + p.tPROG + (poll - 1) + p.statusCycles

/-- Increasing `tPROG` can only increase the program bound. -/
theorem programBound_mono_tPROG (p : OnfiProfile) (poll dt : Nat) :
    programBound p poll ≤ programBound { p with tPROG := p.tPROG + dt } poll := by
  unfold programBound issueCycles dataCycles
  simp

end SilicaMine.Spec
