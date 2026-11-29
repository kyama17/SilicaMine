import Mathlib.Tactic

set_option autoImplicit false

/-!
# G2 skeleton: `nand-onfi`

Frozen signatures for the ONFI 6.0 timing contract.  Bodies are left open; this
file lives outside `SilicaMine/` so the production build never sees a
placeholder.  Typecheck with:

    lake env lean research/tasks/nand-onfi/sketches/Skeleton.lean
-/

namespace SilicaMine.Spec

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

def OnfiCmd.code : OnfiCmd → Nat
  | .read => 0x00
  | .readConfirm => 0x30
  | .program => 0x80
  | .programConfirm => 0x10
  | .erase => 0x60
  | .eraseConfirm => 0xD0
  | .readStatus => 0x70
  | .reset => 0xFF

def readSequence : List OnfiCmd := [.read, .readConfirm]
def programSequence : List OnfiCmd := [.program, .programConfirm]
def eraseSequence : List OnfiCmd := [.erase, .eraseConfirm]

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

def dataCycles (p : OnfiProfile) : Nat := p.pageBytes * p.cyclePerByte
def issueCycles (p : OnfiProfile) : Nat := p.cmdCycles + p.addrCycles
def readLatency (p : OnfiProfile) (wait : Nat) : Nat := issueCycles p + wait + dataCycles p
def programLatency (p : OnfiProfile) (wait : Nat) : Nat :=
  issueCycles p + dataCycles p + wait + p.statusCycles
def eraseLatency (p : OnfiProfile) (wait : Nat) : Nat :=
  issueCycles p + wait + p.statusCycles

def pollWait (busy poll : Nat) : Nat := ((busy + poll - 1) / poll) * poll

theorem pollWait_ge {busy poll : Nat} (hp : 0 < poll) :
    busy ≤ pollWait busy poll := sorry

theorem pollWait_lt {busy poll : Nat} (hp : 0 < poll) :
    pollWait busy poll < busy + poll := sorry

theorem pollWait_le {busy poll : Nat} (hp : 0 < poll) :
    pollWait busy poll ≤ busy + poll - 1 := sorry

theorem pollWait_dvd (busy poll : Nat) : poll ∣ pollWait busy poll := sorry

theorem pollWait_zero (poll : Nat) : pollWait 0 poll = 0 := sorry

theorem pollWait_mono (poll : Nat) {busy busy' : Nat} (h : busy ≤ busy') :
    pollWait busy poll ≤ pollWait busy' poll := sorry

theorem pollWait_least {busy poll w : Nat} (hp : 0 < poll) (hb : busy ≤ w)
    (hd : poll ∣ w) : pollWait busy poll ≤ w := sorry

def timerWait (timer : Nat) : Nat := timer

theorem timer_covers (p : OnfiProfile) {timer : Nat} (h : p.tR ≤ timer) :
    p.tR ≤ timerWait timer := sorry

def Premature (p : OnfiProfile) (timer : Nat) : Prop := timer < p.tR

theorem not_premature_iff (p : OnfiProfile) (timer : Nat) :
    ¬ Premature p timer ↔ p.tR ≤ timer := sorry

def timeoutWait (busy poll timeout : Nat) : Nat :=
  if busy ≤ timeout then pollWait busy poll else timeout

theorem timeout_safe {busy poll timeout : Nat} (h : busy ≤ timeout) :
    timeoutWait busy poll timeout = pollWait busy poll := sorry

theorem timeout_bounded {busy poll timeout : Nat} (hp : 0 < poll) :
    timeoutWait busy poll timeout ≤ timeout + poll - 1 := sorry

theorem read_poll_wcet (p : OnfiProfile) (poll b : Nat) (hp : 0 < poll)
    (hb : b ≤ p.tR) :
    readLatency p (pollWait b poll) ≤
      issueCycles p + p.tR + (poll - 1) + dataCycles p := sorry

theorem read_timer_wcet (p : OnfiProfile) (timer : Nat) :
    readLatency p (timerWait timer) ≤ issueCycles p + timer + dataCycles p := sorry

theorem erase_poll_wcet (p : OnfiProfile) (poll b : Nat) (hp : 0 < poll)
    (hb : b ≤ p.tERS) :
    eraseLatency p (pollWait b poll) ≤
      issueCycles p + p.tERS + (poll - 1) + p.statusCycles := sorry

theorem program_poll_wcet (p : OnfiProfile) (poll b : Nat) (hp : 0 < poll)
    (hb : b ≤ p.tPROG) :
    programLatency p (pollWait b poll) ≤
      issueCycles p + dataCycles p + p.tPROG + (poll - 1) + p.statusCycles := sorry

def programAttempt (p : OnfiProfile) (wait : Nat) : Nat := programLatency p wait

def programLoop (p : OnfiProfile) (wait : Nat) : Nat → Nat
  | 0 => programAttempt p wait
  | r + 1 => programAttempt p wait + programLoop p wait r

theorem programLoop_eq (p : OnfiProfile) (wait r : Nat) :
    programLoop p wait r = (r + 1) * programAttempt p wait := sorry

theorem program_retry_wcet (p : OnfiProfile) (wait r : Nat)
    (hr : r ≤ p.maxRetry) :
    programLoop p wait r ≤ (p.maxRetry + 1) * programAttempt p wait := sorry

def readBound (p : OnfiProfile) (poll : Nat) : Nat :=
  issueCycles p + p.tR + (poll - 1) + dataCycles p

theorem readBound_mono_tR (p : OnfiProfile) (poll dt : Nat) :
    readBound p poll ≤ readBound { p with tR := p.tR + dt } poll := sorry

def programBound (p : OnfiProfile) (poll : Nat) : Nat :=
  issueCycles p + dataCycles p + p.tPROG + (poll - 1) + p.statusCycles

theorem programBound_mono_tPROG (p : OnfiProfile) (poll dt : Nat) :
    programBound p poll ≤ programBound { p with tPROG := p.tPROG + dt } poll := sorry

end SilicaMine.Spec
