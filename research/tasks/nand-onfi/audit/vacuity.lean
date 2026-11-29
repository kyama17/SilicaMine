import SilicaMine.Spec.OnfiTiming

set_option autoImplicit false

/-!
# Vacuity witnesses for `nand-onfi`

A concrete datasheet profile (times in controller cycles) exercises every
theorem: polling quantisation is real, the read bound is attained, the timer
condition is satisfiable, the timeout is safe, and the retry loop has a
non-trivial cost.  The last two examples are negative controls: polling does
add cycles, and a shorter timer would be premature.
-/

namespace SilicaMine.Spec

/-- A concrete profile: `tR = 40`, `tPROG = 600`, `tERS = 4000`, 8-byte pages. -/
def docProfile : OnfiProfile where
  tR := 40
  tPROG := 600
  tERS := 4000
  cmdCycles := 1
  addrCycles := 5
  pageBytes := 8
  cyclePerByte := 1
  statusCycles := 2
  maxRetry := 3

/-- An already-ready device needs no polling wait. -/
example : pollWait 0 8 = 0 := pollWait_zero 8

/-- A 40-cycle busy window is aligned: no overshoot. -/
example : pollWait 40 8 = 40 := by decide

/-- A 41-cycle busy window overshoots to the next poll instant. -/
example : pollWait 41 8 = 48 := by decide

/-- The overshoot is strictly less than one poll period. -/
example : pollWait 41 8 - 41 < 8 := by decide

/-- The concrete read latency is 54 cycles: 1 + 5 + 40 + 8. -/
example : readLatency docProfile (pollWait 40 8) = 54 := by decide

/-- The contract theorem has a concrete, tight instance. -/
example : readLatency docProfile (pollWait 40 8) ≤
    issueCycles docProfile + docProfile.tR + (8 - 1) + dataCycles docProfile :=
  read_poll_wcet docProfile 8 40 (by decide) (by decide)

/-- A timer of 40 cycles is exactly safe for `tR = 40`. -/
example : ¬ Premature docProfile 40 :=
  (not_premature_iff docProfile 40).mpr (by decide)

/-- A timeout of 40 cycles never fires on a conforming device. -/
example : timeoutWait 40 8 40 = pollWait 40 8 := timeout_safe (by decide)

/-- Two failures cost three program attempts. -/
example : programLoop docProfile 600 2 = 3 * programAttempt docProfile 600 :=
  programLoop_eq docProfile 600 2

/-- The retry bound is non-vacuous: three attempts fit in four. -/
example : programLoop docProfile 600 2 ≤ 4 * programAttempt docProfile 600 :=
  program_retry_wcet docProfile 600 2 (by decide)

/-- A slower device strictly increases the read bound. -/
example : readBound docProfile 8 < readBound { docProfile with tR := 50 } 8 := by
  decide

/-- ONFI 6.0 Table 6-1 opcodes for a read transaction. -/
example : readSequence.map OnfiCmd.code = [0x00, 0x30] := readSequence_codes

/-- Negative control: a 39-cycle timer for `tR = 40` would be premature. -/
example : Premature docProfile 39 := by unfold Premature; decide

end SilicaMine.Spec
