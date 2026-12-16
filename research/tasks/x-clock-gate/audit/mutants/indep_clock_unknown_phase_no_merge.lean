/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: for an unknown clock phase
(`clk = .x` or `.z`) the ICG latch simply holds the old `enQ` instead of
merging the transparent (`en`) and hold (`enQ`) outcomes.  The contract's
`clock_x_icg_unknown_phase_taint` requires conflicting known `en = .zero` and
old latch `enQ = .one` under unknown clock phase to merge to `.x`.  The mutant
keeps `.one`, dropping the unknown-phase known -> `.x` transition.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant latch: unknown clock phase holds old `enQ` (no transparent/hold
merge). -/
def clockLatchNextIndepUnknownHold (clk en enQ : FourState) : FourState :=
  if clk = .zero then en
  else if clk = .one then enQ
  else enQ

/-- Mutant step using the non-merging unknown-phase latch. -/
def clockStepIndepUnknownHold {W : Nat} (s : ClockState W)
    (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNextIndepUnknownHold i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKind s.clkQ gclk i.glitch) }

def indepUnknownPhaseState : ClockState 2 where
  enQ := .one
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

def indepUnknownPhaseInput : ClockInput 2 where
  clk := .x
  en := .zero
  glitch := false
  din := fun _ => .zero

/-- The kill: the contract requires an unknown clock phase with conflicting
known `en = .zero` and old `enQ = .one` to merge to `.x`, but the mutant holds
`.one`. -/
theorem indep_clock_unknown_phase_no_merge :
    (clockStepIndepUnknownHold indepUnknownPhaseState
      indepUnknownPhaseInput).enQ = .x := by
  simp [clockStepIndepUnknownHold, clockLatchNextIndepUnknownHold,
    indepUnknownPhaseState, indepUnknownPhaseInput]

end SilicaMine.Spec.Mutants
