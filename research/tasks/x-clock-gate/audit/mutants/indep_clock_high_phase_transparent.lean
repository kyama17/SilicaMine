/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: the ICG enable latch is
transparent in the high clock phase (`clk = .one` takes `en` instead of
holding `enQ`).  The contract's `clock_x_latch_holds_high_phase` requires that
with `clk = .one`, a known `enQ` and no glitch the latch output still equals
the old `enQ` (independent of `en` changes).  With old `enQ = .one` and a
known low `en = .zero` in the high phase, the mutant overwrites the latch with
`.zero` instead of holding `.one`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant latch: high phase is transparent to `en` instead of holding. -/
def clockLatchNextIndepTransparentHigh (clk en enQ : FourState) : FourState :=
  if clk = .zero then en
  else if clk = .one then en
  else if en = enQ then en
  else .x

/-- Mutant step using the non-holding high-phase latch. -/
def clockStepIndepTransparentHigh {W : Nat} (s : ClockState W)
    (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNextIndepTransparentHigh i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKind s.clkQ gclk i.glitch) }

def indepHighHoldState : ClockState 2 where
  enQ := .one
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

def indepHighHoldInput : ClockInput 2 where
  clk := .one
  en := .zero
  glitch := false
  din := fun _ => .zero

/-- The kill: the contract requires the high-phase latch to hold old `enQ`
(`.one`) regardless of `en`, but the transparent mutant outputs `.zero`. -/
theorem indep_clock_high_phase_transparent :
    (clockStepIndepTransparentHigh indepHighHoldState indepHighHoldInput).enQ =
      indepHighHoldState.enQ := by
  simp [clockStepIndepTransparentHigh, clockLatchNextIndepTransparentHigh,
    indepHighHoldState, indepHighHoldInput]

end SilicaMine.Spec.Mutants
