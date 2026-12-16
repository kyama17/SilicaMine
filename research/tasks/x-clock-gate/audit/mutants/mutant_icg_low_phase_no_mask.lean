/-
MUTANT (must be rejected): `clockGatedClk` ignores the known-low clock mask
and returns `enQ` directly, so `clk = .zero` with `enQ = .x` produces an
unknown gated clock instead of masking to `.zero` and over-taints/breaks the
hold.  Killed by `clock_x_low_phase_masks_unknown_enable`: with `clk = .zero`
and unknown `enQ = .x`, the contract requires gated clock `.zero`, no edge,
and a known data lane held unchanged, while the mutant yields `.x`.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant gated clock: ignores the clock pin and its known-low masking. -/
def clockGatedClkMut (_clk enQ : FourState) : FourState := enQ

/-- Mutant step using the unmasked gated clock. -/
def clockStepMut {W : Nat} (s : ClockState W) (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClkMut i.clk s.enQ
  { enQ := clockLatchNext i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKind s.clkQ gclk i.glitch) }

def mutState : ClockState 2 where
  enQ := .x
  clkQ := .zero
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

def mutInput : ClockInput 2 where
  clk := .zero
  en := .zero
  glitch := false
  din := fun _ => .zero

/-- The kill: contract requires known-low `clk` to mask unknown `enQ` to a
known `.zero` gated clock, but the mutant yields `.x`. -/
theorem mutant_icg_low_phase_no_mask :
    clockGatedClkMut mutInput.clk mutState.enQ = .zero := by
  simp [clockGatedClkMut, mutState, mutInput]

end SilicaMine.Spec.Mutants
