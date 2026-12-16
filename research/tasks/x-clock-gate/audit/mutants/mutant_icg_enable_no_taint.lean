/-
MUTANT (must be rejected): transparent low phase ignores an unknown enable
(`en = .x`) and holds the old latch `enQ` instead of taking `en`, so the ICG
latch no longer has a known -> `.x` transition.  Killed by
`clock_x_icg_unknown_enable_taint`, `clockXStream_x_at_eval`,
`clock_x_nonvacuous` and `clockGate_blocks_latencyRefines`: from known old
latch `.zero`, `clk = .zero` and `en = .x`, the contract requires `.x` while
the mutant keeps `.zero`.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant latch: low phase suppresses unknown-enable taint. -/
def clockLatchNextMut (clk en enQ : FourState) : FourState :=
  if clk = .zero then (if en = .x then enQ else en)
  else if clk = .one then enQ
  else if en = enQ then en
  else .x

/-- Mutant step using the suppressing latch. -/
def clockStepMut {W : Nat} (s : ClockState W) (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNextMut i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKind s.clkQ gclk i.glitch) }

def mutState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

def mutInput : ClockInput 2 where
  clk := .zero
  en := .x
  glitch := false
  din := fun _ => .zero

/-- The kill: contract requires low-phase unknown enable to taint the known
old latch to `.x`, but the mutant holds `.zero`. -/
theorem mutant_icg_enable_no_taint :
    (clockStepMut mutState mutInput).enQ = .x := by
  simp [clockStepMut, clockLatchNextMut, mutState, mutInput]

end SilicaMine.Spec.Mutants
