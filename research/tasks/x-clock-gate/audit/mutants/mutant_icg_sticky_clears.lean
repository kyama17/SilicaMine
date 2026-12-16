/-
MUTANT (must be rejected): the data update drops `.x` preservation — on a
no-edge hold a register already `.x` is overwritten by the known `din` — so a
data lane `.x` does not persist.  Killed by
`clock_x_latch_clears_data_stays_x`, `clock_x_sticky_persistence`,
`clockXStream_x_at_eval` (at l >= 1), `clock_x_unbounded_persistence`,
`clock_x_nonvacuous` and `clockGate_blocks_latencyRefines` (at l >= 1): with a
known low-phase clear and old lane `.x`, the contract requires `.x` to stay,
but the mutant returns `.zero`.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant data update: a no-edge hold lets known `din` clear an `.x` lane. -/
def clockDataNextMut {W : Nat} (s : ClockState W) (i : ClockInput W)
    (kind : ClockEdgeKind) : XStateW W :=
  match kind with
  | .none =>
      fun j =>
        if (s.data j).reg = .x then
          { reg := i.din j, underRst := false, muxX := false }
        else s.data j
  | .rise => fun j => xStep (s.data j) (clockToSkidInput i j)
  | .unknown =>
      fun j =>
        { reg := mux4 .x (i.din j) (s.data j).reg,
          underRst := false,
          muxX := false }

/-- Mutant step using the non-sticky hold. -/
def clockStepMut {W : Nat} (s : ClockState W) (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNext i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNextMut s i (clockEdgeKind s.clkQ gclk i.glitch) }

def mutState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

def mutInput : ClockInput 2 where
  clk := .zero
  en := .zero
  glitch := false
  din := fun _ => .zero

/-- The kill: contract requires the already-`.x` lane 0 to stay `.x` while a
known low-phase clear updates the latch, but the mutant returns `.zero`. -/
theorem mutant_icg_sticky_clears :
    ((clockStepMut mutState mutInput).data 0).reg = .x := by
  simp [clockStepMut, clockDataNextMut, clockEdgeKind, mutState, mutInput,
    clockGatedClk, clockLatchNext, and4]

end SilicaMine.Spec.Mutants
