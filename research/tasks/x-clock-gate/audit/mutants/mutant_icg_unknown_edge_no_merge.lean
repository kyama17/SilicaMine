/-
MUTANT (must be rejected): ambiguous/glitch captures overwrite the old data
register with the new known `din` instead of the frozen `mux4 .x new old`
merge, so a differing known lane is not tainted known -> `.x`.  Killed by
`clock_x_unknown_gclk_taints_data`, `clock_x_glitch_taints_known_data`,
`clock_x_merge_taints_only_differing_lane`, `clockXStream_x_at_eval`,
`clock_x_nonvacuous` and `clockGate_blocks_latencyRefines`: with old `.one`
and new `.zero` under a glitch/unknown edge, the contract requires `.x` while
the mutant returns `.zero`.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant data update: unknown/glitch captures take new `din` only. -/
def clockDataNextMut {W : Nat} (s : ClockState W) (i : ClockInput W)
    (kind : ClockEdgeKind) : XStateW W :=
  match kind with
  | .none => s.data
  | .rise => fun j => xStep (s.data j) (clockToSkidInput i j)
  | .unknown =>
      fun j =>
        { reg := i.din j,
          underRst := false,
          muxX := false }

/-- Mutant step using the overwriting unknown-capture update. -/
def clockStepMut {W : Nat} (s : ClockState W) (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNext i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNextMut s i (clockEdgeKind s.clkQ gclk i.glitch) }

def mutState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

def mutInput : ClockInput 2 where
  clk := .zero
  en := .zero
  glitch := true
  din := fun _ => .zero

/-- The kill: contract requires the glitch/ambiguous capture to taint lane 0
known `.one` -> `.x`, but the overwriting mutant returns `.zero`. -/
theorem mutant_icg_unknown_edge_no_merge :
    ((clockStepMut mutState mutInput).data 0).reg = .x := by
  simp [clockStepMut, clockDataNextMut, clockEdgeKind, mutState, mutInput,
    clockGatedClk, clockLatchNext, and4]

end SilicaMine.Spec.Mutants
