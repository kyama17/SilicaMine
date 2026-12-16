/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: the explicit gated-clock
`glitch` event is ignored when classifying the edge, so a glitch during a
stable known-high gated clock is classified as no edge rather than `.unknown`.
The contract requires `glitch = true` to force `.unknown` and
`clock_x_glitch_taints_known_data` requires a differing known lane (old `.one`,
new `.zero`) to taint to `.x`.  Under this mutant old gated level `.one` and
new gated level `.one` with `glitch = true` classify as `.none`, so the old
data lane stays `.one`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XClockGate

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant edge classifier: ignores the glitch input entirely. -/
def clockEdgeKindIndepNoGlitch (oldGated newGated : FourState)
    (_glitch : Bool) : ClockEdgeKind :=
  if newGated = .zero then .none
  else if newGated = .one then
    if oldGated = .zero then .rise
    else if oldGated = .one then .none
    else .unknown
  else .unknown

/-- Mutant step using the glitch-ignoring edge classifier. -/
def clockStepIndepNoGlitch {W : Nat} (s : ClockState W)
    (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNext i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKindIndepNoGlitch s.clkQ gclk i.glitch) }

def indepGlitchState : ClockState 2 where
  enQ := .one
  clkQ := .one
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

def indepGlitchInput : ClockInput 2 where
  clk := .one
  en := .zero
  glitch := true
  din := fun _ => .zero

/-- The kill: the contract requires `glitch = true` to taint old `.one` vs
new `.zero` lane 0 to `.x`, but the glitch-ignoring mutant classifies `.none`
and holds old `.one`. -/
theorem indep_clock_glitch_ignored :
    ((clockStepIndepNoGlitch indepGlitchState indepGlitchInput).data 0).reg =
      .x := by
  simp [clockStepIndepNoGlitch, clockEdgeKindIndepNoGlitch, indepGlitchState,
    indepGlitchInput, clockGatedClk, and4, clockDataNext]

end SilicaMine.Spec.Mutants
