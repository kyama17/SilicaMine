/-
MUTANT (must be rejected): `dftStepMut` does not register scan-enable into
`seQ` (forces `seQ := .zero`) and selects the mux with the combinational
`i.scanEn` instead of the registered mode state, removing scan-enable
mode/data state separation.  Killed by `dft_x_mode_separation`,
`dftXSelectStream_x_at_eval`, `dft_x_nonvacuous` and
`dftScan_blocks_latencyRefines`: sampling known scan-enable `.one` must update
the output registered mode to `.one`, while the mutant leaves it `.zero`.
-/
import SilicaMine.Spec.XDftScan

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: unregistered `seQ := .zero`, combinational select. -/
def dftStepMut (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := .zero
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := mux4 i.scanEn (dftShiftSource W s i j) (i.din j),
          underRst := false, muxX := false } }

/-- Concrete state with already-`.x` cell 1 and known functional mode. -/
def mutModeState : DftState 2 where
  seQ := .zero
  chain := fun k =>
    if k = 1 then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Known scan-enable `.one` input. -/
def mutScanEnOneInput : DftInput 2 where
  scanEn := .one
  sin := .zero
  din := fun _ => .zero

/-- The kill: contract requires registered mode `.one` after sampling known
`.one`, but the mutant forces `.zero`. -/
theorem mutant_dft_seQ_not_registered :
    (dftStepMut 2 mutModeState mutScanEnOneInput).seQ = .one := by
  simp [dftStepMut]

end SilicaMine.Spec.Mutants
