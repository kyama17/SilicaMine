/-
MUTANT (must be rejected): `dftStepMut` removes the current-`.x` hold branch
of `dftStep` and always updates from `mux4`, so a chain `.x` cell is
overwritten by known mode/data and does not persist.  Killed by
`dft_x_sticky_persistence`, `dft_x_mode_separation`,
`dftXSelectStream_x_at_eval` (at `l >= 1`), `dft_x_unbounded_persistence`,
`dft_x_nonvacuous` and `dftScan_blocks_latencyRefines`: on a known functional
mode state with chain cell 0 `.x`, the contract requires `.x` to persist
while the mutant writes the known `.one` input.
-/
import SilicaMine.Spec.XDftScan

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: no `.x` hold branch; every cell is recomputed. -/
def dftStepMut (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      { reg := mux4 s.seQ (dftShiftSource W s i j) (i.din j),
        underRst := false, muxX := false } }

/-- Concrete state with chain cell 0 already `.x` and known functional mode. -/
def mutStickyState : DftState 2 where
  seQ := .zero
  chain := fun k =>
    if k = 0 then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Input with known `.one` functional data at cell 0. -/
def mutClearInput : DftInput 2 where
  scanEn := .zero
  sin := .zero
  din := fun _ => .one

/-- The kill: contract requires the already-`.x` chain cell to remain `.x`,
but the mutant overwrites it with known `.one`. -/
theorem mutant_dft_sticky_clears :
    ((dftStepMut 2 mutStickyState mutClearInput).chain 0).reg = .x := by
  simp [dftStepMut, mutStickyState, mutClearInput, dftShiftSource, mux4]

end SilicaMine.Spec.Mutants
