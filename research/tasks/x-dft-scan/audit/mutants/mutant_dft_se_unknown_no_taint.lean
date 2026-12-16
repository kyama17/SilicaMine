/-
MUTANT (must be rejected): `dftStepMut` selects with procedural two-state
branch semantics `if s.seQ = .one then shift else din` instead of frozen
`mux4`, so an unknown registered scan-enable `seQ = .x` falls through to the
functional branch and no longer generates known -> `.x` taint.  Killed by
`dft_x_scan_enable_taint`, `dftXSelectStream_x_at_eval`, `dft_x_nonvacuous`
and `dftScan_blocks_latencyRefines`: on a known clean chain cell with known
`.zero` shift source and known `.one` functional data under `seQ = .x`, the
contract requires `.x` while the mutant returns `.one`.
-/
import SilicaMine.Spec.XDftScan

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: procedural two-state branch, unknown `seQ` samples din. -/
def dftStepMut (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := if s.seQ = .one then dftShiftSource W s i j else i.din j,
          underRst := false, muxX := false } }

/-- Concrete `W = 2` state in unknown registered mode with clean chain. -/
def mutUnknownModeState : DftState 2 where
  seQ := .x
  chain := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Input with known zero shift source and known `.one` data at cell 0. -/
def mutTaintInput : DftInput 2 where
  scanEn := .zero
  sin := .zero
  din := fun k => if k = 0 then .one else .zero

/-- The kill: contract requires unknown-mode merge of known `.zero`/`.one`
branches to taint cell 0 to `.x`, but the procedural branch returns `.one`. -/
theorem mutant_dft_se_unknown_no_taint :
    ((dftStepMut 2 mutUnknownModeState mutTaintInput).chain 0).reg = .x := by
  simp [dftStepMut, mutUnknownModeState, mutTaintInput]

end SilicaMine.Spec.Mutants
