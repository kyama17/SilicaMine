/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: the contract requires unknown
registered scan-enable selection `s.seQ = .x` **or** `.z` to merge the two
known branches via `mux4` (equal branches stay known, unequal known branches
generate a known -> `.x` taint).  A plausible procedural two-state reading
treats `.z` as a known falsey select and falls through to the functional
`din` branch.  Then unknown `.z` scan-enable no longer taints a clean cell
with known `.zero` shift source and known `.one` functional data, contradicting
the contract's unknown-select taint requirement when the unknown select is
`.z`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XDftScan

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant mux: `.z` is silently treated as the functional branch instead of
an unknown select merge. -/
def mux4IndepZ (sel t f : FourState) : FourState :=
  match sel with
  | .zero => f
  | .one => t
  | .x => if t = f then t else .x
  | .z => f

/-- Mutant transition: `.x` merges as required, `.z` silently samples `din`. -/
def dftStepIndepZ (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := mux4IndepZ s.seQ (dftShiftSource W s i j) (i.din j),
          underRst := false, muxX := false } }

/-- Clean `W = 2` chain cell 0 with registered mode `.z`. -/
def indepZState : DftState 2 where
  seQ := .z
  chain := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Known `.zero` shift source and known `.one` functional data at cell 0. -/
def indepZInput : DftInput 2 where
  scanEn := .zero
  sin := .zero
  din := fun k => if k = 0 then .one else .zero

/-- The kill: the contract requires unknown (`.x` or `.z`) registered select
to merge `.zero` and `.one` into `.x`; the mutant returns `.one`. -/
theorem indep_dft_z_select_no_taint :
    ((dftStepIndepZ 2 indepZState indepZInput).chain 0).reg = .x := by
  simp [dftStepIndepZ, mux4IndepZ, indepZState, indepZInput]

end SilicaMine.Spec.Mutants
