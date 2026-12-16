/-
MUTANT (must be rejected): `dftShiftSourceMut` ignores the predecessor chain
cell (always known `.zero` for non-zero cells), so in scan mode `seQ = .one`
an `.x` cell no longer bleeds along the shift chain into the next known cell.
Killed by `dft_x_shift_bleeds_next_cell`: on a scan-mode state with chain cell
0 `.x` and clean neighbour cell 1 known `.zero`, the contract requires next
cell 1 `.x`, while the mutant returns `.zero`.
-/
import SilicaMine.Spec.XDftScan

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant shift source: ignores predecessor registers and forces `.zero`. -/
def dftShiftSourceMut (W : Nat) (_s : DftState W) (i : DftInput W) (j : Fin W) :
    FourState :=
  if j.val = 0 then i.sin else .zero

/-- Mutant transition: holds `.x` but uses the non-propagating shift source. -/
def dftStepMut (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := mux4 s.seQ (dftShiftSourceMut W s i j) (i.din j),
          underRst := false, muxX := false } }

/-- Concrete scan-mode state: cell 0 `.x`, clean neighbour cell 1 `.zero`. -/
def mutBleedState : DftState 2 where
  seQ := .one
  chain := fun k =>
    if k = 0 then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- All-known scan input with `.zero` din. -/
def mutScanInput : DftInput 2 where
  scanEn := .one
  sin := .zero
  din := fun _ => .zero

/-- The kill: contract requires scan-shift X-bleed into clean cell 1, but the
mutant returns `.zero`. -/
theorem mutant_dft_shift_no_bleed :
    ((dftStepMut 2 mutBleedState mutScanInput).chain 1).reg = .x := by
  simp [dftStepMut, dftShiftSourceMut, mutBleedState, mutScanInput, mux4]

end SilicaMine.Spec.Mutants
