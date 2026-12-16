/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: the scan-chain shift direction
is reversed, with each cell `j > 0` taking its successor cell `j + 1` instead
of the predecessor `j - 1` required by the contract (cell 0 still takes
`sin`).  In scan mode `seQ = .one`, an `.x` cell `j` must bleed forward into
the next cell `k` with `k.val = j.val + 1`; under the reversed shift source
cell 1 of a `W = 2` chain reads past the end (fallback `.zero`), so a clean
neighbour cell stays known `.zero` instead of being bled to `.x`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XDftScan

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant shift source: successor cell instead of predecessor. -/
def dftShiftSourceIndepRev (W : Nat) (s : DftState W) (i : DftInput W)
    (j : Fin W) : FourState :=
  if j.val = 0 then i.sin
  else if h : j.val + 1 < W then (s.chain ⟨j.val + 1, h⟩).reg
  else .zero

/-- Mutant transition: same hold branch and mux4, reversed shift direction. -/
def dftStepIndepRev (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := mux4 s.seQ (dftShiftSourceIndepRev W s i j) (i.din j),
          underRst := false, muxX := false } }

/-- `W = 2` scan-mode state: cell 0 `.x`, clean neighbour cell 1 `.zero`. -/
def indepRevState : DftState 2 where
  seQ := .one
  chain := fun k =>
    if k = 0 then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- All-known scan input with `.zero` shift and functional data. -/
def indepRevInput : DftInput 2 where
  scanEn := .one
  sin := .zero
  din := fun _ => .zero

/-- The kill: the contract requires scan-shift forward X-bleed from cell 0
into clean cell 1; the reversed shift source returns `.zero`. -/
theorem indep_dft_shift_reverse_bleed :
    ((dftStepIndepRev 2 indepRevState indepRevInput).chain 1).reg = .x := by
  simp [dftStepIndepRev, dftShiftSourceIndepRev, indepRevState, indepRevInput,
    mux4]

end SilicaMine.Spec.Mutants
