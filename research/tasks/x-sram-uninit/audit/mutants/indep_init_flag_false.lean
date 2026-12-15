/-
INDEPENDENT MUTANT (Stage 4, authored from contract.json `nl_spec` /
`frozen_definitions` only; not copied from the implementer mutants): the
circuit initializes every cell's data register to `.x` but starts the
per-cell uninitialized flag `underRst` at `false`, collapsing the contract's
flag/data separation (`init := fun _ => { reg := .x, underRst := true,
muxX := false }`).  Under the contract, an unwritten cell must remain the
exact uninitialized cell `{ reg := .x, underRst := true, muxX := false }`
on the explicit no-write stream `memUninitStream a`.  The mutant leaves
`underRst = false`, so the contract assertion below cannot elaborate.
-/
import SilicaMine.Spec.XSramUninit

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant circuit: all cells start with `.x` data but already-marked
initialized flag `underRst = false`; the sparse write step is unchanged. -/
def memUninitCircuitIndepInitFlagFalse (D : Nat) :
    SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .x, underRst := false, muxX := false }
  next s i := memUninitStep s i
  out s := s

/-- Contract kill: on the no-write witness stream at `D = 2`, unwritten
cell 0 must still be exactly the uninitialized cell at cycle 1 (including
`underRst = true`).  The mutant starts it at `underRst = false`. -/
theorem indep_init_flag_false_kill :
    ((memUninitCircuitIndepInitFlagFalse 2).eval (memUninitStream (0 : Fin 2)) 1) 0 =
      { reg := .x, underRst := true, muxX := false } := by
  simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuitIndepInitFlagFalse,
    memUninitStep, memUninitStream]

end SilicaMine.Spec.Mutants
