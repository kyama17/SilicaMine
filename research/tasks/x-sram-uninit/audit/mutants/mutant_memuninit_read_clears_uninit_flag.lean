/-
MUTANT (must be rejected): `memUninitStep`'s no-write branch clears the
uninitialized flag `underRst` on the addressed cell while leaving `reg = .x`,
so an unwritten cell is falsely marked initialized after read-only accesses.
Killed by `memUninit_unwritten_persists` and
`memUninitStream_uninit_at_eval`: on `memUninitStream 0` at D = 2 every cycle
is a read-only access to cell 0, so the contract requires cell 0 to keep
`underRst = true`; the mutant clears it at the first cycle, so the assertion
below cannot elaborate.
-/
import SilicaMine.Spec.XSramUninit

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: a no-write access clears the uninitialized flag at `waddr`. -/
def memUninitStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    Function.update s i.waddr
      { reg := i.din, underRst := false, muxX := false }
  else
    Function.update s i.waddr
      { reg := (s i.waddr).reg, underRst := false, muxX := (s i.waddr).muxX }

/-- Mutant circuit: same uninitialized init and identity output as contract. -/
def memUninitCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := memUninitStepMut s i
  out s := s

/-- The kill: on the no-write witness stream, cell 0 must stay uninitialized
(`underRst = true`) at cycle `1 + 0`.  The mutant clears the flag on the
read-only cycle. -/
theorem mutant_memuninit_read_clears_uninit_flag :
    (((memUninitCircuitMut 2).eval (memUninitStream (0 : Fin 2)) (1 + 0)) 0).underRst = true := by
  simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuitMut, memUninitStepMut,
    memUninitStream]

end SilicaMine.Spec.Mutants
