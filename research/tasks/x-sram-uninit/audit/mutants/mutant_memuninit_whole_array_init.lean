/-
MUTANT (must be rejected): `memUninitStep`'s asserted-write branch initializes
*every* cell to `{ reg := din, underRst := false, muxX := false }` instead of
sparsely updating `waddr` via `Function.update`, violating clean-neighbour
preservation.  Killed by the second conjunct of
`memUninit_write_initializes_only_target` and `memUninit_unwritten_persists`:
at D = 2, a cycle-0 write to cell 0 must leave neighbour cell 1 as the
uninitialized cell `{ reg := .x, underRst := true, muxX := false }`; the
mutant overwrites cell 1 with `.one`, so the assertion below cannot elaborate.
-/
import SilicaMine.Spec.XSramUninit

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: an asserted write initializes the whole array. -/
def memUninitStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    fun _ => { reg := i.din, underRst := false, muxX := false }
  else s

/-- Mutant circuit: same uninitialized init and identity output as contract. -/
def memUninitCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := memUninitStepMut s i
  out s := s

/-- Cycle-0 write to cell 0, then a read-only cycle. -/
def w2WriteThenRead : Nat → SRAMInput 2 := fun n =>
  if n = 0 then
    { waddr := 0, raddr := 1, we := .one, re := .zero, din := .one }
  else
    { waddr := 1, raddr := 1, we := .zero, re := .one, din := .one }

/-- The kill: clean neighbour cell 1 must remain the exact uninitialized
cell at cycle 1.  The mutant overwrites it with the target's `.one`. -/
theorem mutant_memuninit_whole_array_init :
    ((memUninitCircuitMut 2).eval w2WriteThenRead 1) 1 =
      { reg := .x, underRst := true, muxX := false } := by
  simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuitMut, memUninitStepMut,
    w2WriteThenRead]

end SilicaMine.Spec.Mutants
