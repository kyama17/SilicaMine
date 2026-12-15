/-
MUTANT (must be rejected): `memUninitStep`'s asserted-write branch sets
`reg := din` but leaves the per-cell uninitialized flag `underRst` at its old
value instead of clearing it to `false`.  Killed by
`memUninit_write_initializes_only_target` / `memUninit_nonvacuous`: a cycle-0
write to cell 0 initializes its data but the mutant leaves cell 0 marked
uninitialized, so the assertion below (target flag `false` at cycle 1) cannot
elaborate.
-/
import SilicaMine.Spec.XSramUninit

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: asserted write stores `din` but copies the old uninit flag. -/
def memUninitStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    Function.update s i.waddr
      { reg := i.din, underRst := (s i.waddr).underRst, muxX := false }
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

/-- The kill: the contract requires the written target cell 0 to have
`underRst = false` at cycle 1.  The mutant keeps it `true`. -/
theorem mutant_memuninit_write_keeps_uninit_flag :
    (((memUninitCircuitMut 2).eval w2WriteThenRead 1) 0).underRst = false := by
  simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuitMut, memUninitStepMut,
    w2WriteThenRead]

end SilicaMine.Spec.Mutants
