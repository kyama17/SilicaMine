/-
MUTANT (must be rejected): on collision `memStep` sets *every* cell to `.x`
instead of sparsely updating only the target cell, violating clean-neighbour
preservation.  Killed by the second conjunct of
`memCollision_taints_only_target` and by `memCollision_nonvacuous`: at
D = 2, a = 0 the mutant's neighbour cell `1` at cycle 1 is `.x`, not the
known-zero init cell, so the assertion below cannot elaborate.
-/
import SilicaMine.Spec.XSramCollision

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: a collision taints the whole array. -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one ∧ i.raddr = i.waddr then
      fun _ => { reg := .x, underRst := false, muxX := false }
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

/-- Mutant circuit: same known-zero init and identity output as the contract. -/
def memCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStepMut s i
  out s := s

/-- The kill: the contract requires neighbour `1` to be preserved at cycle 1. -/
theorem mutant_memcollision_whole_array_taint :
    ((memCircuitMut 2).eval (memCollisionStream (0 : Fin 2)) 1) 1 =
      { reg := .zero, underRst := false, muxX := false } := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuitMut, memStepMut, memCollisionStream]

end SilicaMine.Spec.Mutants
