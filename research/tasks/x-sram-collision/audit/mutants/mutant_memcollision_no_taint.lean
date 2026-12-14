/-
MUTANT (must be rejected): `memStep`'s collision branch writes `din` through
the frozen `xStep` instead of forcing the target cell to `.x`, so with known
`din = .one` the target never taints.  Killed by
`memCollision_taints_only_target`, `memCollisionStream_reg_x_at_eval` and the
headline: at D = 2, a = 0 on the collision stream the mutant reads `.one`
at cycle 1, so the assertion below (register `.x` at cycle 1) cannot
elaborate.
-/
import SilicaMine.Spec.XSramCollision

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: collision writes `din` through `xStep` (no taint). -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one ∧ i.raddr = i.waddr then
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

/-- Mutant circuit: same known-zero init and identity output as the contract. -/
def memCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStepMut s i
  out s := s

/-- The kill: the contract requires the collision target to be `.x` at cycle 1. -/
theorem mutant_memcollision_no_taint :
    (((memCircuitMut 2).eval (memCollisionStream (0 : Fin 2)) 1) 0).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuitMut, memStepMut, memCollisionStream,
    xStep]

end SilicaMine.Spec.Mutants
