/-
MUTANT (must be rejected): `memStep`'s collision branch writes the known `din`
instead of forcing the target cell to `.x`.  On the frozen collision stream
(`din = .one`) the target no longer observes 1, killing sharpness and the
reversed-orientation regression.  Killed by
`mem_scoped_blocks_if_admits_collision`,
`mem_scoped_drops_exclusivity_counterexample` and
`mem_scoped_reversed_protocol_orientation_counterexample`.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: collision branch stores known `din` instead of `.x`. -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one ∧ i.raddr = i.waddr then
      Function.update s i.waddr
        { reg := i.din, underRst := false, muxX := false }
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

def memCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStepMut s i
  out s := s

/-- The kill: the contract requires the cycle-0 collision target to be `.x`. -/
theorem mutant_collision_branch_taints_to_known :
    (((memCircuitMut 2).eval (memCollisionStream (0 : Fin 2)) 1)
        (0 : Fin 2)).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuitMut, memStepMut,
    memCollisionStream]

end SilicaMine.Spec.ScopedSramExclusive.Mutants
