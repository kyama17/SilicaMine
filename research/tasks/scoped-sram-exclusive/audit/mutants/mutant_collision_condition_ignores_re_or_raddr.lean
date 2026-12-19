/-
MUTANT (must be rejected): `memStep`'s collision test drops the `re = .one`
conjunct, treating any asserted write whose read and write addresses coincide
as a collision.  The clean write-only known stream `memExclusiveKnownStream`
has `we = .one, re = .zero, raddr = waddr`, so the mutant misclassifies it as
a collision and forces the target cell to `.x`, breaking the all-known
invariant and positive recovery.  Killed by
`mem_scoped_exclusive_run_invariant` / `mem_scoped_exclusive_latencyRefines`.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant step: collision test ignores `re = .one`. -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.raddr = i.waddr then
      Function.update s i.waddr { reg := .x, underRst := false, muxX := false }
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

def memCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStepMut s i
  out s := s

/-- The kill: the clean stream satisfies `SramExclusiveKnownProtocol`, so the
contract's positive invariant requires the target cell to stay known at cycle 1. -/
theorem mutant_collision_condition_ignores_re_or_raddr :
    (((memCircuitMut 2).eval (memExclusiveKnownStream (0 : Fin 2)) 1)
        (0 : Fin 2)).reg = .zero ∨
      (((memCircuitMut 2).eval (memExclusiveKnownStream (0 : Fin 2)) 1)
        (0 : Fin 2)).reg = .one := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuitMut, memStepMut,
    memExclusiveKnownStream, xStep]

end SilicaMine.Spec.ScopedSramExclusive.Mutants
