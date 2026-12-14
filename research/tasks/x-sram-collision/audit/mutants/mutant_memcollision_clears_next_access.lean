/-
MUTANT (must be rejected): `memStep` treats a `.x` cell as clearable — a
repeated collision access to an already-`.x` target overwrites it with the
sampled `din` (non-sticky cell).  Killed by `memStep_preserves_x` and
`memCollisionStream_reg_x_at_eval`: under a stream that collides at cell
`0` every cycle, the mutant reads `.one` at cycle 2 (the second collision
clears the X written by the first), so the assertion below (register still
`.x` at cycle 2) cannot elaborate.
-/
import SilicaMine.Spec.XSramCollision

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: a collision on an already-`.x` target clears it to `din`. -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one ∧ i.raddr = i.waddr then
      if (s i.waddr).reg = .x then
        Function.update s i.waddr { reg := i.din, underRst := false, muxX := false }
      else
        Function.update s i.waddr { reg := .x, underRst := false, muxX := false }
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

/-- Mutant circuit: same known-zero init and identity output as the contract. -/
def memCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStepMut s i
  out s := s

/-- Repeated-collision stream at cell `0`: collides at every cycle. -/
def w2RepeatCollision : Nat → SRAMInput 2 := fun _ =>
  { waddr := 0, raddr := 0, we := .one, re := .one, din := .one }

/-- The kill: persistence requires `.x` at cycle 2 under arbitrary accesses. -/
theorem mutant_memcollision_clears_next_access :
    (((memCircuitMut 2).eval w2RepeatCollision 2) 0).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuitMut, memStepMut, w2RepeatCollision]

end SilicaMine.Spec.Mutants
