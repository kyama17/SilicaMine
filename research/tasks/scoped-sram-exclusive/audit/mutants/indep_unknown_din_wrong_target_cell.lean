/-
INDEPENDENT MUTANT (must be rejected; authored from contract.json semantics):
the contract's known-din witness `memUnknownDinStream a` at `D = 2, a = 0`
must perform a cycle-0 non-colliding write to cell `a = 0` with `din = .x`,
and the frozen #87 persistence carries the `.x` taint to cell `a` at every
evaluation cycle `1 + l`.  This mutant redirects the cycle-0 unknown-din write
to the *other* cell `1` (still non-colliding, still violating `SramDinKnown`),
so cell `0` never becomes `.x`: the contract's taint-persistence and
known-din sharpness claims fail.  No production proof is edited.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Independent

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant witness stream: cycle 0 writes unknown `din = .x` to cell `1`
instead of cell `a`; later cycles are read-only at `a`. -/
def memUnknownDinStreamMut (a : Fin 2) : Nat → SRAMInput 2 :=
  fun n => if n = 0 then
    { waddr := 1, raddr := 1, we := .one, re := .zero, din := .x }
  else
    { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-- The kill: the contract requires the taint at cell `a = 0` at cycle
`1 + 0`, but the mutant leaves cell `0` known zero. -/
theorem indep_unknown_din_wrong_target_cell :
    (((memCircuit 2).eval (memUnknownDinStreamMut (0 : Fin 2)) (1 + 0))
        (0 : Fin 2)).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuit, memStep,
    memUnknownDinStreamMut]

end SilicaMine.Spec.ScopedSramExclusive.Independent
