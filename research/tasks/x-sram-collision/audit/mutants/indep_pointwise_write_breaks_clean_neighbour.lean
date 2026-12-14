/-
INDEPENDENT MUTANT (Stage 4 reviewer, authored from contract.json only):
`memStep` applies the frozen absorbing `xStep` POINTWISE OVER EVERY CELL on a
non-collision asserted write, instead of sparsely updating only the target
cell.  The contract's `nl_spec` and `faithfulness` clause require a genuine
sparse `Function.update` (only the target cell changes; "not pointwise
xStepW over all cells"), and `memCollision_taints_only_target` (second
conjunct) plus the non-collision branch of `memStep_preserves_x` require a
clean neighbour `b != waddr` to be preserved cell-for-cell.  Here a
non-collision write at cell 0 changes the flags of the clean neighbour cell
1 (.underRst true -> false), so the preservation assertion below cannot
elaborate.  This targets a misreading distinct from the three implementer
mutants (no-taint / whole-array-taint / clear-on-next-access).
-/
import SilicaMine.Spec.XSramCollision

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant step: non-collision asserted write maps xStep over every cell
instead of a sparse update at the target (BUG). -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one ∧ i.raddr = i.waddr then
      Function.update s i.waddr { reg := .x, underRst := false, muxX := false }
    else
      fun k => xStep (s k) { inValid := .one, inData := i.din, outReady := i.re }
  else s

/-- A non-collision write (re != .one) at cell 0 of a 2-cell array. -/
def w2NonCollisionWrite : SRAMInput 2 :=
  { waddr := 0, raddr := 1, we := .one, re := .zero, din := .one }

/-- Kill: a clean neighbour b = 1 != waddr = 0 must be preserved
cell-for-cell, so its .underRst flag stays true.  The mutant clears it. -/
theorem indep_pointwise_write_breaks_clean_neighbour :
    ((memStepMut (fun _ : Fin 2 => { reg := .zero, underRst := true, muxX := false })
       w2NonCollisionWrite) (1 : Fin 2)).underRst = true := by
  simp [memStepMut, w2NonCollisionWrite, xStep]

end SilicaMine.Spec.Mutants
