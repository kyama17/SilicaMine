/-
MUTANT (must be rejected): the component-indexed `xMux` never marks an X
select in `muxX`.

The frozen `xMux` sets `muxX := c = .x || c = .z`.  This mutant always sets
`muxX := false`, so the detector stops being conservative at a control mux.
The kill is `xMux_false_positive_width`: at `c j = .x` with both branch
registers `.one`, `mux4 .x .one .one = .one` is X-free yet the real detector
returns `.top`.  The mutant detector returns `.cst true`, so the assertion
below cannot elaborate.
-/
import SilicaMine.Spec.StatefulXDetectorWidth

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant component-indexed mux: register selection kept, marker dropped. -/
def xMuxWMutNoMark {W : Nat} (c : Fin W → FourState) (t f : XStateW W) (j : Fin W) : XState :=
  { reg := mux4 (c j) (t j).reg (f j).reg
    underRst := (t j).underRst && (f j).underRst
    muxX := false }

def muxOneW {W : Nat} : XStateW W := fun _ =>
  { reg := .one, underRst := false, muxX := false }

/-- The kill at the contract's W = 2, j = 0 false-positive witness. -/
theorem mutant_x_mux_width_ignores_x_select :
    xDet (xMuxWMutNoMark (fun _ : Fin 2 => .x) muxOneW muxOneW 0) = .top ∧
      XFree (mux4 .x .one .one) := by
  constructor
  · simp [xMuxWMutNoMark, muxOneW, xDet]
  · simp [XFree, alpha, mux4]

/-- A generic kill: at every component with an X select the mutant loses `.top`. -/
example (W : Nat) [NeZero W] (j : Fin W) :
    xDet (xMuxWMutNoMark (fun _ => .x) muxOneW muxOneW j) = .top := by
  simp [xMuxWMutNoMark, muxOneW, xDet]

end SilicaMine.Spec.Mutants
