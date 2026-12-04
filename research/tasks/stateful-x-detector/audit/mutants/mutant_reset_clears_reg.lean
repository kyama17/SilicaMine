/-
MUTANT (must be rejected): `xReset` writes `.zero` while asserting `underRst`.

The frozen definition sets `reg := .x, underRst := true`.  This mutant keeps the
reset flag but drops the uninitialized register, so the reset boundary is
mis-modelled.  The kill is the contract's `xReset_reg_is_x`: the first conjunct
`.zero = .x` is false, so the theorem below cannot elaborate.
-/
import SilicaMine.Spec.StatefulXDetector

set_option autoImplicit false

namespace SilicaMine.Spec

/-- Mutant reset: the flag is asserted but the register is cleared. -/
def xResetMutClear (s : XState) : XState :=
  { reg := .zero
    underRst := true
    muxX := false }

/-- The kill: the frozen reset statement restated for the mutant. -/
theorem mutant_reset_clears_reg (s : XState) :
    (xResetMutClear s).reg = .x ∧ (xResetMutClear s).underRst = true := by
  simp [xResetMutClear]

end SilicaMine.Spec
