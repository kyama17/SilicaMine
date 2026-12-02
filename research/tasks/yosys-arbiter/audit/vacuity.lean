import SilicaMine.Spec.YosysArbiter

/-!
# Vacuity witness for `yosys-arbiter` (`N_REQ = 4`)

Concrete evaluations of the **generated** model
(`SilicaMine/Spec/Gen/ArbiterN4.lean`, emitted from the checked-in Yosys 0.33
JSON) and of the link.  Every state below is a concrete `GArbState`; the
obligations are evaluations of the emitted `step`/`out`, not `rfl` against a
hand transcription, so a model that collapsed the scan, dropped the `$mod`, or
ignored the pointer cannot pass.

Matches `contract.json` `acceptance.vacuity_content`:

1. `ptr = 3`, `grant = 0`, `req = 0`: the scan finds no request, holds the
   pointer at 3 and clears the grant;
2. `ptr = 3`, `grant = 0`, `req = 1` (bit 0): the scan wraps `3 -> 0`, grants
   the one-hot word `1` and moves the pointer to `1`;
3. `ptr = 2`, `grant = 0`, `req = 8` (bit 3): the scan wraps `2 -> 3`, grants
   the one-hot word `8` and wraps the pointer to `0`;
4. `ptr = 0`, `grant = 3` (a two-hot word, the non-invariant case): the old
   grant is dead in the cone, and the step still matches the RTL step at the
   first asserted request (bit 2), granting `4` and moving the pointer to `3`;
5. `step s false r = init` for `ptr = 3`, `grant = 15`;
6. the output decode reads the one-hot grant word `8` at bit 3 and is false at
   bit 0.
-/

set_option autoImplicit false

namespace YosysArbiterAudit

open SilicaMine.Spec
open SilicaMine.Spec.Gen.ArbiterN4
open SilicaMine.Spec.ArbiterLink

/-! ## (1) No request holds the pointer and clears the grant -/

example : (step { ptr := 3, grant := 0 } true 0).ptr = 3 := by decide

example : (step { ptr := 3, grant := 0 } true 0).grant = 0 := by decide

/-! ## (2) The scan wraps `3 -> 0` and grants a one-hot word -/

example : (step { ptr := 3, grant := 0 } true 1).ptr = 1 := by decide

example : (step { ptr := 3, grant := 0 } true 1).grant = 1 := by decide

/-! ## (3) The pointer update wraps `2 -> 3 -> 0` -/

example : (step { ptr := 2, grant := 0 } true 8).ptr = 0 := by decide

example : (step { ptr := 2, grant := 0 } true 8).grant = 8 := by decide

/-! ## (4) A non-invariant (two-hot) old grant is overwritten -/

example : (step { ptr := 0, grant := 3 } true 4).grant = 4 := by decide

example : (step { ptr := 0, grant := 3 } true 4).ptr = 3 := by decide

/-- The concrete step equality at the non-invariant state `grant = 3`. -/
example :
    toRtl (step { ptr := 0, grant := 3 } true 4) =
      rtlArbiterStep (toRtl { ptr := 0, grant := 3 }) (arbInputOfBits 4) := by
  decide

/-! ## (5) The asynchronous reset clears both registers -/

example : step { ptr := 3, grant := 15 } false 0 = init := by decide

/-! ## (6) The output decode of a one-hot grant word -/

example : (toOut (out { ptr := 0, grant := 8 })).grant 3 = true := by decide

example : (toOut (out { ptr := 0, grant := 8 })).grant 0 = false := by decide

end YosysArbiterAudit
