import SilicaMine.Protocol.CdcLatency

/-!
# Mutant `bound_minus_one` — MUST FAIL

The `(2, 3)` sharpness witness with `DelayLe … 4` instead of `5`: it drops the
`- 1` in `depth * P - 1`.  Item 2 accepted at step 3 on `W W R W W R …` is
emitted at step 8, i.e. the delay is exactly 5, so `4` is too small.

`lake env lean` must exit non-zero on this file; if it compiles, the frozen
constant would be provably non-sharp and the `- 1` would be unnecessary.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

/-- Deliberately false: item 2 is not emitted by state `3 + 4 + 1 = 8`. -/
example : DelayLe 2 (blockSched 2) (fun _ => ()) 3 2 4 := by decide

end SilicaMine.Protocol
