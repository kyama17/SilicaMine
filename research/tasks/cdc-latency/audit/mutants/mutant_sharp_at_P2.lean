import SilicaMine.Protocol.CdcLatency

/-!
# Mutant `sharp_at_P2` — MUST FAIL

The overclaim that the headline constant `depth * P - 1` is *attained* at
`P = 2`: at `depth = 2, P = 2` on the alternating schedule the claimed worst
delay is `3` (not emitted within 2 steps, emitted within 3).  But
`ReaderGap sched 2` forbids two consecutive writer ticks, so the occupancy never
exceeds one and the delay is at most 1 (`cdc_delay_P2`).  The constant is an
upper bound at `P = 2`, sharp only for `P ≥ 3`.

`lake env lean` must exit non-zero on this file; if it compiles, the contract
would overclaim uniform sharpness.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

/-- Deliberately false: at `P = 2` the item is already emitted within 2 steps,
so the first conjunct fails. -/
example : ¬ DelayLe 2 (blockSched 1) (fun _ => ()) 0 0 2 ∧
    DelayLe 2 (blockSched 1) (fun _ => ()) 0 0 3 := by decide

end SilicaMine.Protocol
