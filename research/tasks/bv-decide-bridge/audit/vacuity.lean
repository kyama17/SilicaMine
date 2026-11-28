import SilicaMine.Spec.BVDecideBridge

/-!
# Vacuity witnesses for `bv-decide-bridge`

The audit must show that the fixed-width `bv_decide` theorems are *not*
vacuously true: the hypotheses are satisfiable, the functions compute real
values, and the theorems instantiate to concrete non-trivial facts.

Every proof here is a closed computation (`decide`) or a direct instantiation of
a theorem from `SilicaMine.Spec.BVDecideBridge`.  No `sorry`, no `axiom`.
-/
namespace SilicaMine.Spec

open SilicaMine.Arithmetic

/-! ## The definitions compute: concrete input/output witnesses -/

/-- `rca` on a small example: `3 + 5 = 8`, no carry-out. -/
example : (rca 4 3#4 5#4 false).1 = 8#4 := by decide

/-- The carry-out of `rca` is exercised: `200 + 100 = 300 = 44 + 256`. -/
example : (rca 8 200#8 100#8 false).1 = 44#8 := by decide

/-- The carry-out bit is `true` exactly on that overflowing example. -/
example : (rca 8 200#8 100#8 false).2 = true := by decide

/-- A carry-in example: `0 + 0` with `cin = true` gives `1`. -/
example : (rca 4 0#4 0#4 true).1 = 1#4 := by decide

/-- `prefixAdder` computes the same concrete value as `rca` on the overflow example. -/
example : (prefixAdder 8 200#8 100#8 false).1 = 44#8 := by decide

/-! ## The `bv_decide` theorems instantiate to non-trivial facts -/

/-- The 16-bit `bv_decide` theorem at the all-ones wraparound point. -/
example : (rca 16 65535#16 1#16 false).1 = 0#16 := by
  rw [rca_bv_decide_16]
  decide

/-- The same instantiation through the arbitrary-width inductive theorem. -/
example : (rca 16 65535#16 1#16 false).1 = 0#16 := by
  rw [rca_at_16_via_induction]
  decide

/-- The 16-bit `prefixAdder` `bv_decide` theorem at the high end. -/
example : (prefixAdder 16 65535#16 1#16 false).1 = 0#16 := by
  rw [prefixAdder_bv_decide_16]
  decide

/-- The 8-bit truncation mask theorem is non-vacuous: masking `0xAB` to a nibble
    really drops the high four bits. -/
example : ((0xAB#8 &&& 0x0F#8).setWidth 4) = 0xB#4 := by
  rw [bv_decide_trunc_mask_8]
  decide

/-- Fixed-width commutativity instantiates to an ordinary arithmetic fact. -/
example : (7#16 + 9#16 : BitVec 16) = 9#16 + 7#16 :=
  bv_decide_add_comm_16 7#16 9#16

end SilicaMine.Spec
