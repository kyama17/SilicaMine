/-
Frozen G2 skeleton for `cdc-fifo-async` (issue #58).

This file lives outside `SilicaMine/`, is NOT imported by the production
build, and records the exact G3 signatures from `contract.json`.  The `sorry`
placeholders here only elaborate the frozen statements; the production modules
have no `sorry`, no `admit`, no `native_decide` and no new axiom.
-/

import Mathlib
import SilicaMine.Spec.PrimFifoAsyncModel

set_option autoImplicit false
set_option linter.unusedVariables false

namespace SilicaMine.Spec

open SilicaMine.Protocol

-- L1: RTL Gray conversion facts
theorem primFifoAsync_bin2gray_roundtrip (d : Fin 8) :
    primFifoAsync_gray2bin (primFifoAsync_bin2gray d) = d := by
  sorry

theorem primFifoAsync_gray_hamming_le_one (d : Fin 8) :
    (primFifoAsync_bin2gray (d + 1) ^^^ primFifoAsync_bin2gray d).cpop.toNat = 1 := by
  sorry

theorem primFifoAsync_conversion_matches_protocol (d : Fin 8) :
    primFifoAsync_bin2gray d = (gray d.val : BitVec 3) := by
  sorry

-- L2: explicit metastability resolution premise
theorem primFifoAsync_resolve_holds_old_or_new
    (g_old g_new mask : BitVec 3) (h : hamming g_old g_new ≤ 1) :
    resolve g_old g_new mask = g_old ∨ resolve g_old g_new mask = g_new := by
  sorry

theorem primFifoAsync_no_ghost_pointer
    (g : BitVec 3) (k : Fin 3) (mask : BitVec 3) :
    resolve g (g ^^^ (1 <<< k.val)) mask = g ∨
      resolve g (g ^^^ (1 <<< k.val)) mask = (g ^^^ (1 <<< k.val)) := by
  sorry

-- L3: two-clock protocol link
theorem primFifoAsync_stale_invariant
    (sched : Nat → Clock) (inp : Nat → BitVec 8) (t : Nat) :
    stale (asyncRun sched inp t).wptr
        (primFifoAsync_gray2bin (asyncRun sched inp t).rsync) ∧
      stale (asyncRun sched inp t).rptr
        (primFifoAsync_gray2bin (asyncRun sched inp t).wsync) := by
  sorry

theorem primFifoAsync_full_conservative (s : AsyncState)
    (h : stale s.rptr (primFifoAsync_gray2bin s.wsync)) :
    s.wready = false → occ s.wptr s.rptr ≤ 4 := by
  sorry

theorem primFifoAsync_empty_conservative (s : AsyncState)
    (h : stale s.wptr (primFifoAsync_gray2bin s.rsync)) :
    s.rvalid = false → occ s.wptr s.rptr ≤ 2 := by
  sorry

theorem primFifoAsync_kth_pop
    (sched : Nat → Clock) (inp : Nat → BitVec 8) (t k : Nat)
    (hk : k < (asyncRun sched inp t).pops.length) :
    (asyncRun sched inp t).pops[k] = inp k := by
  sorry

end SilicaMine.Spec
