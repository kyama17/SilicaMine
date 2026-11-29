import SilicaMine.Spec.RtlSyncFifo

set_option autoImplicit false

/-!
# Vacuity witnesses for `sync-fifo-rtl`

Concrete instance at `N = 2` (`D = fifoDepth 2 = 3`), `α = Bool`,
`mem k = (k.val == 0)`:

* the full state `head = 2, tail = 2, count = 3` is invariant;
* its abstraction is `[mem 2, mem 0, mem 1] = [false, true, false]`;
* a pop moves the head through the comparison wrap (`2 = D - 1` wraps to `0`)
  and gives `[mem 0, mem 1] = [true, false]`;
* a push into a non-full state writes the datum at the tail cell;
* the init state has `outData = none`, so the `outData` gating is exercised.

Both the hypothesis of `rtlFifo_one_step` (the invariant) and its conclusion
(the queue equality) are therefore non-trivial.
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- The witness memory: `mem k = (k.val == 0)`. -/
def demoMem : Fin (fifoDepth 2) → Bool := fun k => k.val == 0

/-- Full buffer: `D = 3`, `head = tail = 2`, `count = 3`. -/
def demoFull : RtlFifoState Bool 2 :=
  { head := 2, tail := 2, count := 3, mem := demoMem }

/-- Pop-only input at the full state. -/
def demoPop : FifoInput Bool :=
  { inValid := false, inData := false, outReady := true }

/-- Push-only input into a non-full buffer. -/
def demoPush : FifoInput Bool :=
  { inValid := true, inData := true, outReady := false }

/-- The full witness state satisfies the reachability invariant. -/
example : rtlFifoInv 2 demoFull := by
  unfold rtlFifoInv
  decide

/-- The abstraction of the full state is `[mem 2, mem 0, mem 1]`. -/
example : rtlFifoAbs 2 demoFull = [demoMem ⟨2, by decide⟩, demoMem ⟨0, by decide⟩,
    demoMem ⟨1, by decide⟩] := by decide

/-- The concrete values: `mem 2 = false`, `mem 0 = true`, `mem 1 = false`. -/
example : rtlFifoAbs 2 demoFull = [false, true, false] := by decide

/-- The output at the full state is non-trivial: valid, data `mem 2 = false`,
not ready. -/
example : (rtlFifoOut 2 demoFull demoPop).outValid = true ∧
    (rtlFifoOut 2 demoFull demoPop).outData = some false ∧
    (rtlFifoOut 2 demoFull demoPop).inReady = false := by
  decide

/-- A pop wraps the head `2 -> 0` and yields `[mem 0, mem 1] = [true, false]`. -/
example : rtlFifoAbs 2 (rtlFifoStep 2 demoFull demoPop) = [true, false] := by decide

/-- The pop next state is still invariant (count `3 -> 2`). -/
example : rtlFifoInv 2 (rtlFifoStep 2 demoFull demoPop) := by
  unfold rtlFifoInv
  decide

/-- A push into a non-full state (`head = 0, tail = 1, count = 1`) writes the
datum at the tail cell: `[mem 0, mem 1] = [true, false]` becomes
`[true, true]`. -/
example : rtlFifoAbs 2 (rtlFifoStep 2
    { head := 0, tail := 1, count := 1, mem := demoMem } demoPush) =
    [true, true] := by decide

/-- The abstract one-step theorem instantiates at the full state. -/
example : rtlFifoAbs 2 (rtlFifoStep 2 demoFull demoPop) =
    fifoStep 2 (rtlFifoAbs 2 demoFull) demoPop :=
  rtlFifo_one_step 2 demoFull demoPop (by unfold rtlFifoInv; decide)

/-- The init state has `outData = none`. -/
example : (rtlFifoOut 2 (rtlFifoInit (α := Bool) 2) demoPop).outData = none := by decide

/-- The init state is invariant and its abstraction is empty. -/
example : rtlFifoInv 2 (rtlFifoInit (α := Bool) 2) ∧
    rtlFifoAbs 2 (rtlFifoInit (α := Bool) 2) = [] := by
  constructor
  · exact rtlFifo_inv_init 2
  · exact rtlFifoAbs_init 2

end SilicaMine.Spec
