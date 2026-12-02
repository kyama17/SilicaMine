/-
MUTANT (must be rejected): the cyclic scan starts at `(ptr + 1) % 4` instead of
at `ptr`, so it skips the current priority pointer.  The reference RTL scans
`idx = (int'(ptr_q) + m) % N_REQ` for `m = 0..3`; starting at `ptr + 1` is the
classic off-by-one misreading of the rotating priority (it grants the requester
*after* the pointer, not the pointer itself).

Refuting state: `ptr = 0`, `req = 0011` (requesters 0 and 1 both asserted).
The mutant scan starts at index 1, so it grants index 1 and the abstraction
reports `grant 1 = true`; the reference transition and `arbStep 3` grant index 0,
so the abstract `grant 1` is `false`.  The one-step conclusion therefore fails,
by exactly the `rtlArbiter_one_step` statement the contract freezes.
-/
import SilicaMine.Spec.RtlArbiter

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- A four-bit request word as a total function. -/
def mutantReqWord (r0 r1 r2 r3 : Bool) : Nat → Bool :=
  fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 2 then r2
    else if i = 3 then r3 else false

/-- The scan of the mutant: start at `ptr + 1` (mod 4). -/
def mutantScan (p : Nat) (req : Nat → Bool) : Option Nat :=
  rtlArbiterScan ((p + 1) % 4) req

/-- The mutant transition: the same registers, the shifted scan. -/
def mutantStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState where
  ptr := rtlArbiterNextPtr s.ptr i.req
  grant := rtlArbiterGrant (mutantScan s.ptr.val i.req)

/-- The witness state: `ptr = 0`, all-zero grant. -/
def mutantState : RtlArbiterState := ⟨0, fun _ => false⟩

/-- The witness input: `req = 0011`. -/
def mutantInput : ArbInput :=
  { req := mutantReqWord true true false false }

/-- The mutant claims the abstract grant bit 1 of the one-step conclusion;
`decide` refutes it (`true` for the mutant, `false` for `arbStep 3`). -/
theorem mutant_bad_scan_start :
    (rtlArbiterAbs (mutantStep mutantState mutantInput)).grant 1 =
      (arbStep 3 (rtlArbiterAbs mutantState) mutantInput).grant 1 := by
  decide

end SilicaMine.Spec
