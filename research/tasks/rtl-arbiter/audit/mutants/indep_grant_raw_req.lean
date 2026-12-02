/-
INDEPENDENT MUTANT (Stage 4, written from contract.json alone): the registered
grant word is the raw request word instead of the scan result.  The contract
says the combinational block sets `grant_d[idx] = 1` for the single winning
`idx` (the first asserted position from `ptr`); taking the whole request word
drops both the rotation and the `!found` guard.

Refuting state: `ptr = 0`, `req = 0011` (requesters 0 and 1 ask).  The reference
scan picks index 0, so the registered grant is one-hot at 0; the mutant latches
both bits, so the abstract `grant 1` is `true` there while `arbStep 3` gives
`false`.  The one-step equation fails and the output word is not at most one-hot.
-/
import SilicaMine.Spec.RtlArbiter

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- A four-bit request word as a total function. -/
def indepReqWord (r0 r1 r2 r3 : Bool) : Nat → Bool :=
  fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 2 then r2
    else if i = 3 then r3 else false

/-- The mutant grant register: the sampled request word itself. -/
def indepGrant (req : Nat → Bool) : Fin 4 → Bool := fun k => req k.val

/-- The mutant transition: the correct pointer, the unrotated grant word. -/
def indepStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState where
  ptr := rtlArbiterNextPtr s.ptr i.req
  grant := indepGrant i.req

/-- The witness state: `ptr = 0`, all-zero grant. -/
def indepState : RtlArbiterState := ⟨0, fun _ => false⟩

/-- The witness input: `req = 0011`. -/
def indepInput : ArbInput :=
  { req := indepReqWord true true false false }

/-- The mutant claims the abstract grant bit 1 of the one-step conclusion;
`decide` refutes it (mutant `true`, `mkGrant (some 0)` gives `false`). -/
theorem indep_grant_raw_req :
    (rtlArbiterAbs (indepStep indepState indepInput)).grant 1 =
      (arbStep 3 (rtlArbiterAbs indepState) indepInput).grant 1 := by
  decide

end SilicaMine.Spec
