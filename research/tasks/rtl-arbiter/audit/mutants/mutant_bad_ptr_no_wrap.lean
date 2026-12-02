/-
MUTANT (must be rejected): the pointer update does not wrap at index 3.  The
reference RTL computes
`ptr_d = (idx == N_REQ - 1) ? '0 : PTR_W'(idx + 1)`, i.e. `(j + 1) % 4`; the
mutant clamps at 3, so a grant at index 3 leaves the pointer at 3 instead of
returning it to 0.

Refuting state: `ptr = 3`, `req = 1000` (only the last requester asserts).  The
scan grants index 3 in both designs, so the grant word agrees, but the mutant
pointer stays 3 while `arbNextPtr 3` gives `(3 + 1) % 4 = 0`.  The abstract
`ptr` component of the one-step conclusion therefore differs, so the headline
`rtlArbiter_one_step` is false for this mutant.
-/
import SilicaMine.Spec.RtlArbiter

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- A four-bit request word as a total function. -/
def mutantReqWord (r0 r1 r2 r3 : Bool) : Nat → Bool :=
  fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 2 then r2
    else if i = 3 then r3 else false

/-- The mutant pointer update: advance but clamp at 3, never wrap to 0. -/
def mutantNextPtr (p : Fin 4) (_req : Nat → Bool) : Fin 4 :=
  ⟨min (p.val + 1) 3, by omega⟩

/-- The mutant transition: the correct scan and grant, the non-wrapping pointer. -/
def mutantStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState where
  ptr := mutantNextPtr s.ptr i.req
  grant := rtlArbiterGrant (rtlArbiterScan s.ptr.val i.req)

/-- The witness state: `ptr = 3`, all-zero grant. -/
def mutantState : RtlArbiterState := ⟨3, fun _ => false⟩

/-- The witness input: `req = 1000`. -/
def mutantInput : ArbInput :=
  { req := mutantReqWord false false false true }

/-- The mutant claims the abstract pointer component of the one-step conclusion;
`decide` refutes it (mutant `ptr = 3`, `arbStep 3` gives `ptr = 0`). -/
theorem mutant_bad_ptr_no_wrap :
    (rtlArbiterAbs (mutantStep mutantState mutantInput)).ptr =
      (arbStep 3 (rtlArbiterAbs mutantState) mutantInput).ptr := by
  decide

end SilicaMine.Spec
