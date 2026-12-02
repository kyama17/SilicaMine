/-
MUTANT (must be rejected): the grant word is not one-hot.  The reference RTL
guards the write with `if (!found && req[idx])`, so after the first asserted
request `grant_d` is frozen; the mutant drops the `!found` guard, so every
asserted request in the four-position window is latched (with a prefix request
word the result is a prefix `0..last-asserted` of the window, not a single bit).

Refuting state: `ptr = 0`, `req = 0011` (requesters 0 and 1 both asserted).  The
reference scan selects index 0, so `mkGrant (some 0)` sets only bit 0; the
mutant sets bits 0 and 1, so the abstract `grant 1` differs (mutant `true`,
`arbStep 3` `false`).  The one-step conclusion fails, and the four-bit output
word is not at most one-hot, so `rtlArbiter_onehot0` fails as well.
-/
import SilicaMine.Spec.RtlArbiter

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- A four-bit request word as a total function. -/
def mutantReqWord (r0 r1 r2 r3 : Bool) : Nat → Bool :=
  fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 2 then r2
    else if i = 3 then r3 else false

/-- The unguarded combinational block: every asserted request is written. -/
def mutantGrant (req : Nat → Bool) : Fin 4 → Bool :=
  fun k => req k.val

/-- The mutant transition: the correct pointer, the unguarded grant word. -/
def mutantStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState where
  ptr := rtlArbiterNextPtr s.ptr i.req
  grant := mutantGrant i.req

/-- The witness state: `ptr = 0`, all-zero grant. -/
def mutantState : RtlArbiterState := ⟨0, fun _ => false⟩

/-- The witness input: `req = 0011`. -/
def mutantInput : ArbInput :=
  { req := mutantReqWord true true false false }

/-- The mutant claims the abstract grant bit 1 of the one-step conclusion;
`decide` refutes it (mutant `true`, `mkGrant (some 0)` gives `false`). -/
theorem mutant_bad_grant_prefix :
    (rtlArbiterAbs (mutantStep mutantState mutantInput)).grant 1 =
      (arbStep 3 (rtlArbiterAbs mutantState) mutantInput).grant 1 := by
  decide

end SilicaMine.Spec
