/-
INDEPENDENT MUTANT (Stage 4, written from contract.json alone): the pointer
advances to the winning index `idx` instead of to `idx + 1`.  The contract's
transcription obligation says
`ptr_d = (idx == N_REQ-1) ? 0 : PTR_W'(idx+1)`, i.e. `(j + 1) % 4`; dropping the
`+ 1` is a plausible misreading of "advance past the winner".

Refuting state: `ptr = 0`, `req = 0001` (only requester 0 asks).  Both designs
select index 0 and both grant words are one-hot at 0, so the grant component
agrees; the mutant pointer stays 0 while `arbNextPtr 3 0 req = (0 + 1) % 4 = 1`.
The abstract `ptr` component of the one-step equation therefore differs, and the
mutant is refuted by exactly `rtlArbiter_one_step`.
-/
import SilicaMine.Spec.RtlArbiter

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- A four-bit request word as a total function. -/
def indepReqWord (r0 r1 r2 r3 : Bool) : Nat → Bool :=
  fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 2 then r2
    else if i = 3 then r3 else false

/-- The mutant pointer update: stop on the winner instead of advancing past it. -/
def indepNextPtr (p : Fin 4) (req : Nat → Bool) : Fin 4 :=
  match rtlArbiterScan p.val req with
  | some j => ⟨j % 4, Nat.mod_lt _ (by decide)⟩
  | none => p

/-- The mutant transition: the correct scan and grant, the off-by-one pointer. -/
def indepStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState where
  ptr := indepNextPtr s.ptr i.req
  grant := rtlArbiterGrant (rtlArbiterScan s.ptr.val i.req)

/-- The witness state: `ptr = 0`, all-zero grant. -/
def indepState : RtlArbiterState := ⟨0, fun _ => false⟩

/-- The witness input: `req = 0001`. -/
def indepInput : ArbInput :=
  { req := indepReqWord true false false false }

/-- The mutant claims the abstract pointer component of the one-step conclusion;
`decide` refutes it (mutant `ptr = 0`, `arbStep 3` gives `ptr = 1`). -/
theorem indep_ptr_is_idx :
    (rtlArbiterAbs (indepStep indepState indepInput)).ptr =
      (arbStep 3 (rtlArbiterAbs indepState) indepInput).ptr := by
  decide

end SilicaMine.Spec
