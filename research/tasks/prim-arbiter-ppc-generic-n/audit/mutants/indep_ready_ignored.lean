import SilicaMine.Spec.PpcArbiterGeneric

/-
Independent mutant `indep_ready_ignored` — MUST FAIL to compile.

Reviewer-authored at Stage 4 from `contract.json` alone.  Misreading encoded:
the `ready` (backpressure) input of the generic `maskNext` update is treated as
irrelevant, so the priority mask is rotated on *every* cycle.  The contract
fixes the opposite: "maskNext rotates ppc <<< 1 when ready and holds it under
backpressure", and the N=4 vacuity trace requires the held `ppc_out` to be
preserved when ready = false (matching primArbiterPpc_backpressure_lock).

This is distinct from the three implementer mutations (prefix-OR dropped,
top-closed off-by-one, bare-rank-'<'): the prefix-OR, invariant and rank are
all left intact; only the ready-gated hold is lost.

Refuting state (concrete, from the contract's closed form):
  N = 4, mask = 1000 (top-closed), req = 0010, rst_n = true, ready = false.
The inclusive prefix-OR word is ppc = 1110.  The correct step *holds* it, so
mask' = 1110; the mutant rotates anyway and produces mask' = 1100.  The
`decide` failure below is therefore a real semantic counterexample, not a
syntax error or an unknown identifier.
-/

set_option autoImplicit false

namespace PpcArbiterGenericAuditIndep

open SilicaMine.Spec.PpcArbiterGeneric

def s8 : PpcState 4 := { mask := 0b1000, idx := 0 }
def req2 : BitVec 4 := 0b0010

/-- Correct behaviour under backpressure: the mask holds the prefix-OR word. -/
example : (ppcStep 4 s8 true req2 false).mask = (0b1110 : BitVec 4) := by
  decide

/-- Mutant maskNext: `ready` is discarded; the rotation is unconditional. -/
def badStep (N : Nat) [NeZero N] (s : PpcState N) (rst_n : Bool)
    (req : BitVec N) (_ready : Bool) : PpcState N :=
  ppcStep N s rst_n req true

/-- The contract's backpressure-hold obligation at the refuting state: FALSE. -/
theorem indep_ready_ignored : (badStep 4 s8 true req2 false).mask = (0b1110 : BitVec 4) := by
  decide

end PpcArbiterGenericAuditIndep
