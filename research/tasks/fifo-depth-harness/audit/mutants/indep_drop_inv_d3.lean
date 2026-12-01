import SilicaMine.Spec.FifoDepthLink

/-!
# Independent mutant (Stage 4): the `DEPTH = 3` table without `rtlFifoInv 2`

Written by the reviewer from `contract.json` alone (`acceptance.independent_mutant_example`).
The task's `fifoD3_step` carries `(h : rtlFifoInv 2 (toRtl3 s))`.  This file states
the *same* equality with the hypothesis dropped, which is the mutation: if the
invariant were a proof convenience rather than the RTL's defined domain, the
dropped-hypothesis statement would still hold.

Refuting state (`DEPTH = 3`, outside the invariant): `s = {head = 3, tail = 3,
count = 0, mem = [0,0,0]}` with the push-only input `⟨true, 0, false⟩`.
The generated 2-bit pointer compares `tail = PTR_W'(DEPTH-1) = 2` (false), so it
computes `3 + 1 = 0` at two bits; the hand model's comparison wrap gives
`rtlFifoWrap 2 3 = 4`.  The `tail` fields are `0` and `4`, so the equality is
false and this file must **fail** to elaborate (the audit runner counts a
non-zero exit as a kill).

This is the same witness as `fifoSchema_step_fails_d3`, reached through the
emitted `FifoD3.step` / `toRtl3` bridge rather than through the schema.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open SilicaMine.Spec SilicaMine.Protocol

local instance bitVecFintype {w : Nat} : Fintype (BitVec w) :=
  Fintype.ofEquiv (Fin (2 ^ w)) {
    toFun := fun f => BitVec.ofFin f
    invFun := fun b => b.toFin
    left_inv := fun b => by cases b; rfl
    right_inv := fun f => rfl }

local instance instDecidableEqRtlFifoState {N : Nat} :
    DecidableEq (RtlFifoState (BitVec 1) N) := by
  intro a b
  refine decidable_of_iff
    (a.head = b.head ∧ a.tail = b.tail ∧ a.count = b.count ∧ a.mem = b.mem) ?_
  cases a; cases b; simp

local instance instDecidableEqFifoOutput : DecidableEq (FifoOutput (BitVec 1)) := by
  intro a b
  refine decidable_of_iff
    (a.outValid = b.outValid ∧ a.outData = b.outData ∧ a.inReady = b.inReady) ?_
  cases a; cases b; simp

local instance instDecidableEqGState : DecidableEq FifoD3.GState := by
  intro a b
  refine decidable_of_iff
    (a.head = b.head ∧ a.tail = b.tail ∧ a.count = b.count ∧ a.mem = b.mem) ?_
  cases a; cases b; simp

/-- The invariant-free `DEPTH = 3` step equality.  It is **false** at
`head = tail = 3, count = 0` (the two-bit pointer wraps to `0`, the hand model
gives `4`), so this file must fail. -/
example :
    ∀ (h t : BitVec 2) (c : BitVec 2) (m : Fin (fifoDepth 2) → BitVec 1)
      (iv : Bool) (d : BitVec 1) (ory : Bool),
      toRtl3 (FifoD3.step ⟨h, t, c, m⟩ true ⟨iv, d, ory⟩) =
        rtlFifoStep 2 (toRtl3 ⟨h, t, c, m⟩) ⟨iv, d, ory⟩ := by
  decide
