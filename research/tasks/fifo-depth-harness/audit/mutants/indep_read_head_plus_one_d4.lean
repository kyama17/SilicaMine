import SilicaMine.Spec.FifoDepthLink

/-!
# Independent mutant (Stage 4): read `head + 1` at `DEPTH = 4`

Written by the reviewer from `contract.json` alone.  The implementer's
`mutant_read_head_plus_one` exercises the `DEPTH = 3` output row; this mutant
targets the **`DEPTH = 4`** row, the deepest invariant-free table and the
headline of the task, so the check is independent of the `DEPTH = 3` witness and
of the `rtlFifoInv 2` hypothesis.

The read port addresses `mem[(head + 1) % DEPTH]` instead of `mem[head % DEPTH]`.

Refuting state (`DEPTH = 4`, no invariant is claimed for this row):
`s = {head = 0, tail = 0, count = 1, mem = [0, 1, 0, 0]}`, i.e. word 0 is `0`
and word 1 is `1`.  The correct `outData` is `some 0` (read word 0); the mutant
reads `mem[1]` and gives `some 1`.  The `outData` fields differ, so the
equality is false and this file must **fail** to elaborate (the audit runner
counts a non-zero exit as a kill).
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

local instance instDecidableEqGState : DecidableEq FifoD4.GState := by
  intro a b
  refine decidable_of_iff
    (a.head = b.head ∧ a.tail = b.tail ∧ a.count = b.count ∧ a.mem = b.mem) ?_
  cases a; cases b; simp

/-- The mutant output at `DEPTH = 4`: the read index is `head + 1`. -/
def mutantOut (s : FifoD4.GState) : FifoOutput (BitVec 1) :=
  { outValid := decide (0 < s.count.toNat)
    outData := if decide (0 < s.count.toNat) then
        some (s.mem ⟨(s.head.toNat + 1) % fifoDepth 3,
          Nat.mod_lt _ (fifoDepth_pos 3)⟩)
      else none
    inReady := decide (s.count.toNat < 4) }

/-- The translation equality claimed for the mutant output.  It is **false** at
`head = 0, count = 1, mem = [0,1,0,0]` (`some 1` instead of `some 0`), so this
file must fail. -/
example :
    ∀ (h t : BitVec 2) (c : BitVec 3) (m : Fin (fifoDepth 3) → BitVec 1),
      mutantOut ⟨h, t, c, m⟩ = rtlFifoOut 3 (toRtl4 ⟨h, t, c, m⟩) anyInput := by
  decide
