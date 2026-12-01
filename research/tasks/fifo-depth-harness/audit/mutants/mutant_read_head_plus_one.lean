import SilicaMine.Spec.FifoDepthLink

/-!
# Mutant: read index `head + 1` instead of `head`

The read port addresses `mem[(head + 1) % DEPTH]` instead of `mem[head % DEPTH]`.

Refuting state (in the invariant, `DEPTH = 3`): `s = {head = 2, tail = 0, count = 1, mem = [0,1,1]}`: the correct `outData` is `some 1` (word 2), the mutant reads `mem[0]` and gives `some 0`.  The words must differ at `mem[0]` and `mem[2]` for the state to refute the mutant: at `DATA_W = 1` the memory holds one bit per word, so `mem = [1,2,5]` would be `[1,0,1]` and word 0 would collide with word 2.
The file asserts the translation equality for the mutant; `decide` must find the
counterexample and the file must **fail** to elaborate (the audit runner counts a
non-zero exit as a kill).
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

local instance instDecidableRtlFifoInv {N : Nat} (s : RtlFifoState (BitVec 1) N) :
    Decidable (rtlFifoInv N s) := by
  unfold rtlFifoInv
  infer_instance

local instance instDecidableEqGState : DecidableEq FifoD3.GState := by
  intro a b
  refine decidable_of_iff
    (a.head = b.head ∧ a.tail = b.tail ∧ a.count = b.count ∧ a.mem = b.mem) ?_
  cases a; cases b; simp


/-- The mutant output: the read index is `head + 1`. -/
def mutantOut (s : FifoD3.GState) : FifoOutput (BitVec 1) :=
  { outValid := decide (0 < s.count.toNat)
    outData := if decide (0 < s.count.toNat) then
        some (s.mem ⟨(s.head.toNat + 1) % fifoDepth 2,
          Nat.mod_lt _ (fifoDepth_pos 2)⟩)
      else none
    inReady := decide (s.count.toNat < 3) }

/-- The translation equality claimed for the mutant output.  It is **false** at
`head = 2` with `mem = [0,1,1]` (`some 0` instead of `some 1`), so this file
must fail. -/
example :
    ∀ (h t : BitVec 2) (c : BitVec 2) (m : Fin (fifoDepth 2) → BitVec 1),
      rtlFifoInv 2 (toRtl3 ⟨h, t, c, m⟩) →
      mutantOut ⟨h, t, c, m⟩ = rtlFifoOut 2 (toRtl3 ⟨h, t, c, m⟩) anyInput := by
  decide
