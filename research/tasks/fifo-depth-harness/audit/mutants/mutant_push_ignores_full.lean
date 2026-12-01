import SilicaMine.Spec.FifoDepthLink

/-!
# Mutant: `push` ignores `count < DEPTH`

The write/advance condition is `in_valid` alone, so the occupancy counter wraps at `2^COUNT_W` instead of stopping at `DEPTH`.

Refuting state (in the invariant, `DEPTH = 3`): `s = {head = 0, tail = 0, count = 3, mem = [1,2,3]}` (full, in range) with a push-only input: the correct step holds the state, the mutant advances `tail` to `1` and wraps `count` to `0`.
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

def mutantStep (s : FifoD3.GState) (rst_n : Bool)
    (i : FifoInput (BitVec 1)) : FifoD3.GState :=
  let push := i.inValid
  let pop := i.outReady && decide (0 < s.count.toNat)
  { head := if rst_n then (if pop then (if s.head = 2 then 0 else s.head + 1) else s.head) else 0,
    tail := if rst_n then (if push then (if s.tail = 2 then 0 else s.tail + 1) else s.tail) else 0,
    count := if rst_n then (if push && !pop then s.count + 1 else if pop && !push then s.count - 1 else s.count) else 0,
    mem := if rst_n && push then Function.update s.mem ⟨s.tail.toNat % fifoDepth 2, Nat.mod_lt _ (fifoDepth_pos 2)⟩ i.inData else s.mem }

/-- The translation equality claimed for the mutant.  It is **false**, so this
file must fail: at the full state the mutant drops the `count < DEPTH` gate and the count wraps. -/
example :
    ∀ (h t : BitVec 2) (c : BitVec 2) (m : Fin (fifoDepth 2) → BitVec 1)
      (iv : Bool) (d : BitVec 1) (ory : Bool),
      rtlFifoInv 2 (toRtl3 ⟨h, t, c, m⟩) →
      toRtl3 (mutantStep ⟨h, t, c, m⟩ true ⟨iv, d, ory⟩) =
        rtlFifoStep 2 (toRtl3 ⟨h, t, c, m⟩) ⟨iv, d, ory⟩ := by
  decide
