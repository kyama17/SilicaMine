import SilicaMine.Spec.FifoDepthSchema
import SilicaMine.Spec.Gen.FifoD2
import SilicaMine.Spec.Gen.FifoD3
import SilicaMine.Spec.Gen.FifoD4
import Mathlib.Data.Fintype.Pi

/-!
# Sampled-`DEPTH` translation validation: the checked table

Bridge half of task `fifo-depth-harness` (F3b of issue #34, after F3a = #32).
The generated models are the three checked-in Yosys 0.33 images of
`rtl/sync_fifo.sv` at `DEPTH in {2,3,4}` and `DATA_W = 1`, emitted by
`scripts/yosys_to_lean.py --depth D` into `SilicaMine/Spec/Gen/FifoD{2,3,4}.lean`
and never hand edited.

For each depth the decode `toRtlD` maps the generated state to the hand model
`Spec/RtlSyncFifo` at `N = DEPTH - 1` and `α = BitVec 1`: the pointers and the
occupancy by `BitVec.toNat`, the memory unchanged.  The theorems

* `fifoD2_step`, `fifoD3_step`, `fifoD4_step`  -- the step equality,
* `fifoD2_init`, `fifoD3_init`, `fifoD4_init`  -- the post-reset state,
* `fifoD2_reset`, `fifoD3_reset`, `fifoD4_reset` -- `rst_n = false` clears the
  `$adff` words and **holds** the `$dff` memory,
* `fifoD2_out`, `fifoD3_out`, `fifoD4_out`  -- the combinational output

are **checked tables**, not symbolic proofs: each step/output theorem is one
closed `Decidable` proposition discharged by `decide`, i.e. an exhaustive kernel
computation over one finite JSON image (64/512/2048 states times 8 inputs =
512/4096/16384 state-input pairs).  This module contributes no new FIFO
mathematics; the `∀ N α` theorems are `Spec/RtlSyncFifo`'s and are reused by
instantiation.

The `rtlFifoInv 2` hypothesis on the `DEPTH = 3` rows is not a proof
convenience: the RTL itself is only defined there.  The read `$pmux` is a
one-hot decode of `head_q` against `{0,1,2}`, and the representable value
`head_q = 3` falls through to the `x` default while `mem[3]` does not exist.
At `DEPTH = 2` and `DEPTH = 4` the decode covers the whole pointer space
(`DEPTH = 2^PTR_W`), so those rows carry **no** hypothesis.  Off the invariant
the emitted read is a totalisation (`mem (head.toNat % DEPTH)`), and no claim is
made there; `fifoSchema_step_fails_d3` proves the inv-free equality false.

Non-claims: no theorem quantifies over the generated model at a symbolic
`DEPTH` (the depth set is sampled: `{2,3,4}` at `DATA_W = 1`), `DEPTH = 8` is
outside `decide` reach, Yosys is trusted, and the `$dff` words carry no reset
(so `init` assigns zero by convention and the reset equality holds the memory).
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- The canonical input for the output equalities: `rtlFifoOut`'s input argument
is a phantom and the generated `out` takes no input, so this is the full
statement. -/
def anyInput : FifoInput (BitVec 1) := ⟨false, 0, false⟩

/-! ## Instances used by the kernel computations

`BitVec` has no global `Fintype` instance in this Mathlib, so the table needs one
locally; the `DecidableEq` for the hand state is local to this module (the frozen
`Spec/RtlSyncFifo.lean` is not edited) and splits the four fields.  These are
instances for the decision procedure, not definitions of the model. -/
section Instances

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

/-- Equality of the frozen output record, for the `out` tables. -/
local instance instDecidableEqFifoOutput : DecidableEq (FifoOutput (BitVec 1)) := by
  intro a b
  refine decidable_of_iff
    (a.outValid = b.outValid ∧ a.outData = b.outData ∧ a.inReady = b.inReady) ?_
  cases a; cases b; simp

/-- The reachability invariant is a conjunction of `Nat` comparisons; instance
search does not unfold the `def` on its own, so the `DEPTH = 3` implication is
decided through this local instance. -/
local instance instDecidableRtlFifoInv {N : Nat} (s : RtlFifoState (BitVec 1) N) :
    Decidable (rtlFifoInv N s) := by
  unfold rtlFifoInv
  infer_instance

/-! ## The decodes -/

/-- Decode the `DEPTH = 2` generated state: `BitVec.toNat` on the three control
words, the folded memory unchanged. -/
def toRtl2 (s : FifoD2.GState) : RtlFifoState (BitVec 1) 1 where
  head := s.head.toNat
  tail := s.tail.toNat
  count := s.count.toNat
  mem := s.mem

/-- Decode the `DEPTH = 3` generated state. -/
def toRtl3 (s : FifoD3.GState) : RtlFifoState (BitVec 1) 2 where
  head := s.head.toNat
  tail := s.tail.toNat
  count := s.count.toNat
  mem := s.mem

/-- Decode the `DEPTH = 4` generated state. -/
def toRtl4 (s : FifoD4.GState) : RtlFifoState (BitVec 1) 3 where
  head := s.head.toNat
  tail := s.tail.toNat
  count := s.count.toNat
  mem := s.mem

/-! ## The tables

Each `*_aux` is the closed proposition handed to `decide`.  The public theorems
below quantify over `GState` (and are the contract's statements); the auxiliary
form over the four fields is what the kernel enumerates, because `BitVec` and
`Fin (fifoDepth N) -> BitVec 1` are the finite types.
-/

/-! ### `DEPTH = 2` (calibration row, no hypothesis) -/

private theorem fifoD2_step_aux :
    ∀ (h t : BitVec 1) (c : BitVec 2) (m : Fin (fifoDepth 1) → BitVec 1)
      (iv : Bool) (d : BitVec 1) (ory : Bool),
      toRtl2 (FifoD2.step ⟨h, t, c, m⟩ true ⟨iv, d, ory⟩) =
        rtlFifoStep 1 (toRtl2 ⟨h, t, c, m⟩) ⟨iv, d, ory⟩ := by
  decide

private theorem fifoD2_out_aux :
    ∀ (h t : BitVec 1) (c : BitVec 2) (m : Fin (fifoDepth 1) → BitVec 1),
      FifoD2.out ⟨h, t, c, m⟩ = rtlFifoOut 1 (toRtl2 ⟨h, t, c, m⟩) anyInput := by
  decide

/-- **Checked table, `DEPTH = 2`, step.**  No hypothesis: the 1-bit pointer wrap
is total and the 2-bit counter agrees with `Nat` on all four values. -/
theorem fifoD2_step (s : FifoD2.GState) (iv : Bool) (d : BitVec 1) (ory : Bool) :
    toRtl2 (FifoD2.step s true ⟨iv, d, ory⟩) =
      rtlFifoStep 1 (toRtl2 s) ⟨iv, d, ory⟩ := by
  obtain ⟨h, t, c, m⟩ := s
  exact fifoD2_step_aux h t c m iv d ory

/-- **Checked table, `DEPTH = 2`, init.** -/
theorem fifoD2_init : toRtl2 (FifoD2.init) = rtlFifoInit (α := BitVec 1) 1 := rfl

/-- **Checked table, `DEPTH = 2`, reset.**  The `$adff` words clear and the
`$dff` memory is held. -/
theorem fifoD2_reset (s : FifoD2.GState) (i : FifoInput (BitVec 1)) :
    FifoD2.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨iv, d, ory⟩ := i
  rfl

/-- **Checked table, `DEPTH = 2`, output.**  Unconditional: `head : BitVec 1`
forces `head.toNat < 2`. -/
theorem fifoD2_out (s : FifoD2.GState) :
    FifoD2.out s = rtlFifoOut 1 (toRtl2 s) anyInput := by
  obtain ⟨h, t, c, m⟩ := s
  exact fifoD2_out_aux h t c m

/-! ### `DEPTH = 3` (the boundary row, `rtlFifoInv 2`) -/

private theorem fifoD3_step_aux :
    ∀ (h t : BitVec 2) (c : BitVec 2) (m : Fin (fifoDepth 2) → BitVec 1)
      (iv : Bool) (d : BitVec 1) (ory : Bool),
      rtlFifoInv 2 (toRtl3 ⟨h, t, c, m⟩) →
      toRtl3 (FifoD3.step ⟨h, t, c, m⟩ true ⟨iv, d, ory⟩) =
        rtlFifoStep 2 (toRtl3 ⟨h, t, c, m⟩) ⟨iv, d, ory⟩ := by
  decide

private theorem fifoD3_out_aux :
    ∀ (h t : BitVec 2) (c : BitVec 2) (m : Fin (fifoDepth 2) → BitVec 1),
      rtlFifoInv 2 (toRtl3 ⟨h, t, c, m⟩) →
      FifoD3.out ⟨h, t, c, m⟩ = rtlFifoOut 2 (toRtl3 ⟨h, t, c, m⟩) anyInput := by
  decide

/-- **Checked table, `DEPTH = 3`, step, under `rtlFifoInv 2`.**  The invariant
is the RTL's own defined domain: `head = 3` falls through to the read `$pmux`
`x` default and `mem[3]` does not exist. -/
theorem fifoD3_step (s : FifoD3.GState) (iv : Bool) (d : BitVec 1) (ory : Bool)
    (h : rtlFifoInv 2 (toRtl3 s)) :
    toRtl3 (FifoD3.step s true ⟨iv, d, ory⟩) =
      rtlFifoStep 2 (toRtl3 s) ⟨iv, d, ory⟩ := by
  obtain ⟨hh, tt, cc, mm⟩ := s
  exact fifoD3_step_aux hh tt cc mm iv d ory h

/-- **Checked table, `DEPTH = 3`, init.** -/
theorem fifoD3_init : toRtl3 (FifoD3.init) = rtlFifoInit (α := BitVec 1) 2 := rfl

/-- **Checked table, `DEPTH = 3`, reset.**  The `$adff` words clear and the
`$dff` memory is held. -/
theorem fifoD3_reset (s : FifoD3.GState) (i : FifoInput (BitVec 1)) :
    FifoD3.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨iv, d, ory⟩ := i
  rfl

/-- **Checked table, `DEPTH = 3`, output, under `rtlFifoInv 2`.** -/
theorem fifoD3_out (s : FifoD3.GState) (h : rtlFifoInv 2 (toRtl3 s)) :
    FifoD3.out s = rtlFifoOut 2 (toRtl3 s) anyInput := by
  obtain ⟨hh, tt, cc, mm⟩ := s
  exact fifoD3_out_aux hh tt cc mm h

/-! ### `DEPTH = 4` (the deepest inv-free row) -/

private theorem fifoD4_step_aux :
    ∀ (h t : BitVec 2) (c : BitVec 3) (m : Fin (fifoDepth 3) → BitVec 1)
      (iv : Bool) (d : BitVec 1) (ory : Bool),
      toRtl4 (FifoD4.step ⟨h, t, c, m⟩ true ⟨iv, d, ory⟩) =
        rtlFifoStep 3 (toRtl4 ⟨h, t, c, m⟩) ⟨iv, d, ory⟩ := by
  decide

private theorem fifoD4_out_aux :
    ∀ (h t : BitVec 2) (c : BitVec 3) (m : Fin (fifoDepth 3) → BitVec 1),
      FifoD4.out ⟨h, t, c, m⟩ = rtlFifoOut 3 (toRtl4 ⟨h, t, c, m⟩) anyInput := by
  decide

/-- **Checked table, `DEPTH = 4`, step, no hypothesis.**  The decode covers the
whole 2-bit pointer space (`DEPTH = 2^PTR_W`), so the inv-free equality is true
on every generated state, including the unreachable `count = 7`.  This is the
headline row of the table (16384 state-input pairs, one kernel `decide`). -/
theorem fifoD4_step (s : FifoD4.GState) (iv : Bool) (d : BitVec 1) (ory : Bool) :
    toRtl4 (FifoD4.step s true ⟨iv, d, ory⟩) =
      rtlFifoStep 3 (toRtl4 s) ⟨iv, d, ory⟩ := by
  obtain ⟨h, t, c, m⟩ := s
  exact fifoD4_step_aux h t c m iv d ory

/-- **Checked table, `DEPTH = 4`, init.** -/
theorem fifoD4_init : toRtl4 (FifoD4.init) = rtlFifoInit (α := BitVec 1) 3 := rfl

/-- **Checked table, `DEPTH = 4`, reset.**  The `$adff` words clear and the
`$dff` memory is held. -/
theorem fifoD4_reset (s : FifoD4.GState) (i : FifoInput (BitVec 1)) :
    FifoD4.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨iv, d, ory⟩ := i
  rfl

/-- **Checked table, `DEPTH = 4`, output.**  Unconditional: `head : BitVec 2`
forces `head.toNat < 4`. -/
theorem fifoD4_out (s : FifoD4.GState) :
    FifoD4.out s = rtlFifoOut 3 (toRtl4 s) anyInput := by
  obtain ⟨h, t, c, m⟩ := s
  exact fifoD4_out_aux h t c m

end Instances

end SilicaMine.Spec
