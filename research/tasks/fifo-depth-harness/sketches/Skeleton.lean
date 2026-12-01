import SilicaMine.Spec.FifoDepthSchema
import SilicaMine.Spec.Gen.FifoD2
import SilicaMine.Spec.Gen.FifoD3
import SilicaMine.Spec.Gen.FifoD4

/-!
# G2 skeleton: frozen target statements for `fifo-depth-harness`

The 14 target theorem *types* of `contract.json` (`formal.statement` and
`statement_bodies`), elaborated against the generated per-depth modules and the
hand schema before the proofs exist.  The bodies are `sorry` on purpose: this
file lives outside `SilicaMine/`, so it is never imported by the library build
and cannot pollute `verify.sh`; it exists only to check that the statements
typecheck with `set_option autoImplicit false` at Gate G2.

    lake env lean research/tasks/fifo-depth-harness/sketches/Skeleton.lean

Non-claims (contract `non_claims`): the depth set is sampled
(`{2,3,4}` at `DATA_W = 1`), `DEPTH = 3` is `rtlFifoInv 2`-relative, and no
statement here quantifies over the generated model at a symbolic `DEPTH`.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.FifoDepthSkeleton

open SilicaMine.Spec SilicaMine.Protocol

/-- Decode the `DEPTH = 2` generated state. -/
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

/-- The canonical input for the output equalities. -/
def anyInput : FifoInput (BitVec 1) := ⟨false, 0, false⟩

/-! ## The schema (hand theorem and its negative half) -/

theorem fifoSchema_step_pow2 {N W k : Nat} (hk : 1 ≤ k) (hD : fifoDepth N = 2 ^ k)
    (s : SState N W) (i : FifoInput (BitVec W)) :
    sToRtl (sStep s i) = rtlFifoStep N (sToRtl s) i := by
  sorry

theorem fifoSchema_step_fails_d3 :
    sToRtl (sStep d3Witness d3Input) ≠
      rtlFifoStep 2 (sToRtl d3Witness) d3Input := by
  sorry

/-! ## `DEPTH = 2` -/

theorem fifoD2_step (s : FifoD2.GState) (iv : Bool) (d : BitVec 1) (ory : Bool) :
    toRtl2 (FifoD2.step s true ⟨iv, d, ory⟩) =
      rtlFifoStep 1 (toRtl2 s) ⟨iv, d, ory⟩ := by
  sorry

theorem fifoD2_init : toRtl2 (FifoD2.init) = rtlFifoInit (α := BitVec 1) 1 := by
  sorry

theorem fifoD2_reset (s : FifoD2.GState) (i : FifoInput (BitVec 1)) :
    FifoD2.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  sorry

theorem fifoD2_out (s : FifoD2.GState) :
    FifoD2.out s = rtlFifoOut 1 (toRtl2 s) anyInput := by
  sorry

/-! ## `DEPTH = 3` (inv-relative) -/

theorem fifoD3_step (s : FifoD3.GState) (iv : Bool) (d : BitVec 1) (ory : Bool)
    (h : rtlFifoInv 2 (toRtl3 s)) :
    toRtl3 (FifoD3.step s true ⟨iv, d, ory⟩) =
      rtlFifoStep 2 (toRtl3 s) ⟨iv, d, ory⟩ := by
  sorry

theorem fifoD3_init : toRtl3 (FifoD3.init) = rtlFifoInit (α := BitVec 1) 2 := by
  sorry

theorem fifoD3_reset (s : FifoD3.GState) (i : FifoInput (BitVec 1)) :
    FifoD3.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  sorry

theorem fifoD3_out (s : FifoD3.GState) (h : rtlFifoInv 2 (toRtl3 s)) :
    FifoD3.out s = rtlFifoOut 2 (toRtl3 s) anyInput := by
  sorry

/-! ## `DEPTH = 4` -/

theorem fifoD4_step (s : FifoD4.GState) (iv : Bool) (d : BitVec 1) (ory : Bool) :
    toRtl4 (FifoD4.step s true ⟨iv, d, ory⟩) =
      rtlFifoStep 3 (toRtl4 s) ⟨iv, d, ory⟩ := by
  sorry

theorem fifoD4_init : toRtl4 (FifoD4.init) = rtlFifoInit (α := BitVec 1) 3 := by
  sorry

theorem fifoD4_reset (s : FifoD4.GState) (i : FifoInput (BitVec 1)) :
    FifoD4.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  sorry

theorem fifoD4_out (s : FifoD4.GState) :
    FifoD4.out s = rtlFifoOut 3 (toRtl4 s) anyInput := by
  sorry

end SilicaMine.Spec.FifoDepthSkeleton
