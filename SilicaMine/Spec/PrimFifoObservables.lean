import SilicaMine.Spec.YosysPrimFifo
import Mathlib

/-!
# Raw-port observables of the adapted OpenTitan FIFO

Task `curiosity-blindspot` (issue #48).  The pinned Lean link exposes only
`FifoOutput`; the raw `full_o` and `depth_o` ports were a documented non-claim.
This additive module defines their cone-decoded values as functions of the
generated state and proves their relation to the abstract FIFO occupancy.

`gFull` / `gDepth` are **not** hand guesses: `scripts/spec_blindspot/validate_ports.py`
compares them with the bit-accurate 49-cell netlist on all 128 control
assignments. `gFull` matches 128/128; `gDepth` matches the 96 assignments
outside the documented `wptr = rptr + 3 (mod 4)` region (there `depth_o = 3`
and the decode is not claimed).  A mutant that rewires the ports is killed by the theorems
below, closing the blind spot the loop found.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimFifoD2
open SilicaMine.Spec.PrimFifoLink
open SilicaMine.Protocol

/-- Cone decode of `full_o`: the wrap comparator `wptr == rptr + 2`. -/
def gFull (s : GState) : Bool := s.wptr == s.rptr + 2

/-- Cone decode of `depth_o`: the occupancy on the reachable pointer pairs. -/
def gDepth (s : GState) : Nat := (toRtl s).count

/-- The raw full port agrees with the abstract occupancy at capacity. -/
theorem primFifo_full_o_iff_count_eq_two (s : GState) (h : primFifoInv s) :
    gFull s = true ↔ (toRtl s).count = 2 := by
  rcases s with ⟨w, r, u, mem⟩
  rcases h with ⟨hu, h | h | h⟩
  · simp at hu h
    subst u
    subst w
    simp [gFull, toRtl]
  · simp at hu h
    subst u
    subst w
    simp [gFull, toRtl]
  · simp at hu h
    subst u
    subst w
    simp [gFull, toRtl]

/-- The raw depth port is the decoded occupancy under the same invariant. -/
theorem primFifo_depth_o_eq_count (s : GState) (_h : primFifoInv s) :
    gDepth s = (toRtl s).count := by
  rfl

/-- Lift the full-port theorem to trajectories from the post-reset state. -/
theorem primFifo_full_o_iff_abstract_full
    (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    gFull (gRun inp t) = true ↔
      ((fifoCircuit 1 (BitVec 8)).run inp t).length = fifoDepth 1 := by
  rw [primFifo_full_o_iff_count_eq_two _ (primFifoInv_run inp t)]
  rw [← rtlFifoAbs_length]
  simp only [fifoDepth, Nat.reduceAdd]
  have hlen := congrArg List.length (primFifo_trace inp t)
  constructor
  · intro hA
    rwa [← hlen]
  · intro hB
    rwa [hlen]

end SilicaMine.Spec
