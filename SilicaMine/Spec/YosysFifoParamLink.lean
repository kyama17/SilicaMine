import SilicaMine.Spec.YosysFifoParam
import SilicaMine.Spec.RtlSyncFifo
import Mathlib

/-!
# Translation validation at symbolic `DATA_W`: the generated `sync_fifo`

Bridge half of task `yosys-fifo-param` (F3a of issue #23, after F1 = #30).
The generated model lives in `SilicaMine/Spec/YosysFifoParam.lean`, emitted once
at `{W : Nat}` by `scripts/yosys_to_lean.py --width-symbol --module fifo` from
the checked-in Yosys 0.33 family `DATA_W in {1,2,3,5,8,32}` at **fixed
`DEPTH = 2`** (Lean `N = 1`).  `W` is the module parameter `DATA_W` of the
family, not a hard-coded letter: the emitter fits a width law over the family
(every width parameter and every word source is `c` or `k * DATA_W`) and refuses
on a violation.

The theorems below prove in the kernel, for every `W : Nat`, every state and
every input, that the generated transition system is the independently
hand-written shallow model `Spec/RtlSyncFifo.lean` after the decode
`toRtl : GState W -> RtlFifoState (BitVec W) 1`:

* `yosysFifoParam_step`  -- `toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i`
  with **no invariant hypothesis** (at `DEPTH = 2` the 1-bit pointer wrap is
  total and equals `$add`, and the 2-bit counter agrees with `Nat` on all four
  values, including the unreachable `count = 3`);
* `yosysFifoParam_reset` -- with `rst_n = false` the control is cleared and the
  memory is **held**, `gStep s false i = {head := 0, tail := 0, count := 0,
  mem := s.mem}` (the `$dff` words carry no reset);
* `yosysFifoParam_init`  -- `toRtl (gInit W) = rtlFifoInit 1` (the all-zero
  memory is a modelling convention, not a netlist fact);
* `yosysFifoParam_out`   -- `gOut s = rtlFifoOut 1 (toRtl s) i`;
* `yosysFifoParam_run` / `yosysFifoParam_trace` -- the generated trajectory
  abstracts to the `fifoCircuit 1 (BitVec W)` trajectory, for the
  zero-initialised run only;
* the `Protocol.SyncFifo` interface properties transfer.

Proof shape: 64 control/input cases (`2 * 2 * 4` state of head/tail/count times
`2 * 2` input bit pairs), each closed by `simp`; the memory field is the same
`Function.update` on both sides, so it closes by congruence on `Fin 2`.  Every
payload position carries the *same atomic* `BitVec W` leaf (`i.inData`, `s.mem k`,
`BitVec.ofNat W 0`), because the netlist never inspects a bit inside a payload
word (the emitter refuses a data-class comparator/adder, contract L5).  No
`decide`, `bv_decide`, `native_decide`, `BitVec.ext` or `funext` is used.

Non-claims: `Spec.RtlSyncFifo` is already parametric in `N` and `α`, so the FIFO
theorems are a re-instantiation at `N = 1, α = BitVec W`; the new content is the
Yosys-to-hand equality for this block.  `DEPTH` is fixed at 2 (a `DEPTH = 3`
instance loses the inv-free headline at the out-of-range pointer, F3b).  Yosys
0.33 and its JSON serialisation are trusted; the kernel proves the *image* of
the checked-in family, not the translator.  There is no claim about a run from a
non-zero memory, no SystemVerilog conformance and no synthesis claim.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open YosysFifoParam

/-- Decode the generated state into the hand model: the pointers and the
occupancy are `BitVec.toNat`; the memory array is the same function. -/
def toRtl {W : Nat} (s : GState W) : RtlFifoState (BitVec W) 1 where
  head := s.head.toNat
  tail := s.tail.toNat
  count := s.count.toNat
  mem := s.mem

/-- Generated clock-edge transition, with the explicit `rst_n` argument. -/
abbrev gStep {W : Nat} (s : GState W) (rst_n : Bool)
    (i : FifoInput (BitVec W)) : GState W :=
  YosysFifoParam.step s rst_n i

/-- Generated combinational output. -/
abbrev gOut {W : Nat} (s : GState W) : FifoOutput (BitVec W) :=
  YosysFifoParam.out s

/-- Generated post-reset state: the `$adff` `ARST_VALUE`s and the all-zero
memory (a convention, contract L8). -/
abbrev gInit (W : Nat) : GState W :=
  YosysFifoParam.init W

/-- Generated state trajectory; reset is deasserted on every step, and the run
starts from `gInit` (all-zero memory). -/
def gRun {W : Nat} (inp : Nat → FifoInput (BitVec W)) : Nat → GState W
  | 0 => gInit W
  | t + 1 => gStep (gRun inp t) true (inp t)

/-- **Translation equality (step), for every data width, no invariant.** -/
theorem yosysFifoParam_step (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨vh⟩ := h
  obtain ⟨vt⟩ := t
  obtain ⟨vc⟩ := c
  fin_cases vh <;> fin_cases vt <;> fin_cases vc <;>
    cases iv <;> cases ory <;>
    simp [gStep, toRtl, YosysFifoParam.step, rtlFifoStep, rtlFifoPush, rtlFifoPop,
      rtlFifoWrap, fifoDepth]

/-- **Reset equality, for every data width.**  With `rst_n` low the generated
step clears the pointers and the counter and **holds** the memory: the `$dff`
words have no reset and the RTL does not assign `mem` in its reset branch. -/
theorem yosysFifoParam_reset (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    gStep s false i = { head := 0, tail := 0, count := 0, mem := s.mem } := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  simp [gStep, YosysFifoParam.step]

/-- **Translation equality (init), for every data width.**  The generated
post-reset state is the hand model's reset state; the all-zero memory is the
`init` convention (L8), not a netlist fact. -/
theorem yosysFifoParam_init (W : Nat) :
    toRtl (gInit W) = rtlFifoInit (α := BitVec W) 1 := by
  rfl

/-- **Translation equality (output), for every data width.**  The generated
combinational output is the hand model's output; `outData` is the read mux,
gated into the `Option` of the frozen `FifoOutput` interface by `out_valid`. -/
theorem yosysFifoParam_out (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    gOut s = rtlFifoOut 1 (toRtl s) i := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨vh⟩ := h
  fin_cases vh <;>
    simp [gOut, toRtl, YosysFifoParam.out, rtlFifoOut, fifoDepth]

/-- **Trajectory equality, for every data width.**  Induction on the cycle:
the step equality plus the init equality. -/
theorem yosysFifoParam_run (W : Nat) (inp : Nat → FifoInput (BitVec W)) :
    ∀ t, toRtl (gRun inp t) = rtlFifoRun 1 inp t := by
  intro t
  induction t with
  | zero => simp [gRun, rtlFifoRun, rtlFifoCircuit, Rtl.run_zero, yosysFifoParam_init]
  | succ t ih =>
    show toRtl (gStep (gRun inp t) true (inp t)) = rtlFifoRun 1 inp (t + 1)
    rw [yosysFifoParam_step, ih]
    rfl

/-- **Trace equivalence, for every data width.**  The abstraction of the
generated trajectory is the abstract `fifoCircuit` trajectory at `BitVec W`.
Only the zero-initialised run `gRun` (from `gInit`) is claimed. -/
theorem yosysFifoParam_trace (W : Nat) (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec W)).run inp t := by
  rw [yosysFifoParam_run]
  exact rtlFifo_trace (α := BitVec W) 1 inp t

/-! ## Property transfer to the generated model, at every width -/

/-- **One-step simulation, generated side.**  Under the reachability invariant
the generated transition commutes with the abstraction into `fifoStep`. -/
theorem yosysFifoParam_one_step (W : Nat) (s : GState W) (i : FifoInput (BitVec W))
    (h : rtlFifoInv 1 (toRtl s)) :
    rtlFifoAbs 1 (toRtl (gStep s true i)) = fifoStep 1 (rtlFifoAbs 1 (toRtl s)) i := by
  rw [yosysFifoParam_step]
  exact rtlFifo_one_step 1 (toRtl s) i h

/-- **Reachability invariant of the generated trajectory.** -/
theorem yosysFifoParam_inv (W : Nat) (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    rtlFifoInv 1 (toRtl (gRun inp t)) := by
  rw [yosysFifoParam_run]
  exact rtlFifo_inv_holds 1 inp t

/-- **Output transfer.**  The generated output at cycle `t` is the abstract
output of the abstract trajectory. -/
theorem yosysFifoParam_output (W : Nat) (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    gOut (gRun inp t) = (fifoCircuit 1 (BitVec W)).eval inp t := by
  rw [yosysFifoParam_out W (gRun inp t) (inp t), yosysFifoParam_run]
  exact rtlFifo_obs_eq 1 inp t

/-- **Accepted-step list, generated side.** -/
theorem yosysFifoParam_inStep_eq (W : Nat) (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    rtlFifoInStep 1 (toRtl (gRun inp t)) (inp t) =
      fifoInStep 1 (rtlFifoAbs 1 (toRtl (gRun inp t))) (inp t) :=
  rtlFifoInStep_eq 1 _ _

/-- **Emitted-step list, generated side.** -/
theorem yosysFifoParam_outStep_eq (W : Nat) (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    rtlFifoOutStep 1 (toRtl (gRun inp t)) (inp t) =
      fifoOutStep (rtlFifoAbs 1 (toRtl (gRun inp t))) (inp t) :=
  rtlFifoOutStep_eq 1 _ _

/-- **Single-cycle conservation, generated side.**  Under the invariant the
emitted beat followed by the new queue is the old queue followed by the
accepted beat. -/
theorem yosysFifoParam_step_queue_eq (W : Nat) (s : GState W)
    (i : FifoInput (BitVec W)) (h : rtlFifoInv 1 (toRtl s)) :
    rtlFifoOutStep 1 (toRtl s) i ++ rtlFifoAbs 1 (toRtl (gStep s true i)) =
      rtlFifoAbs 1 (toRtl s) ++ rtlFifoInStep 1 (toRtl s) i := by
  rw [yosysFifoParam_step]
  exact rtlFifo_step_queue_eq 1 (toRtl s) i h

/-- **Backpressure stability, generated side.**  While the downstream is not
ready, the generated output valid and data are stable. -/
theorem yosysFifoParam_output_stable (W : Nat)
    (inp : Nat → FifoInput (BitVec W)) (t : Nat)
    (hval : (gOut (gRun inp t)).outValid = true)
    (hnr : (inp t).outReady = false) :
    (gOut (gRun inp (t + 1))).outValid = true ∧
      (gOut (gRun inp (t + 1))).outData = (gOut (gRun inp t)).outData := by
  have hval' : (rtlFifoOut 1 (toRtl (gRun inp t)) (inp t)).outValid = true := by
    rw [← yosysFifoParam_out W (gRun inp t) (inp t)]
    exact hval
  have h := rtlFifoStep_output_stable 1 (toRtl (gRun inp t)) (inp t)
    (yosysFifoParam_inv W inp t) hval' hnr
  rw [show gRun inp (t + 1) = gStep (gRun inp t) true (inp t) from rfl]
  rw [show gOut (gStep (gRun inp t) true (inp t)) =
      rtlFifoOut 1 (rtlFifoStep 1 (toRtl (gRun inp t)) (inp t)) (inp t) from by
    rw [yosysFifoParam_out, yosysFifoParam_step]]
  rw [show gOut (gRun inp t) = rtlFifoOut 1 (toRtl (gRun inp t)) (inp t) from
    yosysFifoParam_out W (gRun inp t) (inp t)]
  exact h

/-- **Data integrity, generated side.**  Everything emitted so far followed by
the abstract queue is exactly the sequence of accepted beats. -/
theorem yosysFifoParam_data_integrity (W : Nat)
    (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    rtlFifoEmittedTrace 1 inp t ++ rtlFifoAbs 1 (toRtl (gRun inp t)) =
      rtlFifoAcceptedTrace 1 inp t := by
  rw [yosysFifoParam_run]
  exact rtlFifo_data_integrity 1 inp t

/-- **Bounded occupancy, generated side.**  The abstract queue of the generated
trajectory never holds more than `DEPTH = 2` beats. -/
theorem yosysFifoParam_bounded_occupancy (W : Nat)
    (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    (rtlFifoAbs 1 (toRtl (gRun inp t))).length ≤ fifoDepth 1 := by
  rw [yosysFifoParam_run]
  exact rtlFifo_bounded_occupancy 1 inp t

end SilicaMine.Spec
