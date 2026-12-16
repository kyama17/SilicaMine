import SilicaMine.Spec.XClockGate

/-!
# Vacuity witnesses for `x-clock-gate` (issue #99)

Concrete `W = 2` instantiations of the frozen ICG / gated-clock / glitch
boundary theorems.  The witness stream `clockXStream 0` has all functional
`din` known at every cycle; only the cycle-0 low-phase enable boundary sample
is `.x`, which latches an unknown enable while the gated clock stays known low.
At cycle 1 the unknown latch makes `clk = .one` produce an unknown gated clock
(`and4 .one .x = .x`), so the ambiguous capture merges old `.zero` and new
`.one` at target lane 0 to `.x` while clean neighbour lane 1 stays known
`.zero`; the known low phase clears `enQ` to `.zero` at cycle 2 (state 3) and
target `.x` persists.

* `clock_x_nonvacuous`: target lane 0 `.x`, clean neighbour lane 1 `.zero`,
  `enQ = .zero`, ideal observation 0, circuit top observations 1/0;
* concrete ICG latch known -> `.x` taint leaves (low-phase unknown enable and
  unknown-phase conflicting branches);
* unknown gated-clock / glitch merge taint and differing-lane-only separation;
* low-phase `and4` masking no over-taint, high-phase latch hold, known latch
  clear with `.x` data persistence;
* forall-input multi-cycle persistence at `3 + l` and unbounded persistence
  beyond bound 50 on the witness stream;
* observation gap exactly 1 realising the headline obstruction for `ε = 1/2`.

These are concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Concrete `W = 2` states and inputs -/

/-- State with known low latch, known low edge history, and clean data. -/
def vacClockCleanState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- State with known-high latch and known low edge history. -/
def vacClockHighLatchState : ClockState 2 where
  enQ := .one
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- State with unknown latch `enQ = .x` and known low edge history. -/
def vacClockUnknownLatchState : ClockState 2 where
  enQ := .x
  clkQ := .zero
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- State whose target lane 0 is known `.one` while lane 1 is known `.zero`. -/
def vacClockTargetOneState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .one, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- State where both lanes hold known `.one` (merge separation witness). -/
def vacClockBothOneState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun _ => { reg := .one, underRst := false, muxX := false }

/-- State with lane 0 already `.x` and clean neighbour lane 1 `.zero`. -/
def vacClockClearState : ClockState 2 where
  enQ := .zero
  clkQ := .zero
  data := fun k =>
    if k = (0 : Fin 2) then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Low-phase input with unknown enable and all-known zero data. -/
def vacClockLowUnknownEnInput : ClockInput 2 where
  clk := .zero
  en := .x
  glitch := false
  din := fun _ => .zero

/-- Unknown-clock-phase input with known zero enable and data. -/
def vacClockUnknownPhaseInput : ClockInput 2 where
  clk := .x
  en := .zero
  glitch := false
  din := fun _ => .zero

/-- High-phase input with known zero enable and known data. -/
def vacClockHighPhaseInput : ClockInput 2 where
  clk := .one
  en := .zero
  glitch := false
  din := fun _ => .zero

/-- High-phase input with a changing known-zero enable (latch hold test). -/
def vacClockHighPhaseUnknownEnInput : ClockInput 2 where
  clk := .one
  en := .x
  glitch := false
  din := fun _ => .zero

/-- Input with an explicit glitch event and all-known zero data. -/
def vacClockGlitchInput : ClockInput 2 where
  clk := .zero
  en := .zero
  glitch := true
  din := fun _ => .zero

/-- Input for merge separation: target lane 0 receives `.zero`, neighbour
lane 1 receives `.one`. -/
def vacClockMergeInput : ClockInput 2 where
  clk := .zero
  en := .zero
  glitch := true
  din := fun k => if k = (0 : Fin 2) then .zero else .one

/-- Low-phase input with known zero enable clearing the latch. -/
def vacClockClearInput : ClockInput 2 where
  clk := .zero
  en := .zero
  glitch := false
  din := fun _ => .zero

/-! ## `W = 2` non-vacuity witness from the frozen theorem -/

example : ∃ inp : Nat → ClockInput 2,
      (((clockCircuit 2).eval inp 3) 0).reg = .x ∧
      (((clockCircuit 2).eval inp 3) 1).reg = .zero ∧
      ((clockCircuit 2).run inp 3).enQ = .zero ∧
      xTopObs 0 (clockFreeStreamSpec 0 false inp 3) = 0 ∧
      xTopObs 0 ((clockCircuit 2).eval inp 3) = 1 ∧
      xTopObs 1 ((clockCircuit 2).eval inp 3) = 0 :=
  clock_x_nonvacuous

/-- The witness stream supplies known `din` at every cycle; only the cycle-0
`en` boundary sample is `.x`. -/
example (n : Nat) (k : Fin 2) :
    ((clockXStream (0 : Fin 2) n).din k ≠ .x ∧
      (clockXStream (0 : Fin 2) n).din k ≠ .z) := by
  match n with
  | 0 => simp [clockXStream]
  | 1 =>
      have hk : k.val = 0 ∨ k.val = 1 := by omega
      rcases hk with hk | hk
      · have hk0 : k = (0 : Fin 2) := Fin.ext hk
        subst hk0
        simp [clockXStream]
      · have hk1 : k = (1 : Fin 2) := Fin.ext hk
        subst hk1
        simp [clockXStream]
  | _ + 2 => simp [clockXStream]

/-- On the witness stream the cycle-0 low-phase enable sample is `.x`, while
every later enable sample is known `.zero`; all clocks and glitches are known. -/
example :
    (clockXStream (0 : Fin 2) 0).en = .x ∧
    (clockXStream (0 : Fin 2) 1).en = .zero ∧
    (clockXStream (0 : Fin 2) 2).en = .zero ∧
    (clockXStream (0 : Fin 2) 0).clk = .zero ∧
    (clockXStream (0 : Fin 2) 1).clk = .one ∧
    (clockXStream (0 : Fin 2) 2).clk = .zero ∧
    (clockXStream (0 : Fin 2) 1).glitch = false := by
  simp [clockXStream]

/-- Explicit witness trajectory: run 1 latches unknown `enQ` while `clkQ` stays
known low; run 2 has unknown `clkQ` and taints only target lane 0; run 3 clears
`enQ` to known `.zero` while target lane 0 persists `.x` and neighbour lane 1
stays `.zero`. -/
example :
    ((clockCircuit 2).run (clockXStream (0 : Fin 2)) 1).enQ = .x ∧
    ((clockCircuit 2).run (clockXStream (0 : Fin 2)) 1).clkQ = .zero ∧
    ((clockCircuit 2).run (clockXStream (0 : Fin 2)) 2).clkQ = .x ∧
    (((clockCircuit 2).eval (clockXStream (0 : Fin 2)) 2) 0).reg = .x ∧
    (((clockCircuit 2).eval (clockXStream (0 : Fin 2)) 2) 1).reg = .zero ∧
    ((clockCircuit 2).run (clockXStream (0 : Fin 2)) 3).enQ = .zero ∧
    (((clockCircuit 2).eval (clockXStream (0 : Fin 2)) 3) 0).reg = .x ∧
    (((clockCircuit 2).eval (clockXStream (0 : Fin 2)) 3) 1).reg = .zero := by
  simp [clockCircuit, SeqCircuit.run, SeqCircuit.eval, clockStep, clockInit,
    clockDataNext, clockLatchNext, clockGatedClk, clockEdgeKind, clockXStream,
    and4, mux4]

/-! ## Concrete ICG latch known -> `.x` taint leaves -/

/-- Transparent low phase with unknown enable taints the latch known -> `.x`. -/
example :
    (clockStep vacClockCleanState vacClockLowUnknownEnInput).enQ = .x :=
  clock_x_icg_unknown_enable_taint 2 vacClockCleanState vacClockLowUnknownEnInput
    rfl rfl (by simp [vacClockCleanState])

/-- Unknown clock phase with conflicting known enable `.zero` and old latch
`.one` merges to `.x`. -/
example :
    (clockStep vacClockHighLatchState vacClockUnknownPhaseInput).enQ = .x :=
  clock_x_icg_unknown_phase_taint 2 vacClockHighLatchState vacClockUnknownPhaseInput
    (by simp [vacClockUnknownPhaseInput]) rfl (by simp [vacClockHighLatchState])

/-! ## Concrete unknown-gclk / glitch merge taint and lane separation -/

/-- Unknown gated clock `and4 .one .x = .x` taints a clean known `.one` lane to
`.x` when new known data is `.zero`. -/
example :
    ((clockStep vacClockUnknownLatchState vacClockHighPhaseInput).data 0).reg = .x :=
  clock_x_unknown_gclk_taints_data 2 vacClockUnknownLatchState vacClockHighPhaseInput 0
    (by simp [clockGatedClk, and4, vacClockUnknownLatchState, vacClockHighPhaseInput])
    (by simp [vacClockUnknownLatchState])
    (by simp [vacClockHighPhaseInput])

/-- Explicit glitch event taints a differing known lane to `.x`. -/
example :
    ((clockStep vacClockTargetOneState vacClockGlitchInput).data 0).reg = .x :=
  clock_x_glitch_taints_known_data 2 vacClockTargetOneState vacClockGlitchInput 0
    rfl (by simp [vacClockTargetOneState]) (by simp [vacClockGlitchInput])

/-- On an ambiguous capture, differing lane 0 taints to `.x` while equal
clean neighbour lane 1 stays known `.one`. -/
example :
    ((clockStep vacClockBothOneState vacClockMergeInput).data 0).reg = .x ∧
    ((clockStep vacClockBothOneState vacClockMergeInput).data 1).reg = .one :=
  clock_x_merge_taints_only_differing_lane 2 vacClockBothOneState vacClockMergeInput
    0 1
    (by simp [clockEdgeKind, vacClockMergeInput])
    (by decide)
    (by simp [vacClockBothOneState]) (by simp [vacClockMergeInput])
    (by simp [vacClockBothOneState]) (by simp [vacClockMergeInput])

/-! ## Concrete masking, high-phase hold, and mode/data separation -/

/-- Low phase with unknown latch `enQ = .x` masks to known `.zero` gated clock,
no edge, and holds a known non-`.x` lane unchanged (no over-taint). -/
example :
    clockGatedClk vacClockLowUnknownEnInput.clk vacClockUnknownLatchState.enQ = .zero ∧
    clockEdgeKind vacClockUnknownLatchState.clkQ
        (clockGatedClk vacClockLowUnknownEnInput.clk vacClockUnknownLatchState.enQ)
        vacClockLowUnknownEnInput.glitch = .none ∧
    ((clockStep vacClockUnknownLatchState vacClockLowUnknownEnInput).data 0).reg =
      (vacClockUnknownLatchState.data 0).reg ∧
    ((clockStep vacClockUnknownLatchState vacClockLowUnknownEnInput).data 0).reg ≠ .x :=
  clock_x_low_phase_masks_unknown_enable 2 vacClockUnknownLatchState
    vacClockLowUnknownEnInput 0
    rfl (by simp [vacClockUnknownLatchState]) rfl
    (by simp [vacClockUnknownLatchState])

/-- High phase holds the existing known latch even with a changing enable
request, and with no glitch the edge kind is not ambiguous. -/
example :
    (clockStep vacClockHighLatchState vacClockHighPhaseUnknownEnInput).enQ =
      vacClockHighLatchState.enQ ∧
    ((clockStep vacClockHighLatchState vacClockHighPhaseUnknownEnInput).enQ = .zero ∨
      (clockStep vacClockHighLatchState vacClockHighPhaseUnknownEnInput).enQ = .one) ∧
    clockEdgeKind vacClockHighLatchState.clkQ
      (clockGatedClk vacClockHighPhaseUnknownEnInput.clk vacClockHighLatchState.enQ)
      vacClockHighPhaseUnknownEnInput.glitch ≠ .unknown :=
  clock_x_latch_holds_high_phase 2 vacClockHighLatchState vacClockHighPhaseUnknownEnInput
    rfl (by simp [vacClockHighLatchState]) (by simp [vacClockHighLatchState])
    (by simp [vacClockHighPhaseUnknownEnInput])

/-- Known low-phase enable clears `enQ` to a known value while an already-`.x`
data lane 0 remains `.x`. -/
example :
    ((clockStep vacClockClearState vacClockClearInput).enQ = .zero ∨
      (clockStep vacClockClearState vacClockClearInput).enQ = .one) ∧
    ((clockStep vacClockClearState vacClockClearInput).data 0).reg = .x :=
  clock_x_latch_clears_data_stays_x 2 vacClockClearState vacClockClearInput 0
    rfl (by simp [vacClockClearInput]) (by simp [vacClockClearState])

/-! ## Multi-cycle and unbounded persistence on the witness stream -/

/-- Forall-input persistence instantiated at arbitrary stream, start, duration
and lane. -/
example (inp : Nat → ClockInput 2) (t k : Nat) (j : Fin 2)
    (h : (((clockCircuit 2).eval inp t) j).reg = .x) :
    (((clockCircuit 2).eval inp (t + k)) j).reg = .x :=
  clock_x_sticky_persistence 2 inp t k j h

/-- On the explicit witness stream, lane 0 is `.x` at every cycle `3 + l`. -/
example (l : Nat) :
    (((clockCircuit 2).eval (clockXStream (0 : Fin 2)) (3 + l)) 0).reg = .x :=
  clockXStream_x_at_eval 2 (0 : Fin 2) l

/-- Unbounded persistence: some cycle beyond bound 50 still holds `.x`. -/
example : ∃ (inp : Nat → ClockInput 2) (k : Nat), 50 < k ∧
    (((clockCircuit 2).eval inp (3 + k)) 0).reg = .x :=
  clock_x_unbounded_persistence 2 (0 : Fin 2) 50

/-! ## Observation gap exactly 1 and headline obstruction -/

/-- Frozen transported ideal observes 0 at target lane 0 at cycle 3. -/
example :
    xTopObs 0 (clockFreeStreamSpec 0 false
      (clockXStream (0 : Fin 2)) 3) = 0 :=
  clockXStream_spec_zero 2 (0 : Fin 2)

/-- Circuit top observation at target lane 0 is 1 at cycle `3 + l`. -/
example (l : Nat) :
    xTopObs 0 ((clockCircuit 2).eval (clockXStream (0 : Fin 2)) (3 + l)) = 1 :=
  xTopObs_reg_x_eq_one 0 _
    (clockXStream_x_at_eval 2 (0 : Fin 2) l)

/-- Definitional transport certificate at `W = 2`. -/
example (inp : Nat → ClockInput 2) (t : Nat) :
    clockFreeStreamSpec 0 false inp t =
      xFreeStreamSpec 0 false (fun n => clockToSkidInput (inp n)) t :=
  clockFreeStreamSpec_apply 2 0 false inp t

/-- The headline blind spot instantiates at `ε = 1 / 2`, shift 3. -/
example : ¬ LatencyRefines (xTopObs 0) (1 / 2 : ℝ) 3
    (clockCircuit 2) (clockFreeStreamSpec 0 false) :=
  clockGate_blocks_latencyRefines 2 0 3 (by norm_num)

end SilicaMine.Spec
