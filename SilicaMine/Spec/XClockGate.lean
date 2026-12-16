import SilicaMine.Spec.XStickyLatency

/-!
# ICG / gated-clock / glitch boundary × X (`SilicaMine.Spec.XClockGate`, issue #99)

An additive REFORMALIZATION / artifact-extension module over the frozen
`XStateW W` and latency blind-spot layer.  The clock-boundary FSM separates
three independent state-variable groups: the level-sensitive enable latch
`enQ : FourState`, the previous sampled gated-clock level `clkQ : FourState`,
and the gated-domain data registers `data : XStateW W`.

The transition has transparency/hold/unknown-phase latch branches, an `and4`
gated clock with known-low masking of unknown enable, edge/glitch
classification from `clkQ`, a frozen-`xStep` capture on a rising edge, and an
old/new `mux4` merge on unknown/glitch captures that taints only differing
lanes known -> `.x` (a transition absent from frozen absorbing `xStep`).  High
phase holds `enQ`, a known low-phase `en` clears the latch while already-`.x`
data registers stay `.x`, and every data-lane `.x` persists for every input
stream and every later cycle (`clock_x_sticky_persistence`).

On the explicit witness stream `clockXStream j` (all functional `din` known;
only the cycle-0 low-phase enable sample is `.x`, causing an unknown gated
clock in cycle 1) the frozen transported X-free ideal observes 0 at cycle 3
while the circuit observes 1 at `3 + l`, blocking every sub-unity
`LatencyRefines` claim with observation gap exactly 1
(`clockGate_blocks_latencyRefines`).

Frozen declarations reused verbatim by import and never redefined:
`FourState`, `and4`, `mux4`, `SkidInput4`, `XState`, `xStep`, `xDet`,
`XStateW`, `SkidInput4W`, `xStepW`, `xTopObs`, `xFreeStreamSpec`,
`xTopObs_reg_x_eq_one`, `SeqCircuit`/`run`/`eval`, `LatencyRefines`,
`StreamSpec`.

No full Verilog X or clock semantics (no Z strength, multiple drivers,
pulse-width, propagation delay, setup/hold, event scheduling, or
MTBF/metastability physics), no real ICG cell/RTL, no new pin/cost API, and
no external tool are claimed.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-! ## Inputs, state, and helper functions -/

/-- Inputs to the clock boundary: current clock pin level, functional enable
request, a discrete gated-clock glitch event (no pulse-width or delay physics),
and the functional data input for each gated-domain register. -/
structure ClockInput (W : Nat) where
  clk : FourState
  en : FourState
  glitch : Bool
  din : Fin W → FourState

/-- Frozen clock-boundary state with independent state-variable groups:
the level-sensitive ICG enable latch output `enQ`, the previous sampled gated
clock level `clkQ` used for edge/glitch classification, and the gated-domain
data registers `data` over frozen `XStateW W`. -/
structure ClockState (W : Nat) where
  enQ : FourState
  clkQ : FourState
  data : XStateW W

/-- Edge classification for one gated-clock observation: no capture, a rising
edge capture, or an ambiguous/unknown edge (unknown gated clock or explicit
glitch event). -/
inductive ClockEdgeKind where
  | none
  | rise
  | unknown
  deriving DecidableEq, Repr

/-- Level-sensitive ICG enable latch next value.  In the low phase
(`clk = .zero`) the latch is transparent and takes `en`; in the high phase
(`clk = .one`) it holds `enQ`; for an unknown clock phase (`.x`/`.z`) the
transparent and hold outcomes are merged with the frozen `mux4` union
semantics (equal branches keep the known value, conflicting branches yield
`.x`). -/
def clockLatchNext (clk en enQ : FourState) : FourState :=
  if clk = .zero then en
  else if clk = .one then enQ
  else if en = enQ then en
  else .x

/-- Gated clock value: frozen `and4` of the clock pin and the enable latch.
A known low clock masks an unknown enable latch (`and4 .zero .x = .zero`). -/
def clockGatedClk (clk enQ : FourState) : FourState :=
  and4 clk enQ

/-- Classify whether this step captures data: an explicit glitch is always
unknown; a known-low gated clock never captures; a known-high gated clock is a
rising edge from a previous known-low level, no edge from a known-high level,
and ambiguous if the previous level was unknown; an unknown gated clock is
ambiguous. -/
def clockEdgeKind (oldGated newGated : FourState) (glitch : Bool) : ClockEdgeKind :=
  if glitch then .unknown
  else
    if newGated = .zero then .none
    else if newGated = .one then
      if oldGated = .zero then .rise
      else if oldGated = .one then .none
      else .unknown
    else .unknown

/-- Definitional transport of a clock-boundary input into the frozen width
input type, used only by the frozen X-free ideal spec transport.  Control
fields are known and the data field carries the functional `din`. -/
def clockToSkidInput {W : Nat} (i : ClockInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

/-- Data-register update for one step: hold on no edge; use frozen `xStep`
capture on a rising edge; merge the old register value with the new known
input on an unknown/glitch capture (`mux4 .x new old`), which keeps equal
branches known and taints differing lanes known -> `.x`.  Detector flags are
cleared on updated cells. -/
def clockDataNext {W : Nat} (s : ClockState W) (i : ClockInput W)
    (kind : ClockEdgeKind) : XStateW W :=
  match kind with
  | .none => s.data
  | .rise => fun j => xStep (s.data j) (clockToSkidInput i j)
  | .unknown =>
      fun j =>
        { reg := mux4 .x (i.din j) (s.data j).reg,
          underRst := false,
          muxX := false }

/-- ICG / gated-clock boundary transition:
* update the level-sensitive latch `enQ` via `clockLatchNext`;
* compute `gclk = and4 clk enQ` and record it as the new edge history `clkQ`;
* classify the edge from the previous `clkQ`, `gclk`, and the glitch event,
  then update each data lane via `clockDataNext`.
The gated clock uses the current latch output `s.enQ`, matching
`and4 .zero .x = .zero` masking and high-phase hold semantics. -/
def clockStep {W : Nat} (s : ClockState W) (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNext i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKind s.clkQ gclk i.glitch) }

/-- Initial clock-boundary state: known low latch `enQ = .zero`, known low
edge history `clkQ = .zero`, all data lanes known `.zero`. -/
def clockInit (W : Nat) : ClockState W where
  enQ := .zero
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- The clock-boundary sequential circuit; the observed output is the
gated-domain data register vector (`out s := s.data`), compatible with frozen
`xTopObs`. -/
def clockCircuit (W : Nat) : SeqCircuit (ClockState W) (ClockInput W) (XStateW W) where
  init := clockInit W
  next := fun s i => clockStep s i
  out := fun s => s.data

/-- Frozen X-free ideal transported along `clockToSkidInput`; never a
redefinition or weakening of `xFreeStreamSpec`. -/
def clockFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (ClockInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => clockToSkidInput (inp n)) t

/-- Explicit witness stream for target lane `j`: all functional `din` are
known on every cycle; only the cycle-0 low-phase enable sample is `.x`:
* cycle 0: `clk = .zero`, `en = .x`, `glitch = false`, all `din = .zero`
  (low phase transparently latches unknown enable while the gated clock stays
  known low, so cycle-0 data samples stay known `.zero`);
* cycle 1: `clk = .one`, `en = .zero`, `glitch = false`, `din j = .one` and
  other `din = .zero` (the unknown latch makes `gclk = and4 .one .x = .x`,
  an ambiguous capture; old `.zero` vs new `.one` taints only target `j` to
  `.x`, while clean neighbour lanes see equal `.zero` branches and stay
  known `.zero`);
* cycles `>= 2`: `clk = .zero`, `en = .zero`, `glitch = false`, all `din = .zero`
  (known low phase clears `enQ` to `.zero` and produces no edge, while the
  already-`.x` target lane persists). -/
def clockXStream {W : Nat} (j : Fin W) : Nat → ClockInput W
  | 0 =>
      { clk := .zero
        en := .x
        glitch := false
        din := fun _ => .zero }
  | n + 1 =>
      if n = 0 then
        { clk := .one
          en := .zero
          glitch := false
          din := fun k => if k = j then .one else .zero }
      else
        { clk := .zero
          en := .zero
          glitch := false
          din := fun _ => .zero }

/-! ## Frozen theorem signatures (bodies open at Stage 2) -/

-- L1: ICG latch leaves ------------------------------------------------------

/-- In the transparent low phase, an unknown enable request makes the latch
output unknown (known old latch output -> `.x` transition). -/
theorem clock_x_icg_unknown_enable_taint (W : Nat)
    (s : ClockState W) (i : ClockInput W)
    (hclk : i.clk = .zero) (hen : i.en = .x)
    (henQ : s.enQ = .zero ∨ s.enQ = .one) :
    (clockStep s i).enQ = .x := by
  simp [clockStep, clockLatchNext, hclk, hen]

/-- Under an unknown clock phase, conflicting known `en` and previous known
latch output merge to `.x` through the latch transparency/hold union. -/
theorem clock_x_icg_unknown_phase_taint (W : Nat)
    (s : ClockState W) (i : ClockInput W)
    (hclk : i.clk = .x ∨ i.clk = .z)
    (hen : i.en = .zero) (henQ : s.enQ = .one) :
    (clockStep s i).enQ = .x := by
  rcases hclk with h | h <;> simp [clockStep, clockLatchNext, h, hen, henQ]

-- L2: gated-clock data taint and lane separation ----------------------------

/-- An unknown gated clock (`and4 clk enQ = .x`) produces an ambiguous capture
in which old `.one` and new `.zero` known values merge to `.x` via frozen
`mux4` (a known -> `.x` transition absent from frozen absorbing `xStep`). -/
theorem clock_x_unknown_gclk_taints_data (W : Nat) [NeZero W]
    (s : ClockState W) (i : ClockInput W) (j : Fin W)
    (hgclk : clockGatedClk i.clk s.enQ = .x)
    (hold : (s.data j).reg = .one) (hdin : i.din j = .zero) :
    ((clockStep s i).data j).reg = .x := by
  have hedge : clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch = .unknown := by
    cases i.glitch <;> simp [clockEdgeKind, hgclk]
  simp [clockStep, clockDataNext, hedge, mux4, hold, hdin]

/-- An explicit glitch event forces an ambiguous capture that taints a
differing known lane to `.x`. -/
theorem clock_x_glitch_taints_known_data (W : Nat) [NeZero W]
    (s : ClockState W) (i : ClockInput W) (j : Fin W)
    (hglitch : i.glitch = true)
    (hold : (s.data j).reg = .one) (hdin : i.din j = .zero) :
    ((clockStep s i).data j).reg = .x := by
  have hedge : clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch = .unknown := by
    simp [clockEdgeKind, hglitch]
  simp [clockStep, clockDataNext, hedge, mux4, hold, hdin]

/-- On an ambiguous capture, a lane whose old and new known values differ is
tainted to `.x` while a distinct clean neighbour lane whose values agree stays
known (target / clean-neighbour separation). -/
theorem clock_x_merge_taints_only_differing_lane (W : Nat)
    (s : ClockState W) (i : ClockInput W) (j k : Fin W)
    (hedge : clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch = .unknown)
    (hjk : j ≠ k)
    (hjold : (s.data j).reg = .one) (hjnew : i.din j = .zero)
    (hkold : (s.data k).reg = .one) (hknew : i.din k = .one) :
    ((clockStep s i).data j).reg = .x ∧
    ((clockStep s i).data k).reg = .one := by
  simp [clockStep, clockDataNext, hedge, mux4, hjold, hjnew, hkold, hknew]

-- L3: masking, phase hold, and mode/data separation -------------------------

/-- Low-phase masking: with `clk = .zero` and unknown latch `enQ = .x`, frozen
`and4` yields a known-zero gated clock, the edge kind is `none` when no glitch
is present, and a known non-`.x` data lane is held unchanged (no
over-tainting). -/
theorem clock_x_low_phase_masks_unknown_enable (W : Nat) [NeZero W]
    (s : ClockState W) (i : ClockInput W) (j : Fin W)
    (hclk : i.clk = .zero) (henQ : s.enQ = .x) (hglitch : i.glitch = false)
    (hcur : (s.data j).reg ≠ .x) :
    clockGatedClk i.clk s.enQ = .zero ∧
    clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch = .none ∧
    ((clockStep s i).data j).reg = (s.data j).reg ∧
    ((clockStep s i).data j).reg ≠ .x := by
  have hg : clockGatedClk i.clk s.enQ = .zero := by
    simp [clockGatedClk, and4, hclk, henQ]
  have he : clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch = .none := by
    simp [clockEdgeKind, hg, hglitch]
  have hd : ((clockStep s i).data j).reg = (s.data j).reg := by
    simp [clockStep, clockDataNext, clockGatedClk, and4, clockEdgeKind, hclk, henQ, hglitch]
  refine ⟨hg, he, hd, ?_⟩
  rw [hd]
  exact hcur

/-- High-phase hold: with `clk = .one`, the latch output stays equal to the
existing known `enQ` (independent of `en` changes), and with no glitch and a
known previous clock level the edge kind is not ambiguous. -/
theorem clock_x_latch_holds_high_phase (W : Nat)
    (s : ClockState W) (i : ClockInput W)
    (hclk : i.clk = .one)
    (henQ : s.enQ = .zero ∨ s.enQ = .one)
    (hclkQ : s.clkQ = .zero ∨ s.clkQ = .one)
    (hglitch : i.glitch = false) :
    (clockStep s i).enQ = s.enQ ∧
    ((clockStep s i).enQ = .zero ∨ (clockStep s i).enQ = .one) ∧
    clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch ≠ .unknown := by
  rcases henQ with hq | hq <;> rcases hclkQ with hk | hk <;>
    simp [clockStep, clockLatchNext, clockGatedClk, and4, clockEdgeKind, hclk, hq, hk, hglitch]

/-- Mode/data state separation: a known low-phase `en` clears the latch `enQ`
to a known value while an already-`.x` data lane remains `.x` across the
step (the latch state is independent of the data-register persistence). -/
theorem clock_x_latch_clears_data_stays_x (W : Nat)
    (s : ClockState W) (i : ClockInput W) (j : Fin W)
    (hclk : i.clk = .zero)
    (hen : i.en = .zero ∨ i.en = .one)
    (hx : (s.data j).reg = .x) :
    ((clockStep s i).enQ = .zero ∨ (clockStep s i).enQ = .one) ∧
    ((clockStep s i).data j).reg = .x := by
  constructor
  · simp [clockStep, clockLatchNext, hclk]
    exact hen
  · unfold clockStep
    dsimp only
    rcases h : clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch with _ | _ | _
    · simpa [clockDataNext, h] using hx
    · simp [clockDataNext, h, xStep, hx]
    · simp [clockDataNext, h, mux4, hx]

-- L4: seed first lemma — forall-input multi-cycle X persistence -------------

/-- **Seed first lemma `clock_x_sticky_persistence`.**  Once a gated-domain
data lane `j` holds `.x` at any cycle of any run of the clock-boundary
circuit, it still holds `.x` for every input stream and every `k` cycles
later.  Proved via the ICG one-step hold across latch/edge/glitch/merge
branches and induction on `k`, not by pointwise frozen `xStepW`
re-application. -/
theorem clock_x_sticky_persistence (W : Nat) [NeZero W]
    (inp : Nat → ClockInput W) (t k : Nat) (j : Fin W)
    (h : (((clockCircuit W).eval inp t) j).reg = .x) :
    (((clockCircuit W).eval inp (t + k)) j).reg = .x := by
  have preserv : ∀ (s : ClockState W) (i : ClockInput W) (j : Fin W),
      (s.data j).reg = .x → ((clockStep s i).data j).reg = .x := by
    intro s i j hx
    unfold clockStep
    dsimp only
    rcases h : clockEdgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch with _ | _ | _
    · simpa [clockDataNext, h] using hx
    · simp [clockDataNext, h, xStep, hx]
    · simp [clockDataNext, h, mux4, hx]
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hstep : (((clockCircuit W).eval inp (t + k + 1)) j).reg = .x := by
        have hrun : (((clockCircuit W).eval inp (t + k)) j).reg = .x := ih
        rw [show t + k + 1 = (t + k) + 1 by omega]
        simp [SeqCircuit.eval, SeqCircuit.run, clockCircuit] at hrun ⊢
        exact preserv _ _ j hrun
      simpa [Nat.add_assoc] using hstep

-- L5: unbounded persistence contrast ----------------------------------------

/-- For every bound `B` there is an input stream and a cycle beyond `B` at
which the target data lane `j` is still `.x`. -/
theorem clock_x_unbounded_persistence (W : Nat) [NeZero W] (j : Fin W) (B : Nat) :
    ∃ (inp : Nat → ClockInput W) (k : Nat), B < k ∧
      (((clockCircuit W).eval inp (3 + k)) j).reg = .x := by
  refine ⟨clockXStream j, B + 1, by omega, ?_⟩
  have hbase : (((clockCircuit W).eval (clockXStream j) 3) j).reg = .x := by
    simp [clockCircuit, SeqCircuit.eval, SeqCircuit.run, clockStep, clockDataNext,
      clockLatchNext, clockGatedClk, clockEdgeKind, clockInit, clockXStream,
      and4, mux4]
  exact clock_x_sticky_persistence W (clockXStream j) 3 (B + 1) j hbase

-- L6: witness stream persistence, ideal-spec companion, and transport ------

/-- On the explicit witness stream `clockXStream j`, data lane `j` is `.x` at
every evaluation cycle `3 + l` (tainted at cycle 2 by the unknown gated clock
caused by the cycle-0 unknown enable; latch cleared at cycle 3; persistence
carries it for all later cycles). -/
theorem clockXStream_x_at_eval (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((clockCircuit W).eval (clockXStream j) (3 + l)) j).reg = .x := by
  have hbase : (((clockCircuit W).eval (clockXStream j) 3) j).reg = .x := by
    simp [clockCircuit, SeqCircuit.eval, SeqCircuit.run, clockStep, clockDataNext,
      clockLatchNext, clockGatedClk, clockEdgeKind, clockInit, clockXStream,
      and4, mux4]
  exact clock_x_sticky_persistence W (clockXStream j) 3 l j hbase

/-- The frozen transported X-free ideal observes a known bit (observation 0)
at lane `j` at cycle 3 on the witness stream. -/
theorem clockXStream_spec_zero (W : Nat) (j : Fin W) :
    xTopObs j (clockFreeStreamSpec j false (clockXStream j) 3) = 0 := by
  simp [clockFreeStreamSpec, clockXStream, clockToSkidInput, xFreeStreamSpec,
    xTopObs, xDet]

/-- `clockFreeStreamSpec` is the definitional transport of frozen
`xFreeStreamSpec` along `clockToSkidInput` (never a redefinition). -/
theorem clockFreeStreamSpec_apply (W : Nat) (j : Fin W) (d : Bool)
    (inp : Nat → ClockInput W) (t : Nat) :
    clockFreeStreamSpec j d inp t =
      xFreeStreamSpec j d (fun n => clockToSkidInput (inp n)) t := by
  rfl

-- L7: W = 2 vacuity / non-vacuity witness -----------------------------------

/-- G4/F2 witness at `W = 2`: on `clockXStream 0`, data lane 0 is `.x` at
cycle 3; the neighbour lane 1 and the registered latch `enQ` are known
(`.zero`); the ideal observes 0 while circuit top observations are 1 at target
lane 0 and 0 at clean neighbour lane 1. -/
theorem clock_x_nonvacuous :
    ∃ inp : Nat → ClockInput 2,
      (((clockCircuit 2).eval inp 3) 0).reg = .x ∧
      (((clockCircuit 2).eval inp 3) 1).reg = .zero ∧
      ((clockCircuit 2).run inp 3).enQ = .zero ∧
      xTopObs 0 (clockFreeStreamSpec 0 false inp 3) = 0 ∧
      xTopObs 0 ((clockCircuit 2).eval inp 3) = 1 ∧
      xTopObs 1 ((clockCircuit 2).eval inp 3) = 0 := by
  refine ⟨clockXStream 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact clockXStream_x_at_eval 2 0 0
  · simp [clockCircuit, SeqCircuit.eval, SeqCircuit.run, clockStep, clockDataNext,
      clockLatchNext, clockGatedClk, clockEdgeKind, clockInit, clockXStream,
      and4, mux4]
  · simp [clockCircuit, SeqCircuit.run, clockStep, clockLatchNext,
      clockGatedClk, clockEdgeKind, clockInit, clockXStream, and4]
  · exact clockXStream_spec_zero 2 0
  · exact xTopObs_reg_x_eq_one 0 _ (clockXStream_x_at_eval 2 0 0)
  · simp [clockCircuit, SeqCircuit.eval, SeqCircuit.run, clockStep, clockDataNext,
      clockLatchNext, clockGatedClk, clockEdgeKind, clockInit, clockXStream,
      and4, mux4, xTopObs, xDet]

-- L8: headline latency obstruction ------------------------------------------

/-- **Clock-boundary blind spot.**  For every positive width `W >= 1`, target
lane `j`, shift `l` and `ε < 1`, `LatencyRefines` fails against the frozen
transported X-free ideal: on the explicit witness stream `clockXStream j` the
circuit observes 1 at `3 + l` while the ideal observes 0 at cycle 3, so the
gap is exactly 1 and `1 <= ε` contradicts `hε`. -/
theorem clockGate_blocks_latencyRefines (W : Nat) [NeZero W]
    (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (clockCircuit W)
      (clockFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j ((clockCircuit W).eval (clockXStream j) (3 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (clockXStream_x_at_eval W j l)
  have hspec : xTopObs j (clockFreeStreamSpec j false (clockXStream j) 3) = 0 :=
    clockXStream_spec_zero W j
  have hle := h (clockXStream j) 3
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec
