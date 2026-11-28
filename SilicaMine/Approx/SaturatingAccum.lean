import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SilicaMine.Core.Circuit
import SilicaMine.Protocol.ValidReady

/-!
# Saturating accumulators with `valid`/`ready` stall control, and stochastic rounding

This file develops two connected pieces of an approximate-arithmetic theory for
hardware accumulators.

## Saturating accumulator

A synchronous accumulator consumes one beat per cycle.  A beat carries the
`valid`/`ready` handshake lines, the addend `x`, and the rounding perturbation
`r` that the datapath actually produced on that beat.  The datapath updates
its state only when `valid && ready` holds; stalled cycles leave the state
untouched, which is `satAcc_stall_invariance`.

Three datapaths are compared:

* `exactAccCircuit` — unbounded exact arithmetic, the reference semantics;
* `rawAccCircuit` — the same arithmetic as the hardware but without the
  saturation clamp, used as a proof device to characterise the *unclamped*
  trajectory;
* `satAccCircuit M` — the physical hardware: it adds the rounded value and then
  clamps symmetrically into `[-M, M]` via `satClamp`.

The clamp `satClamp M` is bounded, is the identity inside `[-M, M]`, is
1-Lipschitz, and its distance to the identity is exactly the overflow penalty
`max 0 (|x| - M)` (`satClamp_overflow_penalty`).  From these facts:

* `satAcc_no_overflow` — a sufficient condition
  (`activeFires * (B + ε_r) ≤ M`) under which the clamp is never active during
  the first `t` cycles, so the hardware trajectory coincides with the unclamped
  one;
* `satAcc_error_bound` — for an arbitrary number of cycles the accumulated
  error is at most `activeFires * ε_r + overflowPenalty`, one rounding term per
  firing cycle plus the total saturation penalty;
* `satAcc_error_tight` — a concrete instance in which the bound is attained
  with equality.

## Stochastic rounding

Rounding to nearest is biased when applied to a long accumulation, whereas
stochastic rounding rounds `x` up to `⌊x⌋ + 1` with probability `frac x` and
down to `⌊x⌋` with probability `1 - frac x`.  With `frac x = x - ⌊x⌋` we prove
that the expected rounded value is exactly `x` (`stochastic_round_unbiased`),
that its variance is `frac x * (1 - frac x) ≤ 1/4`
(`stochastic_round_variance_bound`), and that summing `N` independent
stochastic roundings is unbiased (`stochastic_round_sum_unbiased`), where the
joint expectation `piExpect` is the iterated two-point expectation over the
`N` independent binary draws.
-/

namespace SilicaMine.Approx

open scoped BigOperators
open SilicaMine.Core

noncomputable section

/-! ### The symmetric saturation clamp -/

/-- Symmetric saturation of `x` into the interval `[-M, M]`. -/
def satClamp (M x : ℝ) : ℝ := max (-M) (min M x)

/-- The clamp of any real number lies in `[-M, M]`. -/
theorem satClamp_bounded (M x : ℝ) (hM : 0 ≤ M) :
    -M ≤ satClamp M x ∧ satClamp M x ≤ M := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- Inside `[-M, M]` the clamp is the identity. -/
theorem satClamp_eq_self (M x : ℝ) (hlo : -M ≤ x) (hhi : x ≤ M) :
    satClamp M x = x := by
  unfold satClamp
  rw [min_eq_right hhi, max_eq_right hlo]

/-- The composition of the `min` and `max` stages of the clamp is 1-Lipschitz. -/
theorem satClamp_lipschitz_aux (M a b : ℝ) :
    |min M a - min M b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max M a M b
  simpa using h

/-- Saturation is 1-Lipschitz: clamping never amplifies a perturbation. -/
theorem satClamp_lipschitz (M a b : ℝ) :
    |satClamp M a - satClamp M b| ≤ |a - b| := by
  have h1 : |satClamp M a - satClamp M b| ≤ max |(-M) - (-M)| |min M a - min M b| :=
    abs_max_sub_max_le_max (-M) (min M a) (-M) (min M b)
  have h2 : max |(-M) - (-M)| |min M a - min M b| = |min M a - min M b| := by simp
  have h3 : |min M a - min M b| ≤ |a - b| := satClamp_lipschitz_aux M a b
  linarith

/-- The distance between the clamp and the identity is exactly the amount by
which `x` exceeds the representable range `[-M, M]`. -/
theorem satClamp_overflow_penalty (M x : ℝ) (hM : 0 ≤ M) :
    |satClamp M x - x| = max 0 (|x| - M) := by
  rcases le_or_gt (|x|) M with hin | hout
  · have hlo : -M ≤ x := by
      have h := neg_abs_le x
      linarith
    have hhi : x ≤ M := by
      have h := le_abs_self x
      linarith
    rw [satClamp_eq_self M x hlo hhi, sub_self, abs_zero]
    rw [max_eq_left (by linarith)]
  · have hpen : 0 < |x| - M := by linarith
    rw [max_eq_right (le_of_lt hpen)]
    rcases lt_or_ge x (-M) with hx | hx
    · -- `x < -M`, so the clamp is `-M` and the penalty is `-M - x`
      have hx0 : x < 0 := by linarith
      have hneg : -M - x = |x| - M := by
        rw [abs_of_neg hx0]
        ring
      have hpos : 0 < -M - x := by linarith
      have hclamp : satClamp M x = -M := by
        unfold satClamp
        rw [min_eq_right (by linarith), max_eq_left (le_of_lt hx)]
      rw [hclamp, abs_of_pos hpos, hneg]
    · -- `-M ≤ x` and `M < |x|`, hence `M < x`, so the clamp is `M`
      have hxM : M < x := by
        rcases le_or_gt x M with hle | hlt
        · have h1 : |x| ≤ M := abs_le.2 ⟨by linarith, hle⟩
          linarith
        · exact hlt
      have hclamp : satClamp M x = M := by
        unfold satClamp
        rw [min_eq_left (le_of_lt hxM)]
        exact max_eq_right (by linarith)
      rw [hclamp, abs_of_neg (by linarith), abs_of_pos (by linarith)]
      ring

/-! ### Beats, states and datapath transitions -/

/-- One accumulator beat: handshake lines, the addend, and the rounding
perturbation actually produced by the datapath on this beat. -/
structure SatBeat where
  /-- Upstream valid line. -/
  valid : Bool
  /-- Downstream ready line. -/
  ready : Bool
  /-- The addend presented on this beat. -/
  x : ℝ
  /-- The rounding perturbation added by the datapath on this beat. -/
  r : ℝ

/-- The handshake fires when both `valid` and `ready` are high. -/
def satBeatFire (b : SatBeat) : Bool := SilicaMine.Protocol.fire b.valid b.ready

@[simp]
theorem satBeatFire_mk (v rd : Bool) (a e : ℝ) :
    satBeatFire ⟨v, rd, a, e⟩ = SilicaMine.Protocol.fire v rd := rfl

/-- Accumulator state. -/
structure SatAccState where
  /-- The accumulated value. -/
  acc : ℝ

/-- Exact reference step: add the beat value on firing beats. -/
def exactAccStep (s : SatAccState) (b : SatBeat) : SatAccState :=
  if satBeatFire b then ⟨s.acc + b.x⟩ else s

/-- Unclamped hardware step: add the beat value plus its rounding perturbation. -/
def rawAccStep (s : SatAccState) (b : SatBeat) : SatAccState :=
  if satBeatFire b then ⟨s.acc + b.x + b.r⟩ else s

/-- Saturating hardware step: add the rounded value, then clamp to `[-M, M]`. -/
def satAccStep (M : ℝ) (s : SatAccState) (b : SatBeat) : SatAccState :=
  if satBeatFire b then ⟨satClamp M (s.acc + b.x + b.r)⟩ else s

/-- Exact reference accumulator. -/
def exactAccCircuit : SeqCircuit SatAccState SatBeat ℝ where
  init := ⟨0⟩
  next := exactAccStep
  out := fun s => s.acc

/-- Unclamped hardware accumulator, used to characterise the unclamped
trajectory. -/
def rawAccCircuit : SeqCircuit SatAccState SatBeat ℝ where
  init := ⟨0⟩
  next := rawAccStep
  out := fun s => s.acc

/-- Saturating hardware accumulator. -/
def satAccCircuit (M : ℝ) : SeqCircuit SatAccState SatBeat ℝ where
  init := ⟨0⟩
  next := satAccStep M
  out := fun s => s.acc

/-- Accumulated value of the saturating datapath after `t` cycles. -/
def satAccRun (M : ℝ) (inp : Nat → SatBeat) (t : Nat) : ℝ :=
  ((satAccCircuit M).run inp t).acc

/-- Accumulated value of the exact datapath after `t` cycles. -/
def exactAccRun (inp : Nat → SatBeat) (t : Nat) : ℝ :=
  ((exactAccCircuit).run inp t).acc

/-- Accumulated value of the unclamped datapath after `t` cycles. -/
def rawAccRun (inp : Nat → SatBeat) (t : Nat) : ℝ :=
  ((rawAccCircuit).run inp t).acc

/-- Number of firing (non-stalled) cycles among the first `t` cycles. -/
def activeFires (inp : Nat → SatBeat) (t : Nat) : ℝ :=
  ∑ k ∈ Finset.range t, (if satBeatFire (inp k) then (1 : ℝ) else 0)

/-- Total saturation penalty paid by the hardware over the first `t` cycles:
one overflow penalty per firing cycle, measured on the clamp input actually
produced by the hardware. -/
def overflowPenalty (M : ℝ) (inp : Nat → SatBeat) (t : Nat) : ℝ :=
  ∑ k ∈ Finset.range t,
    (if satBeatFire (inp k) then
      max 0 (|satAccRun M inp k + (inp k).x + (inp k).r| - M)
    else 0)

/-! ### Trajectory and counting lemmas -/

@[simp]
theorem satAccRun_zero (M : ℝ) (inp : Nat → SatBeat) : satAccRun M inp 0 = 0 := rfl

@[simp]
theorem exactAccRun_zero (inp : Nat → SatBeat) : exactAccRun inp 0 = 0 := rfl

@[simp]
theorem rawAccRun_zero (inp : Nat → SatBeat) : rawAccRun inp 0 = 0 := rfl

theorem satAccRun_succ (M : ℝ) (inp : Nat → SatBeat) (t : Nat) :
    satAccRun M inp (t + 1) =
      (if satBeatFire (inp t) then
        satClamp M (satAccRun M inp t + (inp t).x + (inp t).r)
      else satAccRun M inp t) := by
  by_cases h : satBeatFire (inp t) <;>
    simp [satAccRun, satAccCircuit, satAccStep, SeqCircuit.run_succ, h]

theorem exactAccRun_succ (inp : Nat → SatBeat) (t : Nat) :
    exactAccRun inp (t + 1) =
      (if satBeatFire (inp t) then exactAccRun inp t + (inp t).x
      else exactAccRun inp t) := by
  by_cases h : satBeatFire (inp t) <;>
    simp [exactAccRun, exactAccCircuit, exactAccStep, SeqCircuit.run_succ, h]

theorem rawAccRun_succ (inp : Nat → SatBeat) (t : Nat) :
    rawAccRun inp (t + 1) =
      (if satBeatFire (inp t) then rawAccRun inp t + (inp t).x + (inp t).r
      else rawAccRun inp t) := by
  by_cases h : satBeatFire (inp t) <;>
    simp [rawAccRun, rawAccCircuit, rawAccStep, SeqCircuit.run_succ, h]

@[simp]
theorem activeFires_zero (inp : Nat → SatBeat) : activeFires inp 0 = 0 := by
  simp [activeFires]

@[simp]
theorem overflowPenalty_zero (M : ℝ) (inp : Nat → SatBeat) :
    overflowPenalty M inp 0 = 0 := by
  simp [overflowPenalty]

@[simp]
theorem activeFires_succ (inp : Nat → SatBeat) (t : Nat) :
    activeFires inp (t + 1) =
      activeFires inp t + (if satBeatFire (inp t) then (1 : ℝ) else 0) := by
  unfold activeFires
  rw [Finset.sum_range_succ]

@[simp]
theorem overflowPenalty_succ (M : ℝ) (inp : Nat → SatBeat) (t : Nat) :
    overflowPenalty M inp (t + 1) = overflowPenalty M inp t +
      (if satBeatFire (inp t) then
        max 0 (|satAccRun M inp t + (inp t).x + (inp t).r| - M)
      else 0) := by
  unfold overflowPenalty
  rw [Finset.sum_range_succ]

/-! ### Stall invariance -/

/-- A stalled beat (`valid && ready = false`) leaves every datapath unchanged. -/
theorem satAcc_stall_invariance (M : ℝ) (s : SatAccState) (b : SatBeat)
    (hstall : satBeatFire b = false) :
    exactAccStep s b = s ∧ rawAccStep s b = s ∧ satAccStep M s b = s := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [exactAccStep, rawAccStep, satAccStep, hstall]

/-- A stalled cycle leaves the whole trajectory unchanged. -/
theorem satAcc_run_stall (M : ℝ) (inp : Nat → SatBeat) (t : Nat)
    (hstall : satBeatFire (inp t) = false) :
    satAccRun M inp (t + 1) = satAccRun M inp t ∧
      exactAccRun inp (t + 1) = exactAccRun inp t := by
  rw [satAccRun_succ, exactAccRun_succ, hstall]
  simp

/-! ### The unclamped trajectory is bounded -/

/-- Without saturation the hardware accumulator is bounded by the number of
cycles times the per-cycle magnitude `B + ε_r`. -/
theorem rawAccRun_abs_le (B ε_r : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε_r)
    (inp : Nat → SatBeat) (hx : ∀ k, |(inp k).x| ≤ B)
    (hr : ∀ k, |(inp k).r| ≤ ε_r) (t : Nat) :
    |rawAccRun inp t| ≤ (t : ℝ) * (B + ε_r) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [rawAccRun_succ]
      by_cases h : satBeatFire (inp t)
      · rw [ite_eq_left h]
        have h1 : |rawAccRun inp t + (inp t).x + (inp t).r| ≤
            |rawAccRun inp t| + |(inp t).x| + |(inp t).r| := by
          calc |rawAccRun inp t + (inp t).x + (inp t).r|
              ≤ |rawAccRun inp t + (inp t).x| + |(inp t).r| := abs_add_le _ _
            _ ≤ (|rawAccRun inp t| + |(inp t).x|) + |(inp t).r| := by
                linarith [abs_add_le (rawAccRun inp t) ((inp t).x)]
        have h2 : |rawAccRun inp t| + |(inp t).x| + |(inp t).r| ≤
            (t : ℝ) * (B + ε_r) + B + ε_r := by
          linarith [hx t, hr t]
        have h3 : (t : ℝ) * (B + ε_r) + B + ε_r = ((t + 1 : Nat) : ℝ) * (B + ε_r) := by
          push_cast
          ring
        linarith
      · rw [ite_eq_right h]
        have h3 : ((t + 1 : Nat) : ℝ) * (B + ε_r) = (t : ℝ) * (B + ε_r) + (B + ε_r) := by
          push_cast
          ring
        have h4 : 0 ≤ (B + ε_r) := by linarith
        linarith

/-! ### Saturation never fires when the range is large enough -/

/-- The count of firing cycles is nonnegative. -/
theorem activeFires_nonneg (inp : Nat → SatBeat) (t : Nat) : 0 ≤ activeFires inp t := by
  unfold activeFires
  apply Finset.sum_nonneg
  intro k _
  by_cases h : satBeatFire (inp k) <;> simp [h]

/-- The count of firing cycles is monotone in the number of observed cycles. -/
theorem activeFires_mono (inp : Nat → SatBeat) {k t : Nat} (h : k ≤ t) :
    activeFires inp k ≤ activeFires inp t := by
  unfold activeFires
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 h)
  intro x _ _
  by_cases hx : satBeatFire (inp x) <;> simp [hx]

/-- Sharper bound on the unclamped trajectory: it is bounded by the number of
firing cycles (not the number of cycles) times the per-cycle magnitude. -/
theorem rawAccRun_abs_le_fires (B ε_r : ℝ) (hB : 0 ≤ B) (hε : 0 ≤ ε_r)
    (inp : Nat → SatBeat) (hx : ∀ k, |(inp k).x| ≤ B)
    (hr : ∀ k, |(inp k).r| ≤ ε_r) (t : Nat) :
    |rawAccRun inp t| ≤ activeFires inp t * (B + ε_r) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [rawAccRun_succ, activeFires_succ]
      by_cases h : satBeatFire (inp t)
      · rw [ite_eq_left h, ite_eq_left h]
        have h1 : |rawAccRun inp t + (inp t).x + (inp t).r| ≤
            |rawAccRun inp t| + |(inp t).x| + |(inp t).r| := by
          calc |rawAccRun inp t + (inp t).x + (inp t).r|
              ≤ |rawAccRun inp t + (inp t).x| + |(inp t).r| := abs_add_le _ _
            _ ≤ (|rawAccRun inp t| + |(inp t).x|) + |(inp t).r| := by
                linarith [abs_add_le (rawAccRun inp t) ((inp t).x)]
        have h2 : |rawAccRun inp t| + |(inp t).x| + |(inp t).r| ≤
            activeFires inp t * (B + ε_r) + B + ε_r := by
          linarith [hx t, hr t]
        have h3 : activeFires inp t * (B + ε_r) + B + ε_r =
            (activeFires inp t + 1) * (B + ε_r) := by ring
        linarith
      · rw [ite_eq_right h, ite_eq_right h]
        have h4 : 0 ≤ (B + ε_r) := by linarith
        linarith

/-- If `activeFires * (B + ε_r) ≤ M` and every addend is at most `B` in
magnitude while every rounding perturbation is at most `ε_r`, then the
saturation clamp is inactive during the first `t` cycles: the saturating
hardware trajectory coincides with the unclamped one. -/
theorem satAcc_no_overflow (M B ε_r : ℝ) (_hM : 0 ≤ M) (hB : 0 ≤ B)
    (hε : 0 ≤ ε_r) (inp : Nat → SatBeat) (t : Nat)
    (hx : ∀ k, |(inp k).x| ≤ B) (hr : ∀ k, |(inp k).r| ≤ ε_r)
    (hbound : activeFires inp t * (B + ε_r) ≤ M) :
    ∀ k ≤ t, (satAccCircuit M).run inp k = (rawAccCircuit).run inp k := by
  have hstep : ∀ k, k ≤ t →
      (satAccCircuit M).run inp k = (rawAccCircuit).run inp k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hk' : k ≤ t := Nat.le_of_succ_le hk
        rw [show (satAccCircuit M).run inp (k + 1) =
              satAccStep M ((satAccCircuit M).run inp k) (inp k) from rfl,
            show (rawAccCircuit).run inp (k + 1) =
              rawAccStep ((rawAccCircuit).run inp k) (inp k) from rfl, ih hk']
        by_cases h : satBeatFire (inp k)
        · have hb := rawAccRun_abs_le_fires B ε_r hB hε inp hx hr (k + 1)
          have hkb : activeFires inp (k + 1) * (B + ε_r) ≤ M := by
            have hmono : activeFires inp (k + 1) ≤ activeFires inp t := activeFires_mono inp hk
            calc activeFires inp (k + 1) * (B + ε_r)
                ≤ activeFires inp t * (B + ε_r) :=
                  mul_le_mul_of_nonneg_right hmono (by linarith)
              _ ≤ M := hbound
          have hrun : rawAccRun inp (k + 1) =
              ((rawAccCircuit).run inp k).acc + (inp k).x + (inp k).r := by
            rw [rawAccRun_succ, ite_eq_left h]
            rfl
          have hu : |((rawAccCircuit).run inp k).acc + (inp k).x + (inp k).r| ≤ M := by
            rw [← hrun]
            linarith
          simp only [satAccStep, rawAccStep, h, ite_true, SatAccState.mk.injEq]
          exact satClamp_eq_self M _ (abs_le.1 hu).1 (abs_le.1 hu).2
        · simp [satAccStep, rawAccStep, h]
  exact hstep

/-! ### The arbitrary-cycle error bound -/

/-- One-step error propagation at the level of reals: the new error is at most
the old error plus the rounding perturbation plus the saturation penalty of the
current clamp input. -/
theorem satAcc_error_step (M ε_r a e x r : ℝ) (hM : 0 ≤ M) (hr : |r| ≤ ε_r) :
    |satClamp M (a + x + r) - (e + x)| ≤
      |a - e| + ε_r + max 0 (|a + x + r| - M) := by
  have hpen := satClamp_overflow_penalty M (a + x + r) hM
  have hdec : satClamp M (a + x + r) - (e + x) =
      (satClamp M (a + x + r) - (a + x + r)) + ((a - e) + r) := by ring
  rw [hdec]
  have htri : |(satClamp M (a + x + r) - (a + x + r)) + ((a - e) + r)| ≤
      |satClamp M (a + x + r) - (a + x + r)| + |(a - e) + r| := abs_add_le _ _
  have htri2 : |(a - e) + r| ≤ |a - e| + |r| := abs_add_le _ _
  linarith

/-- **Arbitrary-cycle error bound for the saturating accumulator.**

After `t` cycles the saturating datapath differs from the exact reference by at
most one rounding bound `ε_r` per firing cycle plus the accumulated saturation
penalty.  Stalled cycles contribute to neither term. -/
theorem satAcc_error_bound (M ε_r : ℝ) (hM : 0 ≤ M)
    (inp : Nat → SatBeat) (hr : ∀ k, |(inp k).r| ≤ ε_r) (t : Nat) :
    |satAccRun M inp t - exactAccRun inp t| ≤
      activeFires inp t * ε_r + overflowPenalty M inp t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [satAccRun_succ, exactAccRun_succ, activeFires_succ, overflowPenalty_succ]
      by_cases h : satBeatFire (inp t) = true
      · simp [h]
        have hstep := satAcc_error_step M ε_r (satAccRun M inp t) (exactAccRun inp t)
          (inp t).x (inp t).r hM (hr t)
        linarith
      · have hf : satBeatFire (inp t) = false := by simpa using h
        simp [hf]
        linarith

/-! ### Tightness of the error bound -/

/-- One firing beat with addend `0` and rounding perturbation `1 / 2`. -/
def tightAccInp : Nat → SatBeat := fun k =>
  if k = 0 then ⟨true, true, 0, 1 / 2⟩ else ⟨false, false, 0, 0⟩

/-- The error bound is attained with equality: a single firing beat whose
rounding perturbation is exactly `ε_r` yields error exactly `ε_r` while no
saturation penalty is paid. -/
theorem satAcc_error_tight :
    ∃ (M ε_r : ℝ) (inp : Nat → SatBeat) (t : Nat),
      0 ≤ M ∧ 0 ≤ ε_r ∧ (∀ k, |(inp k).r| ≤ ε_r) ∧
        |satAccRun M inp t - exactAccRun inp t|
          = activeFires inp t * ε_r + overflowPenalty M inp t := by
  refine ⟨1, 1 / 2, tightAccInp, 1, by norm_num, by norm_num, ?_, ?_⟩
  · intro k
    by_cases hk : k = 0 <;> simp [tightAccInp, hk]
  · have hsat : satAccRun 1 tightAccInp 1 = 1 / 2 := by
      simp [satAccRun, satAccCircuit, satAccStep, SeqCircuit.run_succ, tightAccInp,
        satBeatFire, SilicaMine.Protocol.fire, satClamp]
      norm_num
    have hex : exactAccRun tightAccInp 1 = 0 := by
      simp [exactAccRun, exactAccCircuit, exactAccStep, SeqCircuit.run_succ, tightAccInp,
        satBeatFire, SilicaMine.Protocol.fire]
    have hfire : activeFires tightAccInp 1 = 1 := by
      unfold activeFires
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      simp [tightAccInp, satBeatFire, SilicaMine.Protocol.fire]
    have hpen : overflowPenalty 1 tightAccInp 1 = 0 := by
      unfold overflowPenalty
      rw [Finset.sum_range_succ, Finset.sum_range_zero]
      simp [tightAccInp, satBeatFire, SilicaMine.Protocol.fire, satAccRun, satAccCircuit]
      norm_num
    rw [hsat, hex, hfire, hpen]
    norm_num

/-! ### Stochastic rounding: fractional parts and the two-point model -/

/-- Fractional part of a real number: `x - ⌊x⌋`. -/
def frac (x : ℝ) : ℝ := x - ((Int.floor x : ℤ) : ℝ)

/-- The fractional part is nonnegative. -/
theorem frac_nonneg (x : ℝ) : 0 ≤ frac x := by
  unfold frac
  linarith [Int.floor_le x]

/-- The fractional part is strictly smaller than one. -/
theorem frac_lt_one (x : ℝ) : frac x < 1 := by
  unfold frac
  linarith [Int.lt_floor_add_one x]

/-- Stochastic rounding in direction `u`: up to `⌊x⌋ + 1` when `u = true`,
down to `⌊x⌋` when `u = false`. -/
def stochasticRound (u : Bool) (x : ℝ) : ℝ :=
  if u then ((Int.floor x : ℤ) : ℝ) + 1 else ((Int.floor x : ℤ) : ℝ)

/-- Expectation of a `Bool`-indexed statistic under a Bernoulli draw with
success probability `p`. -/
def bernoulliExpect (p : ℝ) (f : Bool → ℝ) : ℝ :=
  p * f true + (1 - p) * f false

/-- Variance of a `Bool`-indexed statistic under a Bernoulli draw with success
probability `p`. -/
def bernoulliVariance (p : ℝ) (f : Bool → ℝ) : ℝ :=
  bernoulliExpect p (fun u => (f u - bernoulliExpect p f) ^ 2)

/-- Stochastic rounding is unbiased: its expectation is the exact value. -/
theorem stochastic_round_unbiased (x : ℝ) :
    bernoulliExpect (frac x) (fun u => stochasticRound u x) = x := by
  have ht : stochasticRound true x = ((Int.floor x : ℤ) : ℝ) + 1 := rfl
  have hf : stochasticRound false x = ((Int.floor x : ℤ) : ℝ) := rfl
  simp only [bernoulliExpect, ht, hf, frac]
  ring

/-- The variance of a stochastic rounding is `frac x * (1 - frac x)`, i.e. the
Bernoulli variance of the up/down decision. -/
theorem stochastic_round_variance_eq (x : ℝ) :
    bernoulliVariance (frac x) (fun u => stochasticRound u x) = frac x * (1 - frac x) := by
  have hmean := stochastic_round_unbiased x
  have ht : stochasticRound true x = ((Int.floor x : ℤ) : ℝ) + 1 := rfl
  have hf : stochasticRound false x = ((Int.floor x : ℤ) : ℝ) := rfl
  unfold bernoulliVariance
  rw [hmean]
  simp only [bernoulliExpect, ht, hf, frac]
  ring

/-- The variance of a stochastic rounding is at most `1 / 4`. -/
theorem stochastic_round_variance_bound (x : ℝ) :
    bernoulliVariance (frac x) (fun u => stochasticRound u x) ≤ 1 / 4 := by
  rw [stochastic_round_variance_eq]
  nlinarith [sq_nonneg (frac x - 1 / 2)]

/-! ### Independent draws and the sum of `N` stochastic roundings -/

/-- Iterated two-point expectation over `N` independent binary draws, where the
`i`-th draw takes value `true` with weight `w i`.  This is the joint
expectation over the product of `N` Bernoulli measures. -/
noncomputable def piExpect : (N : Nat) → (Fin N → ℝ) → ((Fin N → Bool) → ℝ) → ℝ
  | 0, _, f => f (fun i => Fin.elim0 i)
  | N + 1, w, f =>
      w 0 * piExpect N (fun i => w i.succ) (fun u => f (Fin.cons (α := fun _ => Bool) true u)) +
        (1 - w 0) * piExpect N (fun i => w i.succ) (fun u => f (Fin.cons (α := fun _ => Bool) false u))

/-- The iterated expectation only depends on the pointwise values of its
statistic. -/
theorem piExpect_congr : ∀ (N : Nat) (w : Fin N → ℝ) (f g : (Fin N → Bool) → ℝ),
    (∀ u, f u = g u) → piExpect N w f = piExpect N w g
  | 0, _, _, _, h => h _
  | N + 1, w, f, g, h => by
      simp only [piExpect]
      rw [piExpect_congr N (fun i => w i.succ) _ _
          (fun u : Fin N → Bool => h (Fin.cons (α := fun _ => Bool) true u)),
        piExpect_congr N (fun i => w i.succ) _ _
          (fun u : Fin N → Bool => h (Fin.cons (α := fun _ => Bool) false u))]

/-- The iterated expectation commutes with adding a constant. -/
theorem piExpect_shift : ∀ (N : Nat) (w : Fin N → ℝ) (c : ℝ) (F : (Fin N → Bool) → ℝ),
    piExpect N w (fun u => c + F u) = c + piExpect N w F
  | 0, _, c, _ => by simp [piExpect]
  | N + 1, w, c, F => by
      simp only [piExpect]
      rw [piExpect_shift N (fun i => w i.succ) c (fun u => F (Fin.cons (α := fun _ => Bool) true u)),
        piExpect_shift N (fun i => w i.succ) c (fun u => F (Fin.cons (α := fun _ => Bool) false u))]
      ring

/-- Peeling off the first draw: the iterated expectation of a statistic that is
a function of the first bit plus a statistic of the remaining bits factorises. -/
theorem piExpect_head (N : Nat) (w : Fin (N + 1) → ℝ) (h : Bool → ℝ)
    (F : (Fin N → Bool) → ℝ) :
    piExpect (N + 1) w (fun u => h (u 0) + F (fun i => u i.succ)) =
      bernoulliExpect (w 0) h + piExpect N (fun i => w i.succ) F := by
  simp only [piExpect]
  have e1 : (fun u : Fin N → Bool =>
      h ((Fin.cons (α := fun _ => Bool) true u) 0) + F (fun i => (Fin.cons (α := fun _ => Bool) true u) (Fin.succ i))) = fun u => h true + F u := by
    funext u
    simp
  have e2 : (fun u : Fin N → Bool =>
      h ((Fin.cons (α := fun _ => Bool) false u) 0) + F (fun i => (Fin.cons (α := fun _ => Bool) false u) (Fin.succ i))) = fun u => h false + F u := by
    funext u
    simp
  rw [e1, e2, piExpect_shift, piExpect_shift]
  simp [bernoulliExpect]
  ring

/-- Linearity of the iterated expectation over a sum of per-coordinate
statistics. -/
theorem piExpect_sum_eval : ∀ (N : Nat) (w : Fin N → ℝ) (g : Fin N → Bool → ℝ),
    piExpect N w (fun u => ∑ i : Fin N, g i (u i))
      = ∑ i : Fin N, bernoulliExpect (w i) (g i)
  | 0, _, _ => by simp [piExpect]
  | N + 1, w, g => by
      have hcongr : piExpect (N + 1) w (fun u => ∑ i : Fin (N + 1), g i (u i))
          = piExpect (N + 1) w
              (fun u => g 0 (u 0) + ∑ i : Fin N, g i.succ (u i.succ)) := by
        apply piExpect_congr
        intro u
        rw [Fin.sum_univ_succ]
      rw [hcongr]
      rw [show (fun u : Fin (N + 1) → Bool => g 0 (u 0) + ∑ i : Fin N, g i.succ (u i.succ))
            = (fun u => g 0 (u 0) +
                (fun v : Fin N → Bool => ∑ i : Fin N, g i.succ (v i)) (fun i => u i.succ))
            from rfl]
      rw [piExpect_head N w (g 0) (fun v => ∑ i : Fin N, g i.succ (v i))]
      rw [piExpect_sum_eval N (fun i => w i.succ) (fun i => g i.succ)]
      rw [Fin.sum_univ_succ]

/-- **The sum of `N` independent stochastic roundings is unbiased**: its
expected value is the exact sum. -/
theorem stochastic_round_sum_unbiased {N : Nat} (x : Fin N → ℝ) :
    piExpect N (fun i => frac (x i))
        (fun u => ∑ i : Fin N, stochasticRound (u i) (x i)) = ∑ i : Fin N, x i := by
  have h := piExpect_sum_eval N (fun i => frac (x i)) (fun i b => stochasticRound b (x i))
  have h' : (∑ i : Fin N, bernoulliExpect (frac (x i)) (fun b => stochasticRound b (x i)))
      = ∑ i : Fin N, x i :=
    Finset.sum_congr rfl (fun i _ => stochastic_round_unbiased (x i))
  simpa using h.trans h'

end

end SilicaMine.Approx
