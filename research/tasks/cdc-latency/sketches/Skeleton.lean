import SilicaMine.Protocol.CdcFifo

/-!
# G2 skeleton: frozen signatures for `cdc-latency`

All forbidden bodies are `by
  exact ...` holes replaced by `sorry` markers only in this isolated sketch;
this file is *not* part of the production build (`SilicaMine/`) and is
typechecked with `lake env lean`, not `lake build`.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol

variable {α : Type}

/-- Every `P` consecutive global steps contain at least one reader tick. -/
def ReaderGap (sched : Nat → Clock) (P : Nat) : Prop :=
  ∀ s, ∃ t', s ≤ t' ∧ t' < s + P ∧ sched t' = Clock.reader

/-- Number of accepted-but-unread values. -/
def occupancy (s : CdcState α) : Nat := s.pushed.length - s.pops.length

/-- The write accepted at step `t` (item `k`) is emitted by the state after
`t + Δ + 1` steps. -/
def DelayLe (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k Δ : Nat) : Prop :=
  k + 1 ≤ (cdcRun depth sched inp (t + Δ + 1)).pops.length

/-- Least delay. -/
noncomputable def delay (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k : Nat) (h : ∃ Δ, DelayLe depth sched inp t k Δ) : Nat :=
  Nat.find h

/-- `k` writer ticks then one reader tick, period `k+1`. -/
def blockSched (k : Nat) : Nat → Clock :=
  fun t => if t % (k + 1) = k then Clock.reader else Clock.writer

theorem cdc_delay_bound (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth) :
    DelayLe depth sched inp t k (depth * P - 1) := by
  sorry

theorem service_within_window (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hP : 1 ≤ P) (hgap : ReaderGap sched P) (t : Nat)
    (hne : (cdcRun depth sched inp t).pops.length <
      (cdcRun depth sched inp t).pushed.length) :
    (cdcRun depth sched inp t).pops.length + 1 ≤
      (cdcRun depth sched inp (t + P)).pops.length := by
  sorry

/-- Amended at G3: `hd : 1 ≤ depth` is necessary (at `depth = 0` nothing is
ever accepted, so the conclusion is false); see `contract.json`
`amendments`. -/
theorem first_pop_within (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k) :
    (cdcRun depth sched inp t).pops.length + 1 ≤
      (cdcRun depth sched inp (t + P)).pops.length := by
  sorry

/-- Amended at G3: `hd : 1 ≤ depth` is necessary, same reason. -/
theorem pops_advance_while_pending (depth P : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (hd : 1 ≤ depth) (hP : 2 ≤ P) (hgap : ReaderGap sched P)
    (t k : Nat) (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k) (j : Nat)
    (hj : j ≤ k + 1 - (cdcRun depth sched inp t).pops.length) :
    (cdcRun depth sched inp t).pops.length + j ≤
      (cdcRun depth sched inp (t + j * P)).pops.length := by
  sorry

theorem cdc_delay_attained_d1_p2 :
    ∃ (sched : Nat → Clock) (inp : Nat → Unit),
      ReaderGap sched 2 ∧ sched 0 = Clock.writer ∧
      (cdcRun 1 sched inp 0).pushed.length = 0 ∧
      occupancy (cdcRun 1 sched inp 0) < 1 ∧
      DelayLe 1 sched inp 0 0 1 ∧ ¬ DelayLe 1 sched inp 0 0 0 := by
  sorry

theorem cdc_delay_attained_d2_p3 :
    ∃ (sched : Nat → Clock) (inp : Nat → Unit),
      ReaderGap sched 3 ∧ sched 3 = Clock.writer ∧
      (cdcRun 2 sched inp 3).pushed.length = 2 ∧
      occupancy (cdcRun 2 sched inp 3) < 2 ∧
      DelayLe 2 sched inp 3 2 5 ∧ ¬ DelayLe 2 sched inp 3 2 4 := by
  sorry

theorem cdc_delay_P2 (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (hd : 1 ≤ depth) (hgap : ReaderGap sched 2) (t k : Nat)
    (hsched : sched t = Clock.writer)
    (hpushed : (cdcRun depth sched inp t).pushed.length = k)
    (hroom : occupancy (cdcRun depth sched inp t) < depth) :
    DelayLe depth sched inp t k 1 := by
  sorry

theorem cdc_delay_unbounded (depth : Nat) (hd : 1 ≤ depth) (B : Nat) :
    ∃ (sched : Nat → Clock) (inp : Nat → Unit),
      ReaderGap sched (B + 2) ∧ sched 0 = Clock.writer ∧
      (cdcRun depth sched inp 0).pushed.length = 0 ∧
      ¬ DelayLe depth sched inp 0 0 B := by
  sorry

theorem cdc_depth_sizing (depth : Nat) (sched : Nat → Clock)
    (inp : Nat → α) (W t : Nat)
    (hW : W ≤ (cdcRun depth sched inp t).pushed.length) :
    W ≤ depth + rTime sched t := by
  sorry

theorem delay_eq_natFind (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k Δ : Nat) (h : DelayLe depth sched inp t k Δ) :
    delay depth sched inp t k ⟨Δ, h⟩ ≤ Δ := by
  sorry

end SilicaMine.Protocol
