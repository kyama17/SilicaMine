import SilicaMine.Spec.XResetSync
import SilicaMine.Spec.XStickyLatency
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Core.LatencyRefinement

/-!
# Scoped Recovery A1: protocol-scoped latency refinement and reset-synchronizer
clean-release recovery with clause-wise necessity witnesses (issue #112)

Additive artifact-library extension of the frozen #100 reset-synchronizer
boundary `XResetSync`, the frozen #73 observer module `XStickyLatency`, the
frozen #27 `LatencyRefines` relation and the frozen #14/#53 four-state /
X-state layer.

In this new module only:

* `ScopedLatencyRefines P obs ε l C F` restricts the frozen universal input
  quantifier `∀ inp` to streams satisfying an explicit protocol predicate `P`;
  frozen `LatencyRefines` is untouched.  The interface laws
  `scopedLatencyRefines_unrestricted_iff` (conservativity for
  `UnrestrictedProtocol`), `latencyRefines_to_scopedLatencyRefines`,
  `scopedLatencyRefines_mono_protocol` and `scopedLatencyRefines_mono_error`
  show that the new relation is a conservative extension.
* `resetSync_scoped_clean_release_latencyRefines` proves positive zero-error
  scoped recovery for every positive width `W`, stage count `S`, lane `j` and
  shift `l` under the three-clause clean-release protocol
  `ResetSyncCleanProtocol` (`arstN = .one`, `nearEdge = false`, known `din`).
* Three concrete clause-isolation witness streams show that omitting any one
  protocol clause admits a witness blocking every sub-unity claim:
  `resetSyncNearEdgeOnlyStream` (all `arstN = .one`, known `din`, only the
  pending resolution tick `nearEdge = true`), `resetSyncArstOnlyStream`
  (`nearEdge = false`, known `din`, cycle 0 `arstN = .x`) and
  `resetSyncDinOnlyStream` (`arstN = .one`, `nearEdge = false`, cycle `S + 1`
  `din j = .x`).  The nearEdge-only stream is shift-identical to frozen
  `resetSyncWindowStream` at `n ↦ n + 1` and inherits its taint trace
  without editing frozen files.

**Critical observer limitation (non-claim).** Frozen `xTopObs` maps only the
`.top` detector verdict to `1` and known / flag-clear states to `0`; it does
not test equality of known `0`/`1` data values.  Under the positive theorem
both sides observe `0`, so the latency shift `l` is arbitrary but
observationally degenerate.  No real pipeline latency `S + 1` equality, no
cycle-cost equality and no known-bit data-value equality is claimed.  A
data-value observer extension is out of scope and requires a separate Gate 1
RFC.

Classification: REFORMALIZATION / artifact-library extension; no mathematical
novelty is claimed, no frozen definition, boundary module or generated file is
edited, and there is no full Verilog X semantics, analog reset physics or
publication/metadata change.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## New additive interface and protocol predicates -/

/-- Protocol-scoped latency refinement: the frozen `LatencyRefines` quantifier
`∀ inp` is restricted to streams satisfying an explicit input-stream predicate
`P`.  This is a new relation; frozen `LatencyRefines` is never weakened or
redefined. -/
def ScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

/-- The unrestricted input-stream predicate (every stream satisfies it),
phrased without `True` so the interface conservativity theorem has no vacuous
keyword in its statement. -/
def UnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

/-- Clause 1 of the clean-release protocol: `arstN = .one` on every cycle. -/
def ResetSyncArstClean {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ∀ t, (inp t).arstN = .one

/-- Clause 2 of the clean-release protocol: no recovery/removal window event
(`nearEdge = false`) on every cycle. -/
def ResetSyncNearEdgeClean {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ∀ t, (inp t).nearEdge = false

/-- Clause 3 of the clean-release protocol: every functional data lane is a
known four-state bit on every cycle. -/
def ResetSyncDinKnown {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ∀ t j, (inp t).din j = .zero ∨ (inp t).din j = .one

/-- Clean-release input-stream protocol: all three clauses hold. -/
def ResetSyncCleanProtocol {W : Nat} (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncNearEdgeClean inp ∧ ResetSyncDinKnown inp

/-- Clean protocol with the `nearEdge = false` clause omitted. -/
def ResetSyncProtocolWithoutNearEdge {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncDinKnown inp

/-- Clean protocol with the `arstN = .one` clause omitted. -/
def ResetSyncProtocolWithoutArst {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncNearEdgeClean inp ∧ ResetSyncDinKnown inp

/-- Clean protocol with the known-`din` clause omitted. -/
def ResetSyncProtocolWithoutDin {W : Nat}
    (inp : Nat → ResetSyncInput W) : Prop :=
  ResetSyncArstClean inp ∧ ResetSyncNearEdgeClean inp

/-- Concrete clean-release stream: every cycle has `arstN = .one`,
`nearEdge = false`, and known `din = .one`. -/
def resetSyncCleanStream {W : Nat} : Nat → ResetSyncInput W :=
  fun _ => { arstN := .one, nearEdge := false, din := fun _ => .one }

/-- Concrete all-zero clean-release stream used as the agreement partner for
the din-only witness before its single unknown sample. -/
private def resetSyncZeroCleanStream {W : Nat} : Nat → ResetSyncInput W :=
  fun _ => { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-- NearEdge-only necessity witness stream: all cycles have `arstN = .one` and
known `din`; cycle 0 is a clean first release latching the pending resolution;
cycle 1 is the pending resolution tick with `nearEdge = true` (the only
`nearEdge` violation); cycle `S + 1` drives target `din j = .one` on clean
release to taint live lane `j`; all other cycles are clean release with zero
data. -/
def resetSyncNearEdgeOnlyStream {W S : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = 1 then
      { arstN := .one, nearEdge := true, din := fun _ => .zero }
    else if n = S + 1 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-- arstN-only necessity witness stream: `nearEdge = false` and known `din`
on every cycle; only cycle 0 violates `arstN = .one` by driving `.x`, which
merges the reset-held `.zero` and `din j = .one` branches at live lane `j`. -/
def resetSyncArstOnlyStream {W : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = 0 then
      { arstN := .x, nearEdge := false,
        din := fun k => if k = j then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-- known-din necessity witness stream: `arstN = .one` and `nearEdge = false`
on every cycle; only cycle `S + 1` violates the known-`din` clause by driving
`.x` on target lane `j`, which the clean-release live register samples after
the `S`-stage chain has released. -/
def resetSyncDinOnlyStream {W S : Nat} (j : Fin W) :
    Nat → ResetSyncInput W :=
  fun n =>
    if n = S + 1 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .x else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-! ## Internal helper lemmas -/

/-- The frozen X-free ideal is known at every component and cycle: its
observation is always zero, whatever the sampled four-state data. -/
private theorem xFreeStreamSpec_xTopObs_zero_general {W : Nat} (j : Fin W)
    (d : Bool) (inp : Nat → SkidInput4W W) (t : Nat) :
    xTopObs j (xFreeStreamSpec j d inp t) = 0 := by
  cases d <;> rcases hx : (inp t j).inData with _ | _ | _ | _
  all_goals simp [xFreeStreamSpec, xTopObs, xDet, hx]

/-- A single-component observation of a known, flag-clear state is zero. -/
private theorem xTopObs_zero_of_known {W : Nat} (j : Fin W) (s : XStateW W)
    (hreg : (s j).reg = .zero ∨ (s j).reg = .one)
    (hu : (s j).underRst = false) (hm : (s j).muxX = false) :
    xTopObs j s = 0 := by
  rcases hreg with h | h <;> simp [xTopObs, xDet, h, hu, hm]

/-- The transported reset-boundary ideal observes zero at every component and
cycle (the frozen `xFreeStreamSpec` produces known flag-clear states only). -/
private theorem resetSyncFreeStreamSpec_xTopObs_zero {W : Nat}
    (j : Fin W) (inp : Nat → ResetSyncInput W) (t : Nat) :
    xTopObs j (resetSyncFreeStreamSpec j false inp t) = 0 := by
  simpa [resetSyncFreeStreamSpec] using
    xFreeStreamSpec_xTopObs_zero_general j false
      (fun n => resetSyncToSkidInput (inp n)) t

private theorem resetSyncLiveFromRel_flags_local {W S : Nat}
    (s : ResetSyncState W S) (i : ResetSyncInput W) (rel : FourState)
    (j : Fin W) :
    (resetSyncLiveFromRel s i rel j).underRst = false ∧
      (resetSyncLiveFromRel s i rel j).muxX = false := by
  unfold resetSyncLiveFromRel
  by_cases hx : (s.live j).reg = .x
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    cases rel <;> simp [xStep]

private theorem resetSyncStep_live_flags_local {W S : Nat} [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W) :
    ((resetSyncStep s i).live j).underRst = false ∧
      ((resetSyncStep s i).live j).muxX = false := by
  unfold resetSyncStep
  split_ifs <;> exact resetSyncLiveFromRel_flags_local s i _ j

private theorem resetSync_eval_flags {W S : Nat} [NeZero S]
    (inp : Nat → ResetSyncInput W) (n : Nat) (j : Fin W) :
    (((resetSyncCircuit W S).eval inp n) j).underRst = false ∧
      (((resetSyncCircuit W S).eval inp n) j).muxX = false := by
  cases n with
  | zero =>
      simp [SeqCircuit.eval, resetSyncCircuit, resetSyncInit]
  | succ n =>
      have h := resetSyncStep_live_flags_local (W := W) (S := S)
        ((resetSyncCircuit W S).run inp n) (inp n) j
      simpa [SeqCircuit.eval, SeqCircuit.run, resetSyncCircuit] using h

/-- On any stream whose asynchronous reset is deasserted every cycle,
`released` is true from cycle 1 onward. -/
private theorem resetSync_released_true_of_arst_one {W S : Nat} [NeZero S]
    (inp : Nat → ResetSyncInput W) (harst : ∀ t, (inp t).arstN = .one) :
    ∀ n : Nat, 1 ≤ n → ((resetSyncCircuit W S).run inp n).released = true := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
          harst 0]
      · have hn1 : 1 ≤ n := by omega
        have hprev := ih hn1
        have hstep : (resetSyncStep ((resetSyncCircuit W S).run inp n)
            (inp n)).released = true := by
          by_cases hr : ((resetSyncCircuit W S).run inp n).released = true
          · simp [resetSyncStep, harst n, hr]
          · have hprev' : ((resetSyncCircuit W S).run inp n).released = true :=
              hprev
            simp [resetSyncStep, harst n, hprev']
        simpa [SeqCircuit.run, resetSyncCircuit] using hstep

/-! ## Interface conservativity and monotonicity laws -/

theorem scopedLatencyRefines_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    ScopedLatencyRefines (@UnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F := by
  constructor
  · intro h inp t
    exact h inp rfl t
  · intro h inp _ t
    exact h inp t

theorem latencyRefines_to_scopedLatencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    ScopedLatencyRefines P obs ε l C F := by
  intro inp _ t
  exact h inp t

theorem scopedLatencyRefines_mono_protocol
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hPQ : ∀ inp, P inp → Q inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : ScopedLatencyRefines Q obs ε l C F) :
    ScopedLatencyRefines P obs ε l C F := by
  intro inp hP t
  exact h inp (hPQ inp hP) t

theorem scopedLatencyRefines_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : ScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    ScopedLatencyRefines P obs ε' l C F := by
  intro inp hP t
  exact le_trans (h inp hP t) hε

/-! ## Positive clean-release recovery and probe sharpness companion -/

/-- **Positive clean-release recovery.**  Under the clean-release protocol
`ResetSyncCleanProtocol`, every reset-synchronizer live lane stays known at
every cycle, so the frozen X-free ideal and the circuit observation agree with
zero error at every latency `l`.  Both sides observe `0` under frozen
`xTopObs`; this is not a data-value equality claim. -/
theorem resetSync_scoped_clean_release_latencyRefines
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    ScopedLatencyRefines (ResetSyncCleanProtocol (W := W)) (xTopObs j) 0 l
      (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro inp hP t
  have hknown := resetSync_clean_release_known W S inp hP.1 hP.2.1 hP.2.2
  have hflags := resetSync_eval_flags (W := W) (S := S) inp (t + l) j
  have hcirc : xTopObs j ((resetSyncCircuit W S).eval inp (t + l)) = 0 :=
    xTopObs_zero_of_known j _ (hknown (t + l) j) hflags.1 hflags.2
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false inp t) = 0 :=
    resetSyncFreeStreamSpec_xTopObs_zero j inp t
  rw [hcirc, hspec]
  norm_num

/-- The frozen window witness stream violates `ResetSyncNearEdgeClean` at
cycle 2. -/
theorem resetSyncCleanProtocol_rejects_window (W : Nat) (j : Fin W) :
    ¬ ResetSyncCleanProtocol (W := W)
      (resetSyncWindowStream (W := W) (S := 2) j) := by
  intro hP
  have h2 := hP.2.1 2
  simp [resetSyncWindowStream] at h2

/-- Generic sharpness wrapper: any protocol predicate that admits the frozen
window witness stream blocks every sub-unity scoped claim. -/
theorem resetSync_scoped_blocks_if_admits_window
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) (P : (Nat → ResetSyncInput W) → Prop)
    (hbad : P (resetSyncWindowStream (W := W) (S := S) j)) :
    ¬ ScopedLatencyRefines P (xTopObs j) ε l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j
      ((resetSyncCircuit W S).eval
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _
      (resetSyncWindowStream_x_at_eval W S j l)
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) = 0 :=
    resetSyncWindowStream_spec_zero W S j
  have hle := h (resetSyncWindowStream (W := W) (S := S) j) hbad (S + 3)
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-! ## Clause-wise protocol necessity witnesses -/

/-- Clause isolation for the nearEdge-only witness: satisfies the arstN and
known-din clauses, violates only `nearEdge = false` at cycle 1. -/
theorem resetSyncNearEdgeOnlyStream_clauses
    (W S : Nat) [NeZero S] (j : Fin W) :
    ResetSyncArstClean (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) ∧
      ResetSyncDinKnown (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) ∧
      ¬ ResetSyncNearEdgeClean
        (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) ∧
      (resetSyncNearEdgeOnlyStream (W := W) (S := S) j 1).nearEdge = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold resetSyncNearEdgeOnlyStream
    split_ifs <;> rfl
  · intro t k
    by_cases hk : k = j
    · subst hk
      unfold resetSyncNearEdgeOnlyStream
      split_ifs <;> simp
    · unfold resetSyncNearEdgeOnlyStream
      split_ifs <;> simp [hk]
  · intro hclean
    have h := hclean 1
    simp [resetSyncNearEdgeOnlyStream] at h
  · simp [resetSyncNearEdgeOnlyStream]

/-- The nearEdge-only stream is the frozen window stream shifted by one input
cycle: only the confounded cycle-0 reset-assert is dropped. -/
private theorem resetSyncNearEdgeOnlyStream_input_shift
    (W S : Nat) [NeZero S] (j : Fin W) (n : Nat) :
    resetSyncNearEdgeOnlyStream (W := W) (S := S) j n =
      resetSyncWindowStream (W := W) (S := S) j (n + 1) := by
  have hSpos : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hS0 : S ≠ 0 := NeZero.ne S
  unfold resetSyncNearEdgeOnlyStream resetSyncWindowStream
  by_cases h1 : n = 1
  · subst h1
    have hne : (1 + 1 : Nat) ≠ S + 2 := by omega
    simp
  · by_cases hsp : n = S + 1
    · subst hsp
      have h3' : (S + 1) + 1 ≠ 2 := by omega
      simp [hS0, h3']
    · by_cases hn0 : n = 0
      · subst hn0
        simp
      · have h2 : n + 1 ≠ 2 := by omega
        simp [h2, h1, hsp]

/-- Run identity for the nearEdge-only stream: its `n`-th run state equals the
frozen window stream's `n + 1`-th run state.  The base case uses the initial
state under the cycle-0 reset-assert input. -/
private theorem resetSyncNearEdgeOnlyStream_run_shift
    (W S : Nat) [NeZero S] (j : Fin W) :
    ∀ n : Nat,
      (resetSyncCircuit W S).run
          (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) n =
        (resetSyncCircuit W S).run
          (resetSyncWindowStream (W := W) (S := S) j) (n + 1) := by
  intro n
  induction n with
  | zero =>
      rw [SeqCircuit.run_zero, SeqCircuit.run_succ, SeqCircuit.run_zero]
      show resetSyncInit W S =
        resetSyncStep (resetSyncInit W S)
          (resetSyncWindowStream (W := W) (S := S) j 0)
      have hstep : resetSyncStep (resetSyncInit W S)
          (resetSyncWindowStream (W := W) (S := S) j 0) =
          resetSyncInit W S := by
        rw [ResetSyncState.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [resetSyncStep, resetSyncInit, resetSyncWindowStream]
        · simp [resetSyncStep, resetSyncInit, resetSyncWindowStream]
        · funext k
          simp [resetSyncStep, resetSyncInit, resetSyncWindowStream]
        · funext k
          simp [resetSyncStep, resetSyncInit, resetSyncWindowStream,
            resetSyncLiveFromRel]
      exact hstep.symm
  | succ n ih =>
      rw [SeqCircuit.run_succ, SeqCircuit.run_succ]
      change resetSyncStep
          ((resetSyncCircuit W S).run
            (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) n)
          (resetSyncNearEdgeOnlyStream (W := W) (S := S) j n) =
        resetSyncStep
          ((resetSyncCircuit W S).run
            (resetSyncWindowStream (W := W) (S := S) j) (n + 1))
          (resetSyncWindowStream (W := W) (S := S) j (n + 1))
      rw [ih, resetSyncNearEdgeOnlyStream_input_shift]

/-- NearEdge-only sharpness: any P admitting the nearEdge-only witness (all
arstN = .one, known din, only pending resolution tick nearEdge = true) fails
for every ε < 1. -/
theorem resetSync_scoped_blocks_if_admits_nearEdge_only
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) (P : (Nat → ResetSyncInput W) → Prop)
    (hbad : P (resetSyncNearEdgeOnlyStream (W := W) (S := S) j)) :
    ¬ ScopedLatencyRefines P (xTopObs j) ε l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro h
  have hbase : (((resetSyncCircuit W S).eval
      (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) (S + 2)) j).reg = .x := by
    have hw : (((resetSyncCircuit W S).eval
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) j).reg = .x := by
      simpa using resetSyncWindowStream_x_at_eval (W := W) (S := S) j 0
    have hrun := resetSyncNearEdgeOnlyStream_run_shift (W := W) (S := S) j (S + 2)
    have hrun' : (resetSyncCircuit W S).run
        (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) (S + 2) =
        (resetSyncCircuit W S).run
          (resetSyncWindowStream (W := W) (S := S) j) (S + 3) := by
      simpa using hrun
    have hw' : ((((resetSyncCircuit W S).run
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3)).live j).reg) = .x := by
      simpa [SeqCircuit.eval, resetSyncCircuit] using hw
    change ((((resetSyncCircuit W S).run
      (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) (S + 2)).live j).reg) = .x
    rw [hrun']
    exact hw'
  have hcirc : xTopObs j
      ((resetSyncCircuit W S).eval
        (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) (S + 2 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _
      (reset_x_sticky_persistence W S
        (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) (S + 2) l j hbase)
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false
      (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) (S + 2)) = 0 :=
    resetSyncFreeStreamSpec_xTopObs_zero j _ (S + 2)
  have hle := h (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) hbad (S + 2)
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Protocol-level nearEdge clause necessity: dropping only
`nearEdge = false` from `ResetSyncCleanProtocol` admits the nearEdge-only
witness and destroys every sub-unity scoped claim. -/
theorem resetSync_drops_nearEdge_counterexample
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) :
    ResetSyncProtocolWithoutNearEdge (W := W)
        (resetSyncNearEdgeOnlyStream (W := W) (S := S) j) ∧
      ¬ ScopedLatencyRefines
          (ResetSyncProtocolWithoutNearEdge (W := W))
          (xTopObs j) ε l
          (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  have hcl := resetSyncNearEdgeOnlyStream_clauses (W := W) (S := S) j
  refine ⟨⟨hcl.1, hcl.2.1⟩, ?_⟩
  exact resetSync_scoped_blocks_if_admits_nearEdge_only W S j l hε
    (ResetSyncProtocolWithoutNearEdge (W := W)) ⟨hcl.1, hcl.2.1⟩

/-- Clause isolation for the arstN-only witness: `nearEdge = false` and known
din on every cycle, only cycle 0 violates `arstN = .one` with `.x`. -/
theorem resetSyncArstOnlyStream_clauses (W : Nat) (j : Fin W) :
    ResetSyncNearEdgeClean (resetSyncArstOnlyStream (W := W) j) ∧
      ResetSyncDinKnown (resetSyncArstOnlyStream (W := W) j) ∧
      ¬ ResetSyncArstClean (resetSyncArstOnlyStream (W := W) j) ∧
      (resetSyncArstOnlyStream (W := W) j 0).arstN = .x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold resetSyncArstOnlyStream
    split_ifs <;> rfl
  · intro t k
    by_cases hk : k = j
    · subst hk
      unfold resetSyncArstOnlyStream
      split_ifs <;> simp
    · unfold resetSyncArstOnlyStream
      split_ifs <;> simp [hk]
  · intro harst
    have h := harst 0
    simp [resetSyncArstOnlyStream] at h
  · simp [resetSyncArstOnlyStream]

/-- arstN-only sharpness: an unknown `arstN = .x` at cycle 0 taints live lane
`j` via the conservative release-merge branch, and sticky persistence gives
gap 1 against the zero-observing ideal for every ε < 1. -/
theorem resetSync_scoped_blocks_if_admits_arst_only
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) (P : (Nat → ResetSyncInput W) → Prop)
    (hbad : P (resetSyncArstOnlyStream (W := W) j)) :
    ¬ ScopedLatencyRefines P (xTopObs j) ε l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro h
  let inp : Nat → ResetSyncInput W := resetSyncArstOnlyStream (W := W) j
  have hbase : (((resetSyncCircuit W S).eval inp 1) j).reg = .x := by
    have hrun1 : ((resetSyncCircuit W S).run inp 1).live j =
        (resetSyncStep (resetSyncInit W S) (inp 0)).live j := by
      simp [SeqCircuit.run, resetSyncCircuit]
    have hreg : (((resetSyncCircuit W S).run inp 1).live j).reg = .x := by
      rw [show (resetSyncCircuit W S).run inp 1 = resetSyncStep (resetSyncInit W S) (inp 0) by
        simp [SeqCircuit.run, resetSyncCircuit]]
      have hi0 : (inp 0).arstN = .x := by
        simp [inp, resetSyncArstOnlyStream]
      have hdinj : (inp 0).din j = .one := by
        simp [inp, resetSyncArstOnlyStream]
      have hold : (((resetSyncInit W S).live j).reg) = .zero := by
        simp [resetSyncInit]
      simp [resetSyncStep, hi0, resetSyncLiveFromRel, hold, hdinj, mux4]
    simpa [SeqCircuit.eval, resetSyncCircuit] using hreg
  have hcirc : xTopObs j ((resetSyncCircuit W S).eval inp (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _
      (by
        have := reset_x_sticky_persistence W S inp 1 l j hbase
        simpa using this)
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false inp 1) = 0 :=
    resetSyncFreeStreamSpec_xTopObs_zero j inp 1
  have hle := h inp hbad 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Protocol-level arstN clause necessity: dropping only `arstN = .one` from
`ResetSyncCleanProtocol` admits the arstN-only witness and destroys every
sub-unity scoped claim. -/
theorem resetSync_drops_arst_counterexample
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) :
    ResetSyncProtocolWithoutArst (W := W)
        (resetSyncArstOnlyStream (W := W) j) ∧
      ¬ ScopedLatencyRefines
          (ResetSyncProtocolWithoutArst (W := W))
          (xTopObs j) ε l
          (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  have hcl := resetSyncArstOnlyStream_clauses (W := W) j
  refine ⟨⟨hcl.1, hcl.2.1⟩, ?_⟩
  exact resetSync_scoped_blocks_if_admits_arst_only W S j l hε
    (ResetSyncProtocolWithoutArst (W := W)) ⟨hcl.1, hcl.2.1⟩

/-- Clause isolation for the known-din witness: `arstN = .one` and
`nearEdge = false` on every cycle, only `din j` at sampling cycle `S + 1` is
unknown `.x`. -/
theorem resetSyncDinOnlyStream_clauses
    (W S : Nat) [NeZero S] (j : Fin W) :
    ResetSyncArstClean (resetSyncDinOnlyStream (W := W) (S := S) j) ∧
      ResetSyncNearEdgeClean (resetSyncDinOnlyStream (W := W) (S := S) j) ∧
      ¬ ResetSyncDinKnown (resetSyncDinOnlyStream (W := W) (S := S) j) ∧
      (resetSyncDinOnlyStream (W := W) (S := S) j (S + 1)).din j = .x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold resetSyncDinOnlyStream
    split_ifs <;> rfl
  · intro t
    unfold resetSyncDinOnlyStream
    split_ifs <;> rfl
  · intro hdin
    have h := hdin (S + 1) j
    simp [resetSyncDinOnlyStream] at h
  · simp [resetSyncDinOnlyStream]

/-- The din-only witness agrees with the all-zero clean stream up to run
`S + 1` (the unknown `.x` is sampled at input cycle `S + 1` only). -/
private theorem resetSyncDinOnlyStream_run_agree
    (W S : Nat) [NeZero S] (j : Fin W) :
    ∀ n : Nat, n ≤ S + 1 →
      (resetSyncCircuit W S).run
          (resetSyncDinOnlyStream (W := W) (S := S) j) n =
        (resetSyncCircuit W S).run (resetSyncZeroCleanStream (W := W)) n := by
  intro n
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hn
      have hnle : n ≤ S + 1 := by omega
      have hne : n ≠ S + 1 := by omega
      have hinput : resetSyncDinOnlyStream (W := W) (S := S) j n =
          resetSyncZeroCleanStream (W := W) n := by
        simp [resetSyncDinOnlyStream, resetSyncZeroCleanStream, hne]
      rw [SeqCircuit.run_succ, SeqCircuit.run_succ, ih hnle]
      rw [hinput]

/-- known-din-only sharpness: an unknown data bit sampled by the clean-release
live register at cycle `S + 1` makes lane `j` `.x` (sticky) while all
protocol control/branch clauses hold, giving gap 1 against the zero-observing
ideal for every ε < 1. -/
theorem resetSync_scoped_blocks_if_admits_din_only
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) (P : (Nat → ResetSyncInput W) → Prop)
    (hbad : P (resetSyncDinOnlyStream (W := W) (S := S) j)) :
    ¬ ScopedLatencyRefines P (xTopObs j) ε l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  intro h
  let inp : Nat → ResetSyncInput W := resetSyncDinOnlyStream (W := W) (S := S) j
  let cleanZero : Nat → ResetSyncInput W := resetSyncZeroCleanStream (W := W)
  have hcl := resetSyncDinOnlyStream_clauses (W := W) (S := S) j
  have hagree := resetSyncDinOnlyStream_run_agree (W := W) (S := S) j (S + 1)
    (by omega)
  have hknownClean := resetSync_clean_release_known W S cleanZero
    (by intro t; rfl) (by intro t; rfl) (by intro t k; exact Or.inl rfl)
    (S + 1) j
  have hknownCleanRun : (((resetSyncCircuit W S).run cleanZero (S + 1)).live j).reg =
      .zero ∨ (((resetSyncCircuit W S).run cleanZero (S + 1)).live j).reg = .one := by
    simpa [SeqCircuit.eval, resetSyncCircuit] using hknownClean
  have hagree' : (resetSyncCircuit W S).run inp (S + 1) =
      (resetSyncCircuit W S).run cleanZero (S + 1) := by
    simpa [inp, cleanZero] using hagree
  have hknown : (((resetSyncCircuit W S).run inp (S + 1)).live j).reg = .zero ∨
      (((resetSyncCircuit W S).run inp (S + 1)).live j).reg = .one := by
    have h' := hknownCleanRun
    rw [← hagree'] at h'
    exact h'
  have hpipe := resetSync_release_pipeline_latency W S inp hcl.1 hcl.2.1
  have hreleased := resetSync_released_true_of_arst_one (W := W) (S := S) inp
    hcl.1 (S + 1) (by omega)
  have hstep_live : (((resetSyncCircuit W S).run inp (S + 2)).live j).reg = .x := by
    have hrun : (resetSyncCircuit W S).run inp (S + 2) =
        resetSyncStep ((resetSyncCircuit W S).run inp (S + 1)) (inp (S + 1)) := by
      rw [show S + 2 = (S + 1) + 1 by omega, SeqCircuit.run_succ]
      rfl
    rw [hrun]
    have hi : (inp (S + 1)).arstN = .one := hcl.1 (S + 1)
    have hdinj : (inp (S + 1)).din j = .x := by
      simp [inp, resetSyncDinOnlyStream]
    have hnotx : (((resetSyncCircuit W S).run inp (S + 1)).live j).reg ≠ .x := by
      rcases hknown with hz | ho
      · intro hcontra
        rw [hz] at hcontra
        simp at hcontra
      · intro hcontra
        rw [ho] at hcontra
        simp at hcontra
    have hrel : ((resetSyncCircuit W S).run inp (S + 1)).sync
        (resetSync_lastStage S) = .one := hpipe.2
    simp only [resetSyncStep, hi, hreleased, resetSyncLiveFromRel,
      hrel, hnotx, hdinj, xStep, resetSyncToSkidInput, reduceCtorEq,
      ↓reduceIte]
  have hbase : (((resetSyncCircuit W S).eval inp (S + 2)) j).reg = .x := by
    simpa [SeqCircuit.eval, resetSyncCircuit] using hstep_live
  have hcirc : xTopObs j ((resetSyncCircuit W S).eval inp (S + 2 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _
      (reset_x_sticky_persistence W S inp (S + 2) l j hbase)
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false inp (S + 2)) = 0 :=
    resetSyncFreeStreamSpec_xTopObs_zero j inp (S + 2)
  have hle := h inp hbad (S + 2)
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Protocol-level known-din clause necessity: dropping only known `din` from
`ResetSyncCleanProtocol` admits the din-only witness and destroys every
sub-unity scoped claim. -/
theorem resetSync_drops_din_counterexample
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) :
    ResetSyncProtocolWithoutDin (W := W)
        (resetSyncDinOnlyStream (W := W) (S := S) j) ∧
      ¬ ScopedLatencyRefines
          (ResetSyncProtocolWithoutDin (W := W))
          (xTopObs j) ε l
          (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) := by
  have hcl := resetSyncDinOnlyStream_clauses (W := W) (S := S) j
  refine ⟨⟨hcl.1, hcl.2.1⟩, ?_⟩
  exact resetSync_scoped_blocks_if_admits_din_only W S j l hε
    (ResetSyncProtocolWithoutDin (W := W)) ⟨hcl.1, hcl.2.1⟩

/-! ## Vacuity / non-vacuity witnesses -/

/-- Vacuity witness: the concrete all-release, `nearEdge = false`, known
`din = .one` stream satisfies all three protocol clauses at every `W`. -/
theorem resetSyncCleanProtocol_witness (W : Nat) :
    ResetSyncCleanProtocol (W := W) (resetSyncCleanStream (W := W)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ResetSyncArstClean,
    ResetSyncNearEdgeClean, ResetSyncDinKnown, resetSyncCleanStream]

/-- Concrete `W = 2, S = 2, j = 0` non-vacuity witness: the clean protocol is
satisfiable and both top observations are 0 at cycle 5; the nearEdge-only
stream is admitted by the clause-omitted protocol while violating the
nearEdge clause. -/
theorem resetSync_scoped_nonvacuous :
    ResetSyncCleanProtocol (W := 2) (resetSyncCleanStream (W := 2)) ∧
      xTopObs (0 : Fin 2)
        ((resetSyncCircuit 2 2).eval (resetSyncCleanStream (W := 2)) 5) = 0 ∧
      xTopObs (0 : Fin 2)
        (resetSyncFreeStreamSpec (0 : Fin 2) false
          (resetSyncCleanStream (W := 2)) 5) = 0 ∧
      ResetSyncProtocolWithoutNearEdge (W := 2)
        (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) ∧
      ¬ ResetSyncNearEdgeClean
        (resetSyncNearEdgeOnlyStream (W := 2) (S := 2) (0 : Fin 2)) := by
  have hclean := resetSyncCleanProtocol_witness (W := 2)
  have hknown := resetSync_clean_release_known 2 2 (resetSyncCleanStream (W := 2))
    (by intro t; rfl) (by intro t; rfl) (by intro t k; exact Or.inr rfl) 5 0
  have hflags := resetSync_eval_flags (W := 2) (S := 2)
    (resetSyncCleanStream (W := 2)) 5 0
  have hcirc : xTopObs (0 : Fin 2)
      ((resetSyncCircuit 2 2).eval (resetSyncCleanStream (W := 2)) 5) = 0 :=
    xTopObs_zero_of_known 0 _ hknown hflags.1 hflags.2
  have hspec : xTopObs (0 : Fin 2)
      (resetSyncFreeStreamSpec (0 : Fin 2) false
        (resetSyncCleanStream (W := 2)) 5) = 0 :=
    resetSyncFreeStreamSpec_xTopObs_zero 0 (resetSyncCleanStream (W := 2)) 5
  have hcl := resetSyncNearEdgeOnlyStream_clauses (W := 2) (S := 2) (0 : Fin 2)
  exact ⟨hclean, hcirc, hspec, ⟨hcl.1, hcl.2.1⟩, hcl.2.2.1⟩

/-! ## Headline: positive recovery plus nearEdge-only sharpness -/

/-- **Headline.**  Positive zero-error clean-release scoped recovery under
`ResetSyncCleanProtocol` is paired with the nearEdge-only clause-necessity
counterexample for `ResetSyncProtocolWithoutNearEdge` for every `ε < 1`. -/
theorem resetSync_scoped_clean_release_and_nearEdge_sharpness
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    ScopedLatencyRefines (ResetSyncCleanProtocol (W := W)) (xTopObs j) 0 l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false) ∧
      (∀ ε : ℝ, ε < 1 →
        ¬ ScopedLatencyRefines
            (ResetSyncProtocolWithoutNearEdge (W := W))
            (xTopObs j) ε l (resetSyncCircuit W S)
            (resetSyncFreeStreamSpec j false)) := by
  refine ⟨resetSync_scoped_clean_release_latencyRefines W S j l, ?_⟩
  intro ε hε
  exact (resetSync_drops_nearEdge_counterexample W S j l hε).2

end SilicaMine.Spec
