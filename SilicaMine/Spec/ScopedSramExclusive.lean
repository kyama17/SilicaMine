import SilicaMine.Spec.XSramCollision
import SilicaMine.Spec.XSramUninit
import SilicaMine.Spec.XStickyLatency
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Core.LatencyRefinement

/-!
# Scoped SRAM R/W-exclusive + known-write-data latency recovery (issue #113)

Additive artifact-library extension (`REFORMALIZATION`) of the frozen #87
sparse four-state SRAM collision boundary (`XSramCollision`), the frozen #89
uninitialized-memory boundary (`XSramUninit`), the frozen #73 observer/ideal
(`XStickyLatency`), the frozen #27 `LatencyRefines` relation and the frozen
#14/#53 X-state layer.  No frozen definition, theorem, boundary module,
generated file or checked-in data is edited.

This module adds only the uniquely named protocol-scoped relation
`SramScopedLatencyRefines`, its interface laws (conservativity over frozen
`LatencyRefines`, transport, error monotonicity, and the correct
*contravariant* protocol monotonicity with a kernel regression witness against
the reversed orientation), a positive multi-cycle all-known/flags invariant
giving zero-error scoped recovery under `SramExclusiveKnownProtocol`, and
clause-wise necessity/sharpness for both protocol clauses (exclusivity via
frozen `memCollisionStream`, known write data via `memUnknownDinStream`).

Observer caveat: frozen `xTopObs` maps only a `.top` verdict to 1 and known /
flag-clear states to 0; it does not test equality of known `0`/`1` data
values.  Both sides observe 0 under the positive theorem, so the shift `l` is
arbitrary but observationally degenerate.  No real SRAM timing, cycle-cost
equality, read-data path or known-bit value equality is claimed; data-value
equality is false under the protocol (concrete mismatch witness below).  The
#89 uninitialized circuit satisfies the same protocol but is not recovered at
`ε = 0`, keeping the boundaries distinct.  No external publication or
artifact-v1.6/Zenodo/alphaXiv metadata change is made.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive

open SilicaMine.Core
open SilicaMine.Spec

/-! ## New additive interface and protocol predicates -/

/-- Protocol-scoped latency refinement: the frozen `LatencyRefines` quantifier
`∀ inp` is restricted to streams satisfying an explicit input-stream predicate
`P`.  This is a *new* relation; frozen `LatencyRefines` is never weakened or
redefined. -/
def SramScopedLatencyRefines {S I O : Type} (P : (Nat → I) → Prop)
    (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I), P inp → ∀ t : Nat,
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

/-- The unrestricted input-stream predicate (every stream satisfies it),
phrased without `True` for interface conservativity. -/
def SramUnrestrictedProtocol {I : Type} (inp : Nat → I) : Prop := inp = inp

/-- Clause 1 of the SRAM protocol: no same-address simultaneous asserted
read/write collision at any cycle. -/
def SramExclusive {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  ∀ t, ¬ ((inp t).we = .one ∧ (inp t).re = .one ∧
    (inp t).raddr = (inp t).waddr)

/-- Clause 2 of the SRAM protocol: every write-data lane is a known four-state
bit (`.zero` or `.one`) at every cycle. -/
def SramDinKnown {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  ∀ t, (inp t).din = .zero ∨ (inp t).din = .one

/-- Same-address R/W-exclusivity plus known write-data protocol. -/
def SramExclusiveKnownProtocol {D : Nat} (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp ∧ SramDinKnown inp

/-- Protocol with the exclusivity clause omitted (known write data only). -/
def SramProtocolWithoutExclusivity {D : Nat}
    (inp : Nat → SRAMInput D) : Prop :=
  SramDinKnown inp

/-- Protocol with the known-write-data clause omitted (exclusivity only). -/
def SramProtocolWithoutKnownDin {D : Nat}
    (inp : Nat → SRAMInput D) : Prop :=
  SramExclusive inp

/-! ## Concrete witness streams -/

/-- Concrete write-only known stream: every cycle writes known `.one` to cell
`a` with no read asserted, satisfying the exclusive-known protocol. -/
def memExclusiveKnownStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .one, re := .zero, din := .one }

/-- Known-din-only necessity witness: cycle 0 is a non-colliding write to cell
`a` with unknown `din = .x` (`we = .one`, `re = .zero`); all later cycles are
read-only with known `din = .one`.  It satisfies exclusivity everywhere but
violates the known-`din` clause at cycle 0. -/
def memUnknownDinStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun n => if n = 0 then
    { waddr := a, raddr := a, we := .one, re := .zero, din := .x }
  else
    { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-- Concrete read-only known stream: every cycle is a known read at cell `a`
with no asserted write.  Used for the `xTopObs` known-value mismatch witness. -/
def memReadOnlyKnownStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-! ## Private proof leaves -/

/-- A known cell with both detector flags clear is observed as 0 by `xTopObs`. -/
private lemma sramScoped_obs_zero_of_known {W : Nat} (j : Fin W) (s : XStateW W)
    (hreg : (s j).reg = .zero ∨ (s j).reg = .one)
    (hflags : (s j).underRst = false ∧ (s j).muxX = false) :
    xTopObs j s = 0 := by
  rcases hreg with h | h <;>
    simp [xTopObs, xDet, h, hflags.1, hflags.2]

/-- The transported frozen X-free ideal always yields a known bit at its
component `a`, so `xTopObs a` observes 0 there. -/
private lemma sramScoped_freeObs_zero {D : Nat} (a : Fin D) (d : Bool)
    (inp : Nat → SRAMInput D) (t : Nat) :
    xTopObs a (memFreeStreamSpec a d inp t) = 0 := by
  change xTopObs a (xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t) = 0
  set b : Bool := match (if a = (inp t).waddr then (inp t).din else .one) with
    | .one => true
    | .zero => false
    | _ => d
  have hval : (xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t) a =
      { reg := if b then .one else .zero, underRst := false, muxX := false } := by
    simp [xFreeStreamSpec, b, sramToSkidInput]
    rfl
  simp only [xTopObs, hval, xDet]
  cases b <;> simp

/-! ## Interface conservativity and monotonicity laws -/

theorem sramScoped_unrestricted_iff
    {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) :
    SramScopedLatencyRefines (@SramUnrestrictedProtocol I) obs ε l C F ↔
      LatencyRefines obs ε l C F := by
  constructor
  · intro h inp t
    exact h inp rfl t
  · intro h inp _ t
    exact h inp t

theorem sramScoped_of_latencyRefines
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) :
    SramScopedLatencyRefines P obs ε l C F := by
  intro inp _ t
  exact h inp t

/-- Correct **contravariant** protocol monotonicity: if every `Q`-stream is a
`P`-stream (`Q ⊆ P`), then a scoped theorem under `P` implies one under `Q`.
The reversed orientation `P ⊆ Q => Scoped P → Scoped Q` is false and is
refuted by `mem_scoped_reversed_protocol_orientation_counterexample`. -/
theorem sramScoped_mono_protocol_contravariant
    {S I O : Type} {P Q : (Nat → I) → Prop}
    (hQP : ∀ inp, Q inp → P inp)
    (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) :
    SramScopedLatencyRefines Q obs ε l C F := by
  intro inp hQ t
  exact h inp (hQP inp hQ) t

theorem sramScoped_mono_error
    {S I O : Type} {P : (Nat → I) → Prop}
    (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : SramScopedLatencyRefines P obs ε l C F) (hε : ε ≤ ε') :
    SramScopedLatencyRefines P obs ε' l C F := by
  intro inp hP t
  exact le_trans (h inp hP t) hε

/-! ## Positive multi-cycle invariant and zero-error recovery -/

/-- Multi-cycle all-known/flags invariant along `memCircuit.run`: under the
exclusive-known protocol every cell stays known (`.zero` or `.one`) and every
cell's `underRst`/`muxX` flags stay false at every cycle.  The one-step
preservation uses `Function.update` and address case split on `memStep`. -/
theorem mem_scoped_exclusive_run_invariant
    (D : Nat) (inp : Nat → SRAMInput D)
    (hP : SramExclusiveKnownProtocol inp) :
    ∀ n : Nat,
      (∀ k : Fin D,
        (((memCircuit D).run inp n) k).reg = .zero ∨
          (((memCircuit D).run inp n) k).reg = .one) ∧
      (∀ k : Fin D,
        (((memCircuit D).run inp n) k).underRst = false ∧
          (((memCircuit D).run inp n) k).muxX = false) := by
  intro n
  induction n with
  | zero =>
      constructor
      · intro k; left; rfl
      · intro k; constructor <;> rfl
  | succ n ih =>
      rcases hP with ⟨hno, hdin⟩
      obtain ⟨ihreg, ihflags⟩ := ih
      let s : XStateW D := (memCircuit D).run inp n
      let i : SRAMInput D := inp n
      have hstep : (memCircuit D).run inp (n + 1) = memStep s i := rfl
      dsimp only [s, i] at hstep ⊢
      rw [hstep]
      by_cases hwe : (inp n).we = .one
      · have hncol : ¬ ((inp n).re = .one ∧ (inp n).raddr = (inp n).waddr) := by
          intro hcol
          exact hno n ⟨hwe, hcol.1, hcol.2⟩
        have hstep' : memStep ((memCircuit D).run inp n) (inp n) =
            Function.update ((memCircuit D).run inp n) (inp n).waddr
              (xStep (((memCircuit D).run inp n) (inp n).waddr)
                { inValid := .one, inData := (inp n).din,
                  outReady := (inp n).re }) := by
          simp [memStep, hwe, hncol]
        rw [hstep']
        constructor
        · intro k
          by_cases hk : k = (inp n).waddr
          · subst hk
            rw [Function.update_self]
            have hreg : (((memCircuit D).run inp n) (inp n).waddr).reg ≠ .x := by
              rcases ihreg (inp n).waddr with h | h <;> simp [h]
            rcases hdin n with hd | hd
            · left
              simp [xStep, hreg, hd]
            · right
              simp [xStep, hreg, hd]
          · rw [Function.update_of_ne hk]
            exact ihreg k
        · intro k
          by_cases hk : k = (inp n).waddr
          · subst hk
            rw [Function.update_self]
            simp [xStep]
          · rw [Function.update_of_ne hk]
            exact ihflags k
      · have hstep' : memStep ((memCircuit D).run inp n) (inp n) =
            (memCircuit D).run inp n := by simp [memStep, hwe]
        rw [hstep']
        exact ⟨ihreg, ihflags⟩

/-- **Positive scoped recovery (Stage 0 first lemma retained as a leaf).**
Under the same-address R/W-exclusion plus known-write-data protocol, every SRAM
cell remains known at every cycle for every `D, a, l`, so the scoped
`LatencyRefines` inequality holds with zero error at every latency shift. -/
theorem mem_scoped_exclusive_latencyRefines
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
      (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) := by
  intro inp hP t
  have hinv := mem_scoped_exclusive_run_invariant D inp hP (t + l)
  have hcirc : xTopObs a ((memCircuit D).eval inp (t + l)) = 0 := by
    simpa [SeqCircuit.eval, memCircuit] using
      sramScoped_obs_zero_of_known a ((memCircuit D).run inp (t + l))
        (hinv.1 a) (hinv.2 a)
  have hideal : xTopObs a (memFreeStreamSpec a false inp t) = 0 :=
    sramScoped_freeObs_zero a false inp t
  rw [hcirc, hideal]
  norm_num

/-! ## Sharpness and clause-wise necessity -/

/-- Sharpness for the exclusivity clause: any protocol predicate admitting
the #87 collision witness stream blocks every sub-unity scoped claim. -/
theorem mem_scoped_blocks_if_admits_collision
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memCollisionStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  intro h
  have hle := h (memCollisionStream a) hbad 1
  have hcirc : xTopObs a
      ((memCircuit D).eval (memCollisionStream a) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one a _ (memCollisionStream_reg_x_at_eval D a l)
  have hspec : xTopObs a
      (memFreeStreamSpec a false (memCollisionStream a) 1) = 0 :=
    memCollisionStream_spec_zero a
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Persistence of the cycle-0 unknown-din write taint at cell `a` to every
evaluation cycle `1 + l`, via #87 `memStep_preserves_x`. -/
theorem memUnknownDinStream_reg_x_at_eval
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (((memCircuit D).eval (memUnknownDinStream a) (1 + l)) a).reg = .x := by
  have h1 : (((memCircuit D).eval (memUnknownDinStream a) 1) a).reg = .x := by
    simp [SeqCircuit.eval, SeqCircuit.run, memCircuit, memStep,
      memUnknownDinStream, xStep]
  induction l with
  | zero => simpa using h1
  | succ l ih =>
      have hstep : (((memCircuit D).eval (memUnknownDinStream a)
          ((1 + l) + 1)) a).reg = .x := by
        have hrun : (((memCircuit D).run (memUnknownDinStream a)
            (1 + l)) a).reg = .x := ih
        simp only [SeqCircuit.eval, SeqCircuit.run, memCircuit]
        exact memStep_preserves_x D _ _ a hrun
      have harith : 1 + (l + 1) = (1 + l) + 1 := by omega
      rw [harith]
      exact hstep

/-- The transported frozen ideal observes 0 at cycle 1 on the unknown-din
witness stream (the read-only cycle gives known `.one` at `a`). -/
theorem memUnknownDinStream_spec_zero {D : Nat} (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memUnknownDinStream a) 1) = 0 :=
  sramScoped_freeObs_zero a false (memUnknownDinStream a) 1

/-- Sharpness for the known-din clause: any protocol predicate admitting
`memUnknownDinStream a` blocks every sub-unity scoped claim. -/
theorem mem_scoped_blocks_if_admits_unknown_din
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P : (Nat → SRAMInput D) → Prop) (hbad : P (memUnknownDinStream a)) :
    ¬ SramScopedLatencyRefines P (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) := by
  intro h
  have hle := h (memUnknownDinStream a) hbad 1
  have hcirc : xTopObs a
      ((memCircuit D).eval (memUnknownDinStream a) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one a _ (memUnknownDinStream_reg_x_at_eval D a l)
  have hspec : xTopObs a
      (memFreeStreamSpec a false (memUnknownDinStream a) 1) = 0 :=
    memUnknownDinStream_spec_zero a
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-- Sharpness consistency across protocol inclusion for the collision witness:
if `P` admits `memCollisionStream a` and `P ⊆ Q`, then `Q` also blocks every
sub-unity scoped claim. -/
theorem mem_scoped_blocks_mono_wider_protocol
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → SRAMInput D) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (memCollisionStream a)) :
    ¬ SramScopedLatencyRefines Q (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) :=
  mem_scoped_blocks_if_admits_collision D a l hε Q (hPQ _ hbad)

/-- Sharpness consistency across protocol inclusion for the unknown-din
witness. -/
theorem mem_scoped_blocks_mono_wider_protocol_unknown_din
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1)
    (P Q : (Nat → SRAMInput D) → Prop)
    (hPQ : ∀ inp, P inp → Q inp)
    (hbad : P (memUnknownDinStream a)) :
    ¬ SramScopedLatencyRefines Q (xTopObs a) ε l
        (memCircuit D) (memFreeStreamSpec a false) :=
  mem_scoped_blocks_if_admits_unknown_din D a l hε Q (hPQ _ hbad)

/-- Clause isolation for the #87 collision witness: it satisfies known write
data on every cycle, violates exclusivity at cycle 0 (same-address asserted
read and write), and has the concrete cycle-0 access fields. -/
theorem memCollisionStream_clauses {D : Nat} (a : Fin D) :
    SramDinKnown (memCollisionStream a) ∧
    ¬ SramExclusive (memCollisionStream a) ∧
    (memCollisionStream a 0).we = .one ∧
    (memCollisionStream a 0).re = .one ∧
    (memCollisionStream a 0).raddr = (memCollisionStream a 0).waddr := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    right
    by_cases ht : t = 0 <;> simp [memCollisionStream, ht]
  · intro h
    exact h 0 (by simp [memCollisionStream])
  · simp [memCollisionStream]
  · simp [memCollisionStream]
  · simp [memCollisionStream]

/-- Clause isolation for the known-din witness: it satisfies exclusivity on
every cycle, violates known write data at cycle 0 with `din = .x`. -/
theorem memUnknownDinStream_clauses {D : Nat} (a : Fin D) :
    SramExclusive (memUnknownDinStream a) ∧
    ¬ SramDinKnown (memUnknownDinStream a) ∧
    (memUnknownDinStream a 0).din = .x := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0 <;> simp [memUnknownDinStream, ht]
  · intro h
    have h0 := h 0
    simp [memUnknownDinStream] at h0
  · simp [memUnknownDinStream]

/-- Protocol-level exclusivity clause necessity: omitting exclusivity admits
`memCollisionStream a` and destroys every sub-unity scoped claim. -/
theorem mem_scoped_drops_exclusivity_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    SramProtocolWithoutExclusivity (memCollisionStream a) ∧
    ¬ SramScopedLatencyRefines (SramProtocolWithoutExclusivity (D := D))
        (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false) := by
  refine ⟨(memCollisionStream_clauses a).1, ?_⟩
  exact mem_scoped_blocks_if_admits_collision D a l hε
    (SramProtocolWithoutExclusivity (D := D)) (memCollisionStream_clauses a).1

/-- Protocol-level known-din clause necessity: omitting known write data
admits `memUnknownDinStream a` and destroys every sub-unity scoped claim. -/
theorem mem_scoped_drops_known_din_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    SramProtocolWithoutKnownDin (memUnknownDinStream a) ∧
    ¬ SramScopedLatencyRefines (SramProtocolWithoutKnownDin (D := D))
        (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false) := by
  refine ⟨(memUnknownDinStream_clauses a).1, ?_⟩
  exact mem_scoped_blocks_if_admits_unknown_din D a l hε
    (SramProtocolWithoutKnownDin (D := D)) (memUnknownDinStream_clauses a).1

/-- Regression witness against #112-style reversed protocol monotonicity:
`SramExclusiveKnownProtocol ⊆ UnrestrictedProtocol` and positive scoped
recovery hold at `ε = 0`, while the unrestricted target fails by #87's
`memCollision_blocks_latencyRefines` since `ε = 0 < 1`. -/
theorem mem_scoped_reversed_protocol_orientation_counterexample
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (∀ inp : Nat → SRAMInput D,
        SramExclusiveKnownProtocol inp → SramUnrestrictedProtocol inp) ∧
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) ∧
    ¬ SramScopedLatencyRefines (@SramUnrestrictedProtocol (SRAMInput D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) := by
  refine ⟨?_, mem_scoped_exclusive_latencyRefines D a l, ?_⟩
  · intro inp _
    rfl
  · intro h
    have hlat : LatencyRefines (xTopObs a) 0 l
        (memCircuit D) (memFreeStreamSpec a false) :=
      (sramScoped_unrestricted_iff (xTopObs a) 0 l
        (memCircuit D) (memFreeStreamSpec a false)).mp h
    exact memCollision_blocks_latencyRefines D a l (by norm_num) hlat

/-! ## Vacuity, negative, observer-limitation and #89 separation witnesses -/

/-- Vacuity witness: the concrete write-only known stream satisfies the
exclusive-known protocol. -/
theorem sramExclusiveKnownProtocol_witness {D : Nat} (a : Fin D) :
    SramExclusiveKnownProtocol (memExclusiveKnownStream a) := by
  constructor
  · intro t
    simp [memExclusiveKnownStream]
  · intro t
    right
    simp [memExclusiveKnownStream]

/-- Negative protocol witness: the frozen #87 collision stream violates the
exclusive-known protocol at cycle 0. -/
theorem sramExclusiveKnownProtocol_rejects_collision (D : Nat) [NeZero D]
    (a : Fin D) :
    ¬ SramExclusiveKnownProtocol (memCollisionStream a) := by
  intro h
  exact (memCollisionStream_clauses a).2.1 h.1

/-- Negative protocol witness: the known-din witness violates the
exclusive-known protocol at cycle 0 (`din = .x`). -/
theorem sramExclusiveKnownProtocol_rejects_unknown_din (D : Nat) [NeZero D]
    (a : Fin D) :
    ¬ SramExclusiveKnownProtocol (memUnknownDinStream a) := by
  intro h
  exact (memUnknownDinStream_clauses a).2.1 h.2

/-- Concrete `D = 2, a = 0` non-vacuity witness: the clean write-only stream
satisfies the protocol with both top observations 0 at cycle 5, the collision
stream is admitted by the protocol without exclusivity yet violates
exclusivity, and the unknown-din stream is admitted without known din yet
violates known din. -/
theorem mem_scoped_nonvacuous :
    SramExclusiveKnownProtocol (D := 2) (memExclusiveKnownStream (0 : Fin 2)) ∧
    xTopObs (0 : Fin 2)
      ((memCircuit 2).eval (memExclusiveKnownStream (0 : Fin 2)) 5) = 0 ∧
    xTopObs (0 : Fin 2)
      (memFreeStreamSpec (0 : Fin 2) false
        (memExclusiveKnownStream (0 : Fin 2)) 5) = 0 ∧
    SramProtocolWithoutExclusivity
      (memCollisionStream (0 : Fin 2)) ∧
    ¬ SramExclusive (memCollisionStream (0 : Fin 2)) ∧
    SramProtocolWithoutKnownDin
      (memUnknownDinStream (0 : Fin 2)) ∧
    ¬ SramDinKnown (memUnknownDinStream (0 : Fin 2)) := by
  have hclean : SramExclusiveKnownProtocol (D := 2)
      (memExclusiveKnownStream (0 : Fin 2)) :=
    sramExclusiveKnownProtocol_witness (0 : Fin 2)
  have hinv := mem_scoped_exclusive_run_invariant 2
    (memExclusiveKnownStream (0 : Fin 2)) hclean 5
  refine ⟨hclean, ?_, ?_,
    (memCollisionStream_clauses (0 : Fin 2)).1,
    (memCollisionStream_clauses (0 : Fin 2)).2.1,
    (memUnknownDinStream_clauses (0 : Fin 2)).1,
    (memUnknownDinStream_clauses (0 : Fin 2)).2.1⟩
  · simpa [SeqCircuit.eval, memCircuit] using
      sramScoped_obs_zero_of_known (0 : Fin 2)
        ((memCircuit 2).run (memExclusiveKnownStream (0 : Fin 2)) 5)
        (hinv.1 0) (hinv.2 0)
  · exact sramScoped_freeObs_zero (0 : Fin 2) false
      (memExclusiveKnownStream (0 : Fin 2)) 5

/-- Concrete `xTopObs` limitation witness under the protocol at `D = 2, a = 0`:
on the read-only known stream the circuit detector returns `.cst false` while
the ideal returns `.cst true`, yet both `xTopObs` observations are 0.  Hence
the positive theorem does NOT establish known 0/1 data-value equality, and `l`
is observationally degenerate. -/
theorem mem_scoped_observer_value_mismatch :
    SramExclusiveKnownProtocol (D := 2)
        (memReadOnlyKnownStream (0 : Fin 2)) ∧
      xDet (((memCircuit 2).eval (memReadOnlyKnownStream (0 : Fin 2)) 1) 0) =
        .cst false ∧
      xDet (memFreeStreamSpec (0 : Fin 2) false
          (memReadOnlyKnownStream (0 : Fin 2)) 1 0) = .cst true ∧
      xTopObs (0 : Fin 2)
        ((memCircuit 2).eval (memReadOnlyKnownStream (0 : Fin 2)) 1) = 0 ∧
      xTopObs (0 : Fin 2)
        (memFreeStreamSpec (0 : Fin 2) false
          (memReadOnlyKnownStream (0 : Fin 2)) 1) = 0 := by
  have hP : SramExclusiveKnownProtocol (D := 2)
      (memReadOnlyKnownStream (0 : Fin 2)) := by
    constructor
    · intro t
      simp [memReadOnlyKnownStream]
    · intro t
      right
      simp [memReadOnlyKnownStream]
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · simp [SeqCircuit.eval, SeqCircuit.run, memCircuit, memStep,
      memReadOnlyKnownStream, xDet]
  · simp [memFreeStreamSpec, xFreeStreamSpec, xDet, sramToSkidInput,
      memReadOnlyKnownStream]
  · simp [SeqCircuit.eval, SeqCircuit.run, memCircuit, memStep,
      memReadOnlyKnownStream, xTopObs, xDet]
  · exact sramScoped_freeObs_zero (0 : Fin 2) false
      (memReadOnlyKnownStream (0 : Fin 2)) 1

/-- #89 boundary separation witness: the #89 no-write stream `memUninitStream a`
satisfies the same exclusive-known protocol as #87's initialized `memCircuit`,
but the #89 uninitialized `memUninitCircuit` is not recovered at `ε = 0` for
any latency shift because its untouched cell `a` stays `.x`.  This is a
distinct circuit/model boundary, not a re-skin of the collision recovery. -/
theorem mem_scoped_uninit_circuit_not_recovered
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramExclusiveKnownProtocol (D := D) (memUninitStream a) ∧
    ¬ SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memUninitCircuit D) (memFreeStreamSpec a false) := by
  have hP : SramExclusiveKnownProtocol (D := D) (memUninitStream a) := by
    constructor
    · intro t
      simp [memUninitStream]
    · intro t
      right
      simp [memUninitStream]
  refine ⟨hP, ?_⟩
  intro h
  have hle := h (memUninitStream a) hP 1
  have hcirc : xTopObs a
      ((memUninitCircuit D).eval (memUninitStream a) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one a _
      (memUninitStream_uninit_at_eval D a l).1
  have hspec : xTopObs a
      (memFreeStreamSpec a false (memUninitStream a) 1) = 0 :=
    memUninitStream_spec_zero D a
  rw [hcirc, hspec] at hle
  norm_num at hle

/-! ## Headline -/

/-- **Headline.**  Positive zero-error scoped recovery under the
same-address R/W-exclusive plus known-write-data protocol, paired with
protocol-level necessity of both clauses: omitting exclusivity (known din only)
and omitting known write data (exclusivity only) each provide a witness stream
destroying every sub-unity scoped claim. -/
theorem mem_scoped_exclusive_recovery_and_clause_necessity
    (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    SramScopedLatencyRefines (SramExclusiveKnownProtocol (D := D))
        (xTopObs a) 0 l (memCircuit D) (memFreeStreamSpec a false) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines (SramProtocolWithoutExclusivity (D := D))
          (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)) ∧
    (∀ ε : ℝ, ε < 1 →
      ¬ SramScopedLatencyRefines (SramProtocolWithoutKnownDin (D := D))
          (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false)) := by
  refine ⟨mem_scoped_exclusive_latencyRefines D a l, ?_, ?_⟩
  · intro ε hε
    exact (mem_scoped_drops_exclusivity_counterexample D a l
      (ε := ε) hε).2
  · intro ε hε
    exact (mem_scoped_drops_known_din_counterexample D a l
      (ε := ε) hε).2

end SilicaMine.Spec.ScopedSramExclusive
