/-!
# Open-drain multi-master wired-AND arbitration (`i2c-open-drain-arbitration`, issue #124)

Additive pure-prelude Boolean model of open-drain multi-master wired-AND
arbitration: `N` masters each drive a total Boolean frame stream
`frame : Fin N → Nat → Bool` (`false` = dominant low, `true` = recessive high),
all active from bit 0.  The wired-AND bus is high at cycle `t` iff every
active master drives high; after each bit a master survives iff it was active
and either drove dominant-low or the bus was high.

The strengthened headline `i2c_open_drain_prefix_characterization` conjoins:

1. an arbitrary-`N` multi-cycle lexicographic-prefix characterization of the
   survivor set (`i2c_active_iff_prefix_le`), using the length-`t` binary
   `prefixCode` order with `false < true` and bit 0 most significant;
2. a nonempty-survivor theorem for `0 < N` (`i2c_nonempty_active`);
3. a non-destructive all-survivor wire correspondence
   (`i2c_wire_iff_all_survivors_high`);
4. existence of a prefix-minimal survivor at `t + 1` matching the cycle-`t`
   wire bit (`i2c_wire_eq_prefix_min`).

Companions cover active monotonicity, prefix agreement, dropout, uniqueness
modulo equal prefixes, eventual unique survival for pairwise-distinct frames,
and concrete `N = 2` low-wire / high-wire witnesses.  `N = 0` is a vacuous edge
documented separately; equal-prefix masters legitimately co-survive.

This is a REFORMALIZATION / artifact-library extension with no mathematical
novelty claim; it explicitly does not model analog rise/fall delay, 4-state
X/Z, clock stretching, START/STOP/address/ACK framing, staggered starts,
liveness/fairness, full I2C/CAN compliance, RTL, or a `RoundRobinArbiter`
re-skin.  The module has no imports beyond the Lean prelude and does not edit
any frozen definition.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SilicaMine.Protocol.I2cArbitration

/-! ## Frozen model -/

def I2cActive (N : Nat) : Type := Fin N → Prop

def I2cBusHigh {N : Nat} (active : I2cActive N) (drives : Fin N → Bool) : Prop :=
  ∀ i, active i → drives i = true

def I2cNextActive {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  active i ∧ (drives i = false ∨ I2cBusHigh active drives)

def I2cActiveRun {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i => I2cNextActive (I2cActiveRun frame t) (fun j => frame j t) i

def I2cWireHigh {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) : Prop :=
  I2cBusHigh (I2cActiveRun frame t) (fun i => frame i t)

def prefixCode {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) : Nat → Nat
  | 0 => 0
  | t + 1 => 2 * prefixCode frame i t + (if frame i t then 1 else 0)

def PrefixLe {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N) (t : Nat) : Prop :=
  prefixCode frame i t ≤ prefixCode frame j t

/-! ## Prefix order helper lemmas -/

private theorem if_bool_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> decide

private theorem prefixCode_succ {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) (t : Nat) :
    prefixCode frame i (t + 1) = 2 * prefixCode frame i t + (if frame i t then 1 else 0) := rfl

private theorem prefixLe_succ_of_lt {N : Nat} {frame : Fin N → Nat → Bool}
    {i j : Fin N} {t : Nat}
    (h : prefixCode frame i t < prefixCode frame j t) :
    PrefixLe frame i j (t + 1) := by
  change prefixCode frame i (t + 1) ≤ prefixCode frame j (t + 1)
  rw [prefixCode_succ, prefixCode_succ]
  have hci : prefixCode frame i t + 1 ≤ prefixCode frame j t := h
  have hbi := if_bool_le_one (frame i t)
  have hbj : 0 ≤ (if frame j t then 1 else 0) := Nat.zero_le _
  omega

private theorem prefixLe_succ_of_left_false {N : Nat} {frame : Fin N → Nat → Bool}
    {i j : Fin N} {t : Nat}
    (h : PrefixLe frame i j t) (hf : frame i t = false) :
    PrefixLe frame i j (t + 1) := by
  change prefixCode frame i t ≤ prefixCode frame j t at h
  change prefixCode frame i (t + 1) ≤ prefixCode frame j (t + 1)
  rw [prefixCode_succ, prefixCode_succ]
  have hf' : (if frame i t then (1 : Nat) else 0) = 0 := by simp [hf]
  rw [hf']
  have h2 : 2 * prefixCode frame i t ≤ 2 * prefixCode frame j t :=
    Nat.mul_le_mul_left 2 h
  exact Nat.le_trans h2 (Nat.le_add_right _ _)

private theorem prefixLe_of_succ_prefixLe {N : Nat} {frame : Fin N → Nat → Bool}
    {i j : Fin N} {t : Nat}
    (h : PrefixLe frame i j (t + 1)) : PrefixLe frame i j t := by
  change prefixCode frame i t ≤ prefixCode frame j t
  change prefixCode frame i (t + 1) ≤ prefixCode frame j (t + 1) at h
  rw [prefixCode_succ, prefixCode_succ] at h
  apply Classical.byContradiction
  intro hnot
  have hgt : prefixCode frame j t < prefixCode frame i t := Nat.lt_of_not_le hnot
  have hbj := if_bool_le_one (frame j t)
  have hbi : 0 ≤ (if frame i t then 1 else 0) := Nat.zero_le _
  omega

/-! ## Prefix characterization of the active set -/

theorem i2c_active_iff_prefix_le {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ (t : Nat) (i : Fin N),
      I2cActiveRun frame t i ↔ ∀ j : Fin N, PrefixLe frame i j t := by
  intro t
  induction t with
  | zero =>
      intro i
      simp [I2cActiveRun, PrefixLe, prefixCode]
  | succ t ih =>
      intro i
      constructor
      · intro h
        rcases h with ⟨hia, hcond⟩
        dsimp only at hcond
        have hmin_i := (ih i).mp hia
        intro j
        cases hbit : frame i t with
        | false =>
            exact prefixLe_succ_of_left_false (hmin_i j) hbit
        | true =>
            have hbus : I2cBusHigh (I2cActiveRun frame t) (fun k => frame k t) := by
              rcases hcond with hf | hb
              · rw [hbit] at hf; exact Bool.noConfusion hf
              · exact hb
            have hle := hmin_i j
            change prefixCode frame i t ≤ prefixCode frame j t at hle
            change prefixCode frame i (t + 1) ≤ prefixCode frame j (t + 1)
            rw [prefixCode_succ, prefixCode_succ]
            by_cases hlt : prefixCode frame i t < prefixCode frame j t
            · exact prefixLe_succ_of_lt (frame := frame) (i := i) (j := j) hlt
            · have heq : prefixCode frame i t = prefixCode frame j t := by omega
              have hjactive : I2cActiveRun frame t j := by
                apply (ih j).mpr
                intro k
                change prefixCode frame j t ≤ prefixCode frame k t
                rw [← heq]
                exact hmin_i k
              have hjt : frame j t = true := hbus j hjactive
              simp only [hbit, hjt, ite_true]
              omega
      · intro hmin
        have hmin_t : ∀ j : Fin N, PrefixLe frame i j t := by
          intro j
          exact prefixLe_of_succ_prefixLe (hmin j)
        have hia : I2cActiveRun frame t i := (ih i).mpr hmin_t
        refine ⟨hia, ?_⟩
        cases hbit : frame i t with
        | false => exact Or.inl hbit
        | true =>
            right
            intro k hk
            dsimp only
            have hmin_k := (ih k).mp hk
            have hki := hmin_k i
            have hik := hmin_t k
            change prefixCode frame k t ≤ prefixCode frame i t at hki
            change prefixCode frame i t ≤ prefixCode frame k t at hik
            cases hkt : frame k t with
            | true => rfl
            | false =>
                have hik' : PrefixLe frame i k (t + 1) := hmin k
                change prefixCode frame i (t + 1) ≤ prefixCode frame k (t + 1) at hik'
                rw [prefixCode_succ, prefixCode_succ] at hik'
                have hif1 : (if frame i t then (1 : Nat) else 0) = 1 := by simp [hbit]
                have hif0 : (if frame k t then (1 : Nat) else 0) = 0 := by simp [hkt]
                rw [hif1, hif0] at hik'
                have heq : prefixCode frame i t = prefixCode frame k t := by omega
                omega

theorem i2c_active_monotone {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ {s t : Nat}, s ≤ t → ∀ i : Fin N,
      I2cActiveRun frame t i → I2cActiveRun frame s i := by
  intro s t hst
  induction t with
  | zero =>
      intro i hi
      have hs0 : s = 0 := by omega
      subst hs0
      exact hi
  | succ t ih =>
      intro i hi
      by_cases hst' : s = t + 1
      · subst hst'
        exact hi
      · have hle : s ≤ t := by omega
        have ht : I2cActiveRun frame t i := by
          rcases hi with ⟨hia, _⟩
          exact hia
        exact ih hle i ht

theorem i2c_nonempty_active {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool) :
    ∀ t : Nat, ∃ i : Fin N, I2cActiveRun frame t i := by
  intro t
  induction t with
  | zero =>
      refine ⟨⟨0, hN⟩, trivial⟩
  | succ t ih =>
      rcases ih with ⟨i, hi⟩
      by_cases hbus : I2cBusHigh (I2cActiveRun frame t) (fun j => frame j t)
      · exact ⟨i, hi, Or.inr hbus⟩
      · have hex : ∃ k : Fin N, I2cActiveRun frame t k ∧ frame k t ≠ true := by
          apply Classical.byContradiction
          intro hno
          apply hbus
          intro k hk
          cases h : frame k t with
          | true => simpa
          | false =>
              exact absurd ⟨k, hk, by simp [h]⟩ hno
        rcases hex with ⟨k, hk, hkt⟩
        have hkf : frame k t = false := by
          cases h : frame k t with
          | false => rfl
          | true => exact absurd h hkt
        exact ⟨k, hk, Or.inl hkf⟩

/-! ## Wire correspondence -/

theorem i2c_kept_matches_wire {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    frame i t = true ↔
      I2cBusHigh (I2cActiveRun frame t) (fun j => frame j t) := by
  rcases hi with ⟨hia, hcond⟩
  dsimp only at hcond
  rcases hcond with hfalse | hbus
  · constructor
    · intro htrue
      rw [hfalse] at htrue
      exact Bool.noConfusion htrue
    · intro hb
      have h := hb i hia
      dsimp only at h
      rw [hfalse] at h
      exact Bool.noConfusion h
  · constructor
    · intro _
      exact hbus
    · intro _
      exact hbus i hia

theorem i2c_wire_eq_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    I2cWireHigh frame t ↔ frame i t = true :=
  (i2c_kept_matches_wire frame t i hi).symm

theorem i2c_wire_iff_all_survivors_high {N : Nat}
    (frame : Fin N → Nat → Bool) (t : Nat) :
    I2cWireHigh frame t ↔
      ∀ i : Fin N, I2cActiveRun frame (t + 1) i → frame i t = true := by
  constructor
  · intro hw i hi
    have hi_t : I2cActiveRun frame t i := by
      rcases hi with ⟨hia, _⟩
      exact hia
    exact hw i hi_t
  · intro hall
    by_cases hN : 0 < N
    · obtain ⟨i, hi⟩ := i2c_nonempty_active hN frame (t + 1)
      exact (i2c_kept_matches_wire frame t i hi).mp (hall i hi)
    · have hN0 : N = 0 := by omega
      subst hN0
      intro k
      exact Fin.elim0 k

theorem i2c_wire_eq_prefix_min {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool) (t : Nat) :
    ∃ i : Fin N,
      (∀ j : Fin N, PrefixLe frame i j (t + 1)) ∧
      (I2cWireHigh frame t ↔ frame i t = true) := by
  obtain ⟨i, hi⟩ := i2c_nonempty_active hN frame (t + 1)
  refine ⟨i, ?_, ?_⟩
  · exact (i2c_active_iff_prefix_le frame (t + 1) i).mp hi
  · exact i2c_wire_eq_survivor frame t i hi

/-! ## Multi-cycle prefix agreement, dropout and uniqueness -/

theorem i2c_active_agree {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ (t : Nat) (i j : Fin N), I2cActiveRun frame t i →
      I2cActiveRun frame t j → ∀ u, u < t → frame i u = frame j u := by
  intro t
  induction t with
  | zero =>
      intro i j hi hj u hu
      omega
  | succ t ih =>
      intro i j hi hj u hu
      rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | heq
      · exact ih i j hi.1 hj.1 u hlt
      · rw [heq]
        have hbi := i2c_kept_matches_wire frame t i hi
        have hbj := i2c_kept_matches_wire frame t j hj
        by_cases hb : I2cBusHigh (I2cActiveRun frame t) (fun k => frame k t)
        · rw [hbi.mpr hb, hbj.mpr hb]
        · have hi0 : frame i t = false := by
            cases h : frame i t with
            | false => rfl
            | true => exact absurd (hbi.mp h) hb
          have hj0 : frame j t = false := by
            cases h : frame j t with
            | false => rfl
            | true => exact absurd (hbj.mp h) hb
          rw [hi0, hj0]

theorem i2c_distinct_loses {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N)
    (hdiff : ∃ u, frame i u ≠ frame j u) :
    ∃ t, ¬ (I2cActiveRun frame t i ∧ I2cActiveRun frame t j) := by
  classical
  let u := Classical.choose hdiff
  have hu := Classical.choose_spec hdiff
  refine ⟨u + 1, ?_⟩
  intro hboth
  exact hu (i2c_active_agree frame (u + 1) i j hboth.1 hboth.2 u (Nat.lt_succ_self u))

theorem i2c_unique_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) (i : Fin N)
    (hmin : ∀ j : Fin N, PrefixLe frame i j t)
    (huniq : ∀ j : Fin N, (∀ k : Fin N, PrefixLe frame j k t) → j = i) :
    I2cActiveRun frame t i ∧
      ∀ j : Fin N, I2cActiveRun frame t j → j = i := by
  refine ⟨(i2c_active_iff_prefix_le frame t i).mpr hmin, ?_⟩
  intro j hj
  exact huniq j ((i2c_active_iff_prefix_le frame t j).mp hj)

private theorem le_fin_foldr_max {n : Nat} (g : Fin n → Nat) (x : Nat) (i : Fin n) :
    g i ≤ Fin.foldr n (fun k acc => max (g k) acc) x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      rw [Fin.foldr_succ]
      cases i using Fin.cases with
      | zero => exact Nat.le_max_left _ _
      | succ k =>
          have h := ih (fun j : Fin n => g j.succ) k
          exact Nat.le_trans h (Nat.le_max_right _ _)

private noncomputable def sepBound {N : Nat} (frame : Fin N → Nat → Bool)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ u : Nat, frame i u ≠ frame j u)
    (i j : Fin N) : Nat :=
  if h : i = j then 0
  else Classical.choose (hsep i j h) + 1

private theorem sepBound_spec {N : Nat} {frame : Fin N → Nat → Bool}
    {hsep : ∀ i j : Fin N, i ≠ j → ∃ u : Nat, frame i u ≠ frame j u}
    {i j : Fin N} (hij : i ≠ j) :
    0 < sepBound frame hsep i j ∧
      frame i (sepBound frame hsep i j - 1) ≠ frame j (sepBound frame hsep i j - 1) := by
  have hpos : 0 < sepBound frame hsep i j := by
    unfold sepBound
    simp only [hij, dite_false]
    exact Nat.succ_pos _
  refine ⟨hpos, ?_⟩
  have hch := Classical.choose_spec (hsep i j hij)
  have hval : sepBound frame hsep i j - 1 =
      Classical.choose (hsep i j hij) := by
    unfold sepBound
    simp only [hij, dite_false]
    omega
  rw [hval]
  exact hch

private theorem sepBound_le_total {N : Nat} (frame : Fin N → Nat → Bool)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ u : Nat, frame i u ≠ frame j u)
    (i j : Fin N) :
    sepBound frame hsep i j ≤
      Fin.foldr N (fun a acc => max
        (Fin.foldr N (fun b acc2 => max (sepBound frame hsep a b) acc2) 0) acc) 0 := by
  have hinner : sepBound frame hsep i j ≤
      Fin.foldr N (fun b acc2 => max (sepBound frame hsep i b) acc2) 0 :=
    le_fin_foldr_max (fun b => sepBound frame hsep i b) 0 j
  have houter :
      (Fin.foldr N (fun b acc2 => max (sepBound frame hsep i b) acc2) 0) ≤
      Fin.foldr N (fun a acc => max
        (Fin.foldr N (fun b acc2 => max (sepBound frame hsep a b) acc2) 0) acc) 0 :=
    le_fin_foldr_max
      (fun a => Fin.foldr N (fun b acc2 => max (sepBound frame hsep a b) acc2) 0) 0 i
  exact Nat.le_trans hinner houter

theorem i2c_eventual_unique_survivor {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ u : Nat, frame i u ≠ frame j u) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t →
      ∃ i : Fin N, I2cActiveRun frame t i ∧
        ∀ j : Fin N, I2cActiveRun frame t j → j = i := by
  classical
  let T : Nat := Fin.foldr N (fun a acc => max
    (Fin.foldr N (fun b acc2 => max (sepBound frame hsep a b) acc2) 0) acc) 0
  refine ⟨T, ?_⟩
  intro t ht
  obtain ⟨i, hi⟩ := i2c_nonempty_active hN frame t
  refine ⟨i, hi, ?_⟩
  intro j hj
  apply Classical.byContradiction
  intro hij0
  have hij : i ≠ j := fun h => hij0 h.symm
  have hbound := sepBound_le_total frame hsep i j
  have hspec := sepBound_spec (frame := frame) (hsep := hsep) (i := i) (j := j) hij
  rcases hspec with ⟨hpos, hdiff⟩
  let u := sepBound frame hsep i j - 1
  have hle : u + 1 ≤ t := by
    dsimp [T] at ht
    omega
  have hi_u : I2cActiveRun frame (u + 1) i :=
    i2c_active_monotone frame hle i hi
  have hj_u : I2cActiveRun frame (u + 1) j :=
    i2c_active_monotone frame hle j hj
  have heq := i2c_active_agree frame (u + 1) i j hi_u hj_u u (Nat.lt_succ_self u)
  exact hdiff heq

/-! ## Concrete witnesses -/

def i2cFrameDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 1 then (if t = 0 then true else false) else false

def i2cFrameHighDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 0 then (if t = 0 then true else false) else true

private theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases h0 : i.val = 0
  · left; exact Fin.ext h0
  · right
    have h1 : i.val = 1 := by omega
    exact Fin.ext h1

theorem i2c_arbitration_witness :
    (∀ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i ↔
      ∀ j : Fin 2, PrefixLe i2cFrameDemo i j 1) ∧
    (∃ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i) ∧
    ¬ I2cActiveRun i2cFrameDemo 1 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameDemo 0 := by
  refine ⟨fun i => i2c_active_iff_prefix_le i2cFrameDemo 1 i, ?_, ?_, ?_, ?_⟩
  · exact i2c_nonempty_active (by decide) i2cFrameDemo 1
  · intro h
    have hmem := (i2c_active_iff_prefix_le i2cFrameDemo 1 (1 : Fin 2)).mp h
    have hle := hmem (0 : Fin 2)
    change prefixCode i2cFrameDemo 1 1 ≤ prefixCode i2cFrameDemo 0 1 at hle
    simp [prefixCode, i2cFrameDemo] at hle
  · apply (i2c_active_iff_prefix_le i2cFrameDemo 1 (0 : Fin 2)).mpr
    intro j
    rcases fin2_cases j with rfl | rfl
    · simp [PrefixLe, prefixCode, i2cFrameDemo]
    · simp [PrefixLe, prefixCode, i2cFrameDemo]
  · intro h
    have h0 := h (0 : Fin 2) trivial
    dsimp only at h0
    simp [i2cFrameDemo] at h0

theorem i2c_wire_high_witness :
    I2cWireHigh i2cFrameHighDemo 0 ∧
    I2cActiveRun i2cFrameHighDemo 1 (0 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 1 (1 : Fin 2) ∧
    ¬ I2cActiveRun i2cFrameHighDemo 2 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 2 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameHighDemo 1 := by
  have hact1_0 : I2cActiveRun i2cFrameHighDemo 1 (0 : Fin 2) := by
    refine ⟨trivial, Or.inr ?_⟩
    intro i hi
    dsimp only
    rcases fin2_cases i with rfl | rfl <;> simp [i2cFrameHighDemo]
  have hact1_1 : I2cActiveRun i2cFrameHighDemo 1 (1 : Fin 2) := by
    refine ⟨trivial, Or.inr ?_⟩
    intro i hi
    dsimp only
    rcases fin2_cases i with rfl | rfl <;> simp [i2cFrameHighDemo]
  have hact2_0 : I2cActiveRun i2cFrameHighDemo 2 (0 : Fin 2) := by
    refine ⟨hact1_0, Or.inl ?_⟩
    simp [i2cFrameHighDemo]
  refine ⟨?_, hact1_0, hact1_1, ?_, hact2_0, ?_⟩
  · intro i _
    rcases fin2_cases i with rfl | rfl <;> simp [i2cFrameHighDemo]
  · intro h
    rcases h with ⟨_, hcond⟩
    dsimp only at hcond
    rcases hcond with hf | hb
    · simp [i2cFrameHighDemo] at hf
    · have h0 := hb (0 : Fin 2) hact1_0
      dsimp only at h0
      simp [i2cFrameHighDemo] at h0
  · intro hw
    have hbit := (i2c_wire_eq_survivor i2cFrameHighDemo 1 (0 : Fin 2) hact2_0).mp hw
    simp [i2cFrameHighDemo] at hbit

theorem i2c_open_drain_prefix_characterization {N : Nat}
    (frame : Fin N → Nat → Bool) (t : Nat) :
    (∀ i : Fin N, I2cActiveRun frame t i ↔ ∀ j : Fin N, PrefixLe frame i j t) ∧
    (0 < N → ∃ i : Fin N, I2cActiveRun frame t i) ∧
    (I2cWireHigh frame t ↔
      ∀ i : Fin N, I2cActiveRun frame (t + 1) i → frame i t = true) ∧
    (0 < N → ∃ i : Fin N,
      (∀ j : Fin N, PrefixLe frame i j (t + 1)) ∧
      (I2cWireHigh frame t ↔ frame i t = true)) := by
  refine ⟨fun i => i2c_active_iff_prefix_le frame t i,
    fun hN => i2c_nonempty_active hN frame t,
    i2c_wire_iff_all_survivors_high frame t,
    fun hN => i2c_wire_eq_prefix_min hN frame t⟩

end SilicaMine.Protocol.I2cArbitration
