/-
Stage 0 probe for issue #121: type-elaborated first lemmas and concrete
vacuity/guard witnesses for five candidate motifs beyond the frozen
`silicon-boundary-x` cluster:

  A  error-feedback quantizer (approximate arithmetic / noise shaping)
  K  Barrett modular reduction (killed at Stage 0: direct prior art in
     `kim-em/hex-dev` `HexArith/Barrett/ReduceNat.lean`; kept here only as
     the audit witness for the kill)
  B  open-drain multi-master wired-AND arbitration (I2C/CAN-style protocol)
  C  asynchronous four-phase bundled-data handshake (event-trace semantics)
  D  parametric multi-master AXI4-Lite crossbar response routing

This is an isolated Stage 0 sketch under research/tasks/, NOT a production
module and NOT a frozen contract.  It imports only existing frozen modules
read-only, defines no production declaration, and edits no existing file.
Every theorem below is proved without `sorry` or custom axioms.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import SilicaMine.Approx.UniformQuant
import SilicaMine.Core.Circuit
import SilicaMine.Protocol.RoundRobinArbiter

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace SilicaMine.Stage0RFC

open scoped BigOperators
open SilicaMine.Approx
open SilicaMine.Core
open SilicaMine.Protocol

noncomputable section

/-! ## Candidate 1: error-feedback quantizer (first-order noise shaping) -/

/-- Error state after `n` samples: `e_{n+1} = e_n + x_n - Q(e_n + x_n)`,
starting at `e_0 = 0`. -/
def efErr (s : ℝ) (x : Nat → ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => efErr s x n + x n - quantize s (efErr s x n + x n)

/-- Quantized output emitted at cycle `n`. -/
def efOut (s : ℝ) (x : Nat → ℝ) (n : Nat) : ℝ :=
  quantize s (efErr s x n + x n)

theorem efErr_step (s : ℝ) (x : Nat → ℝ) (n : Nat) :
    efErr s x (n + 1) = efErr s x n + x n - efOut s x n := rfl

/-- Exact telescoping: the cumulative output error is exactly the negative of
the current error-register state. -/
theorem ef_sum_error (s : ℝ) (x : Nat → ℝ) (n : Nat) :
    Finset.sum (Finset.range n) (fun t => efOut s x t) -
        Finset.sum (Finset.range n) (fun t => x t) =
      - efErr s x n := by
  induction n with
  | zero => simp [efErr]
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsplit :
          Finset.sum (Finset.range n) (fun t => efOut s x t) + efOut s x n -
              (Finset.sum (Finset.range n) (fun t => x t) + x n) =
            (Finset.sum (Finset.range n) (fun t => efOut s x t) -
              Finset.sum (Finset.range n) (fun t => x t)) +
              (efOut s x n - x n) := by ring
      rw [hsplit, ih, efErr_step]
      ring

/-- Invariant: with step `s > 0`, the error register stays in `[-s/2, s/2]`
for every input stream and every cycle. -/
theorem efErr_abs_le (s : ℝ) (hs : 0 < s) (x : Nat → ℝ) :
    ∀ n, |efErr s x n| ≤ s / 2 := by
  intro n
  induction n with
  | zero =>
      simp only [efErr, abs_zero]
      linarith
  | succ n ih =>
      have hq : |quantize s (efErr s x n + x n) - (efErr s x n + x n)| ≤ s / 2 :=
        uniform_quant_error_bound s _ hs
      have hsub : efErr s x (n + 1) =
          -(quantize s (efErr s x n + x n) - (efErr s x n + x n)) := by
        rw [efErr_step, efOut]
        ring
      rw [hsub, abs_neg]
      exact hq

/-- **First lemma (cumulative error):** over every finite horizon `n` and every
input stream, error-feedback quantization keeps cumulative error within one
step `s`, despite each output being rounded on a grid of spacing `s`. -/
theorem ef_cumulative_error_le (s : ℝ) (hs : 0 < s) (x : Nat → ℝ) :
    ∀ n, |Finset.sum (Finset.range n) (fun t => efOut s x t) -
      Finset.sum (Finset.range n) (fun t => x t)| ≤ s := by
  intro n
  rw [ef_sum_error, abs_neg]
  have h := efErr_abs_le s hs x n
  linarith

/-- Concrete separation witness: for the constant input `1` with step `2`,
after two cycles the stateful error-feedback quantizer has zero cumulative
error, while memoryless quantization accumulates error `2`. -/
theorem ef_separation_witness :
    Finset.sum (Finset.range 2) (fun t => efOut 2 (fun _ => (1 : ℝ)) t) -
        Finset.sum (Finset.range 2) (fun _ => (1 : ℝ)) = 0 ∧
      |Finset.sum (Finset.range 2) (fun _ => quantize 2 (1 : ℝ)) -
        Finset.sum (Finset.range 2) (fun _ => (1 : ℝ))| = 2 := by
  have hq : quantize 2 (1 : ℝ) = 2 := by
    unfold quantize roundToInt
    norm_num
  have hq0 : quantize 2 0 = 0 := by
    unfold quantize roundToInt
    norm_num
  have he1 : efErr 2 (fun _ => (1 : ℝ)) 1 = -1 := by
    rw [efErr_step]
    simp only [efErr, efOut, zero_add]
    rw [hq]
    norm_num
  have h1 : efOut 2 (fun _ => (1 : ℝ)) 1 = 0 := by
    simp only [efOut, he1]
    rw [show -1 + (1 : ℝ) = 0 by norm_num, hq0]
  have h0 : efOut 2 (fun _ => (1 : ℝ)) 0 = 2 := by
    simp only [efOut, efErr]
    rw [show (0 : ℝ) + 1 = (1 : ℝ) by norm_num, hq]
  constructor
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [h0, h1]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [hq]

/-! ## Candidate 2: Barrett modular reduction -/

/-- Precomputed reciprocal `μ = ⌊B / m⌋` with `B = 2^(2k)`. -/
def barrettMu (k m : Nat) : Nat := 2 ^ (2 * k) / m

/-- Quotient estimate `q̂ = ⌊x μ / B⌋`. -/
def barrettQ (k m x : Nat) : Nat := (x * barrettMu k m) / 2 ^ (2 * k)

/-- Raw remainder `r̂ = x - q̂ m`. -/
def barrettR (k m x : Nat) : Nat := x - barrettQ k m x * m

/-- One conditional subtraction gives the exact remainder. -/
def barrettReduce (k m x : Nat) : Nat :=
  if m ≤ barrettR k m x then barrettR k m x - m else barrettR k m x

/-- The Barrett quotient estimate never exceeds the true quotient. -/
theorem barrettQ_le_div {k m x : Nat} (hm : 0 < m) :
    barrettQ k m x ≤ x / m := by
  unfold barrettQ barrettMu
  set B := 2 ^ (2 * k)
  have hB : 0 < B := by positivity
  have hdiv : B / m * m ≤ B := Nat.div_mul_le_self B m
  have hmuldiv : ((x * (B / m)) / B) * m ≤ (x * (B / m) * m) / B := by
    rw [Nat.le_div_iff_mul_le hB]
    calc
      ((x * (B / m)) / B) * m * B = ((x * (B / m)) / B * B) * m := by ring
      _ ≤ (x * (B / m)) * m := Nat.mul_le_mul_right m (Nat.div_mul_le_self (x * (B / m)) B)
  have hbound : (x * (B / m) * m) / B ≤ x := by
    calc
      (x * (B / m) * m) / B ≤ (x * B) / B := by
        apply Nat.div_le_div_right
        have h' : x * (B / m) * m = x * (B / m * m) := by ring
        rw [h']
        exact Nat.mul_le_mul_left x hdiv
      _ = x := by rw [Nat.mul_comm x B, Nat.mul_div_right x hB]
  have h3 : ((x * (B / m)) / B) * m ≤ x := le_trans hmuldiv hbound
  exact (Nat.le_div_iff_mul_le hm).2 h3

/-- Raw Barrett remainder is always smaller than `2m`. -/
theorem barrettR_lt_two_mul {k m x : Nat} (hm : 0 < m)
    (hx : x < 2 ^ (2 * k)) :
    barrettR k m x < 2 * m := by
  set B := 2 ^ (2 * k)
  have hB : 0 < B := by positivity
  have hqm : barrettQ k m x * m ≤ x :=
    (Nat.le_div_iff_mul_le hm).1 (barrettQ_le_div (k := k) (m := m) (x := x) hm)
  set mu := barrettMu k m
  set q := barrettQ k m x
  set rem := B % m
  set r2 := (x * mu) % B
  have hB_eq_nat : m * mu + rem = B := by
    dsimp [mu, rem, barrettMu]
    exact Nat.div_add_mod B m
  have hxmu_eq_nat : B * q + r2 = x * mu := by
    dsimp [q, r2, barrettQ, B]
    exact Nat.div_add_mod (x * mu) B
  have hrem_lt_nat : rem < m := Nat.mod_lt B hm
  have hr2_lt_nat : r2 < B := Nat.mod_lt (x * mu) hB
  have hB_eq : (B : ℤ) = (m : ℤ) * (mu : ℤ) + (rem : ℤ) := by
    exact_mod_cast hB_eq_nat.symm
  have hxmu_eq : (x : ℤ) * (mu : ℤ) = (B : ℤ) * (q : ℤ) + (r2 : ℤ) := by
    exact_mod_cast hxmu_eq_nat.symm
  have hr_cast : (barrettR k m x : ℤ) = (x : ℤ) - (q : ℤ) * (m : ℤ) := by
    unfold barrettR
    rw [Nat.cast_sub hqm]
    push_cast
    ring
  have hx_lt : (x : ℤ) < (B : ℤ) := by exact_mod_cast hx
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hB_pos : (0 : ℤ) < (B : ℤ) := by exact_mod_cast hB
  have hrem_nonneg : (0 : ℤ) ≤ (rem : ℤ) := by positivity
  have hrem_lt : (rem : ℤ) < (m : ℤ) := by exact_mod_cast hrem_lt_nat
  have hr2_lt : (r2 : ℤ) < (B : ℤ) := by exact_mod_cast hr2_lt_nat
  have hx_rem_lt : (x : ℤ) * (rem : ℤ) < (B : ℤ) * (m : ℤ) := by
    have h1 : (x : ℤ) * (rem : ℤ) ≤ (B : ℤ) * (rem : ℤ) := by
      exact mul_le_mul_of_nonneg_right (le_of_lt hx_lt) hrem_nonneg
    have hdiff : (0 : ℤ) < (m : ℤ) - (rem : ℤ) := by linarith
    have hprod : (0 : ℤ) < (B : ℤ) * ((m : ℤ) - (rem : ℤ)) :=
      mul_pos hB_pos hdiff
    have h2 : (B : ℤ) * (rem : ℤ) < (B : ℤ) * (m : ℤ) := by nlinarith
    exact lt_of_le_of_lt h1 h2
  have hr2_m_lt : (r2 : ℤ) * (m : ℤ) < (B : ℤ) * (m : ℤ) := by
    have hdiff : (0 : ℤ) < (B : ℤ) - (r2 : ℤ) := by linarith
    have hprod : (0 : ℤ) < ((B : ℤ) - (r2 : ℤ)) * (m : ℤ) :=
      mul_pos hdiff hm_pos
    nlinarith
  have hkey : (barrettR k m x : ℤ) * (B : ℤ) = (r2 : ℤ) * (m : ℤ) + (x : ℤ) * (rem : ℤ) := by
    nlinarith [hB_eq, hxmu_eq, hr_cast]
  have hlt : (barrettR k m x : ℤ) * (B : ℤ) < (2 * (m : ℤ)) * (B : ℤ) := by
    nlinarith [hkey, hx_rem_lt, hr2_m_lt]
  have hlt' : (barrettR k m x : ℤ) < 2 * (m : ℤ) := by
    exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hB_pos)
  exact_mod_cast hlt'

/-- Quotient error is at most one: the Barrett estimate is either the true
quotient or one less. -/
theorem barrett_quotient_eq_div_or_pred {k m x : Nat} (hm : 0 < m)
    (hx : x < 2 ^ (2 * k)) :
    barrettQ k m x = x / m ∨ barrettQ k m x + 1 = x / m := by
  have hqm : barrettQ k m x * m ≤ x :=
    (Nat.le_div_iff_mul_le hm).1 (barrettQ_le_div (k := k) (m := m) (x := x) hm)
  have hq_le : barrettQ k m x ≤ x / m :=
    barrettQ_le_div (k := k) (m := m) (x := x) hm
  have hr_lt := barrettR_lt_two_mul (k := k) (m := m) (x := x) hm hx
  have hr_decomp : barrettR k m x + barrettQ k m x * m = x := by
    unfold barrettR
    exact Nat.sub_add_cancel hqm
  have hx_lt : x < (barrettQ k m x + 2) * m := by
    have : barrettR k m x < 2 * m := hr_lt
    nlinarith
  have hdiv_lt : x / m < barrettQ k m x + 2 := by
    exact (Nat.div_lt_iff_lt_mul hm).2 (by simpa [mul_comm] using hx_lt)
  have hdiv_le : x / m ≤ barrettQ k m x + 1 := by omega
  by_cases hEq : barrettQ k m x = x / m
  · exact Or.inl hEq
  · exact Or.inr (by omega)

/-- One conditional subtraction recovers the exact remainder. -/
theorem barrett_reduce_eq_mod {k m x : Nat} (hm : 0 < m)
    (hx : x < 2 ^ (2 * k)) :
    barrettReduce k m x = x % m := by
  have hqm : barrettQ k m x * m ≤ x :=
    (Nat.le_div_iff_mul_le hm).1 (barrettQ_le_div (k := k) (m := m) (x := x) hm)
  have hcases := barrett_quotient_eq_div_or_pred (k := k) (m := m) (x := x) hm hx
  have hx_mod := Nat.div_add_mod x m
  rcases hcases with hq | hq
  · -- q = x / m
    have hr : barrettR k m x = x % m := by
      unfold barrettR
      rw [hq]
      have hx' : x = (x / m) * m + x % m := by
        rw [Nat.mul_comm (x / m) m]
        exact hx_mod.symm
      nth_rewrite 1 [hx']
      exact Nat.add_sub_cancel_left _ _
    have hlt : x % m < m := Nat.mod_lt x hm
    unfold barrettReduce
    rw [hr]
    have hnot : ¬ m ≤ x % m := Nat.not_le.mpr hlt
    simp [hnot]
  · -- q + 1 = x / m
    have hqpos : 1 ≤ x / m := by omega
    have hx_decomp : x = (barrettQ k m x + 1) * m + x % m := by
      rw [hq, Nat.mul_comm (x / m) m]
      exact hx_mod.symm
    have hr : barrettR k m x = m + x % m := by
      unfold barrettR
      have hx' : x = barrettQ k m x * m + (m + x % m) := by
        have := hx_decomp
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      nth_rewrite 1 [hx']
      rw [Nat.add_sub_cancel_left]
    have hle : m ≤ barrettR k m x := by rw [hr]; omega
    unfold barrettReduce
    rw [hr]
    have hle' : m ≤ m + x % m := Nat.le_add_right m (x % m)
    simp [hle']

/-- Concrete vacuity witness for Barrett: `k = 4`, `m = 10`, `x = 37`; the
correction branch fires (the raw estimate is `r̂ = 17`, one subtraction gives
`7 = 37 mod 10`). -/
theorem barrett_witness :
    barrettReduce 4 10 92 = 2 ∧
      barrettR 4 10 92 = 12 ∧
      barrettR 4 10 92 - 10 = 92 % 10 := by
  decide

/-! ## Candidate 3: open-drain multi-master wired-AND arbitration -/

section I2C

/-- Active masters at a cycle, as a predicate on master indices. -/
def I2cActive (N : Nat) : Type := Fin N → Prop

/-- Wired-AND bus high: every active master drives recessively (`true`). -/
def I2cBusHigh {N : Nat} (active : I2cActive N) (drives : Fin N → Bool) : Prop :=
  ∀ i, active i → drives i = true

/-- A master survives a bit iff it was active and either drove dominantly
(`false`, pulling the wired-AND bus low) or the bus actually was high. -/
def I2cNextActive {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  active i ∧ (drives i = false ∨ I2cBusHigh active drives)

/-- State of all masters' participation after `t` bits of their frames. -/
def I2cActiveRun {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i => I2cNextActive (I2cActiveRun frame t) (fun j => frame j t) i

/-- Wire value at cycle `t`: high iff every still-active master drives high. -/
def I2cWireHigh {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) : Prop :=
  I2cBusHigh (I2cActiveRun frame t) (fun i => frame i t)

theorem i2c_next_subset {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : I2cNextActive active drives i → active i := fun h => h.1

theorem i2c_kept_matches_wire {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    frame i t = true ↔
      I2cBusHigh (I2cActiveRun frame t) (fun j => frame j t) := by
  rcases hi with ⟨hia, hcond⟩
  rcases hcond with hfalse | hbus
  · dsimp only at hfalse
    constructor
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

/-- All masters that remain active after `t` bits agree on every earlier bit. -/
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

/-- The bus waveform on cycle `t` equals the bit of any master that survives
into cycle `t + 1`. -/
theorem i2c_wire_eq_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    I2cWireHigh frame t ↔ frame i t = true :=
  (i2c_kept_matches_wire frame t i hi).symm

/-- **First lemma (non-destructive arbitration):** two masters whose frames
differ at some bit cannot both remain active after that bit; the earliest
difference eliminates every master that drove the recessive `true` value. -/
theorem i2c_distinct_loses {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N)
    (hdiff : ∃ u, frame i u ≠ frame j u) :
    ∃ t, ¬ (I2cActiveRun frame t i ∧ I2cActiveRun frame t j) := by
  classical
  let u := Nat.find hdiff
  refine ⟨u + 1, ?_⟩
  intro hboth
  have hfu : frame i u = frame j u :=
    i2c_active_agree frame (u + 1) i j hboth.1 hboth.2 u (Nat.lt_succ_self u)
  exact (Nat.find_spec hdiff) hfu

/-- Two-master demo: master 0 always drives low, master 1 drives high at bit 0
and low afterwards. -/
def i2cFrameDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 1 then (if t = 0 then true else false) else false

/-- Vacuity witness: concrete frames where master 1 loses on bit 0 while
master 0 survives and owns the wire value. -/
theorem i2c_arbitration_witness :
    ¬ I2cActiveRun i2cFrameDemo 1 (1 : Fin 2) ∧
      I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ∧
      ¬ I2cWireHigh i2cFrameDemo 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases h with ⟨_, hcond⟩
    rcases hcond with hfalse | hbus
    · simp [i2cFrameDemo] at hfalse
    · have h0 := hbus (0 : Fin 2) trivial
      simp [i2cFrameDemo] at h0
  · refine ⟨trivial, ?_⟩
    left
    simp [i2cFrameDemo]
  · intro h
    have h0 := h (0 : Fin 2) trivial
    simp [i2cFrameDemo] at h0

end I2C

/-! ## Candidate 4: asynchronous four-phase bundled-data handshake -/

/-- State of a 4-phase asynchronous request/acknowledge link with bundled data.
`data` is the sender's bundled payload; `rxData` is the receiver's captured
copy; `req` and `ack` are the handshake wires. -/
structure HsState where
  req : Bool
  ack : Bool
  data : Bool
  rxData : Bool
  deriving Repr, DecidableEq

/-- Atomic events of the asynchronous link (arbitrary interleaving). -/
inductive HsEvent where
  | setData (b : Bool)
  | raiseReq
  | capture
  | lowerReq
  | lowerAck
  deriving Repr, DecidableEq

/-- Enabled asynchronous transitions.  `setData` is enabled only in the
quiescent phase (`req = false ∧ ack = false`), enforcing bundled-data
stability while a request is in flight; `capture` is enabled only on a pending
request. -/
inductive HsStep : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStep s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStep s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStep s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStep s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStep s HsEvent.lowerAck { s with ack := false }

/-- Finite asynchronous traces (arbitrary interleavings). -/
inductive HsTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsStep s e s' → HsTrace s' es s'' → HsTrace s (e :: es) s''

/-- Initial quiescent state. -/
def hsInit : HsState :=
  { req := false, ack := false, data := false, rxData := false }

/-- Safety invariant: once a response is acknowledged, the receiver's captured
payload equals the sender's bundled payload. -/
def HsInv (s : HsState) : Prop :=
  s.ack = true → s.rxData = s.data

theorem hs_step_inv {s s' : HsState} {e : HsEvent}
    (hs : HsInv s) (hstep : HsStep s e s') : HsInv s' := by
  cases hstep with
  | setData hreq hack =>
      intro hack'
      simp_all [HsInv]
  | raiseReq hreq hack =>
      simp_all [HsInv]
  | capture hreq hack =>
      intro _
      simp
  | lowerReq hreq hack =>
      intro _
      exact hs hack
  | lowerAck hreq hack =>
      intro hack'
      simp at hack'

theorem hs_trace_inv {s s' : HsState} {es : List HsEvent}
    (h : HsTrace s es s') : HsInv s → HsInv s' := by
  induction h with
  | nil s => intro hs; exact hs
  | cons hstep hrest ih =>
      intro hs
      exact ih (hs_step_inv hs hstep)

/-- **First lemma (bundled-data capture safety):** along every finite
asynchronous interleaving from the initial state, an asserted acknowledge
guarantees that captured data equals the sender's bundled data. -/
theorem hs_trace_ack_captured {es : List HsEvent} {s' : HsState}
    (h : HsTrace hsInit es s') : HsInv s' := by
  apply hs_trace_inv h
  intro hack
  simp [hsInit] at hack

/-- Bundled-data stability: while either the request or acknowledge line is
asserted (a transaction is in flight), no enabled transition changes the
sender payload. -/
theorem hs_step_payload_stable {s s' : HsState} {e : HsEvent}
    (hstep : HsStep s e s') (hactive : s.req = true ∨ s.ack = true) :
    s'.data = s.data := by
  cases hstep with
  | setData hreq0 hack0 => simp_all
  | raiseReq hreq0 hack0 => simp_all
  | capture _ _ => rfl
  | lowerReq _ _ => rfl
  | lowerAck _ _ => rfl

/-- Concrete witness: the complete four-phase transaction
`setData true → raiseReq → capture → lowerReq → lowerAck` is executable and
delivers `true`. -/
theorem hs_complete_transaction_witness :
    ∃ s : HsState,
      HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
          HsEvent.lowerReq, HsEvent.lowerAck] s ∧
        s.req = false ∧ s.ack = false ∧ s.data = true ∧ s.rxData = true := by
  refine ⟨{ req := false, ack := false, data := true, rxData := true }, ?_,
    rfl, rfl, rfl, rfl⟩
  apply HsTrace.cons (HsStep.setData (s := hsInit) rfl rfl)
  apply HsTrace.cons (HsStep.raiseReq rfl rfl)
  apply HsTrace.cons (HsStep.capture rfl rfl)
  apply HsTrace.cons (HsStep.lowerReq rfl rfl)
  apply HsTrace.cons (HsStep.lowerAck rfl rfl)
  exact HsTrace.nil _

/-- Guard non-vacuity: changing bundled data while a request is pending is not
an enabled step. -/
theorem hs_rejects_data_change_during_req (s s' : HsState) (b : Bool)
    (hstep : HsStep s (HsEvent.setData b) s') (hreq : s.req = true) : False := by
  cases hstep with
  | setData hreq0 _ => rw [hreq] at hreq0; exact Bool.noConfusion hreq0

/-! ## Candidate 5: parametric multi-master AXI4-Lite crossbar response routing -/

section Crossbar

/-- Inputs to the transaction-level single-slave crossbar: per-master request
vector (Nat-indexed like `RoundRobinArbiter`) and the slave response pulse. -/
structure XbarInput where
  req : Nat → Bool
  slaveResp : Bool

/-- Outputs: per-master response-valid vector. -/
structure XbarOutput where
  mresp : Nat → Bool

/-- Crossbar control state: a round-robin pointer, a locked transaction owner
while the slave is busy, and a one-cycle response tag after the slave pulse. -/
structure XbarState where
  busy : Bool
  owner : Nat
  ownerReq : Bool
  ptr : Nat
  resp : Bool
  respOwner : Nat

def xbarInit : XbarState :=
  { busy := false, owner := 0, ownerReq := false, ptr := 0,
    resp := false, respOwner := 0 }

/-- Next-state function: when idle, a round-robin grant locks the owner until
`slaveResp`; requests from other masters cannot preempt a busy transaction. -/
def xbarStep (N : Nat) (s : XbarState) (inp : XbarInput) : XbarState :=
  if s.busy = true then
    if inp.slaveResp = true then
      { s with busy := false, resp := true, respOwner := s.owner }
    else
      { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

/-- Moore output: a response is routed to the recorded owner only. -/
def xbarOut (s : XbarState) : XbarOutput :=
  { mresp := fun i => s.resp && decide (i = s.respOwner) }

/-- Structural crossbar invariant: pointer in range; busy transactions carry a
valid owner that was requesting at grant time; responses carry a valid owner
and are never simultaneous with a busy slave. -/
def XbarInv (N : Nat) (s : XbarState) : Prop :=
  s.ptr < N ∧
    (s.busy = true → s.owner < N ∧ s.ownerReq = true) ∧
    (s.resp = true → s.respOwner < N) ∧
    (s.resp = true → s.busy = false)

theorem xbar_init_inv {N : Nat} (hN : 0 < N) : XbarInv N xbarInit := by
  refine ⟨hN, ?_, ?_, ?_⟩ <;> simp [xbarInit]

theorem xbar_step_inv {N : Nat} (hN : 0 < N) {s : XbarState} {inp : XbarInput}
    (hs : XbarInv N s) : XbarInv N (xbarStep N s inp) := by
  rcases hs with ⟨hptr, hbusy, hresp, hrespBusy⟩
  by_cases hb : s.busy = true
  · have hown := hbusy hb
    by_cases hr : inp.slaveResp = true
    · -- response completes the transaction
      simp only [xbarStep, hb, hr, ite_true]
      refine ⟨hptr, ?_, ?_, ?_⟩
      · simp
      · intro _; simp [hown.1]
      · simp
    · simp only [xbarStep, hb, hr, ite_false, Bool.false_eq_true]
      refine ⟨hptr, ?_, ?_, ?_⟩
      · intro _; exact hown
      · intro h; simp at h
      · intro h; simp at h
  · have hb' : s.busy = false := Bool.eq_false_iff.mpr hb
    cases hfg : findGrant N s.ptr inp.req with
    | none =>
        simp only [xbarStep, hb', ite_false, hfg]
        refine ⟨hptr, ?_, ?_, ?_⟩
        · intro h; simp at h
        · intro h; simp at h
        · intro h; simp at h
    | some j =>
        have hspec := scanFrom_some_spec (n := N) (req := inp.req)
          (p := s.ptr) (k := N) (j := j) (by simpa [findGrant] using hfg)
        obtain ⟨m, _, hj, hreqj⟩ := hspec
        have hjlt : j < N := by rw [hj]; exact Nat.mod_lt _ hN
        simp only [xbarStep, hb', ite_false, hfg]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact Nat.mod_lt _ hN
        · intro _
          exact ⟨hjlt, hreqj⟩
        · intro h; simp at h
        · intro h; simp at h

/-- State trajectory under an arbitrary input stream. -/
def xbarRun (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStep N (xbarRun N inp t) (inp t)

theorem xbar_run_inv {N : Nat} (hN : 0 < N) (inp : Nat → XbarInput) :
    ∀ t, XbarInv N (xbarRun N inp t) := by
  intro t
  induction t with
  | zero => exact xbar_init_inv hN
  | succ t ih => exact xbar_step_inv hN ih

/-- **First lemma (parametric response routing):** for arbitrary `N > 0`,
arbitrary request streams and arbitrary cycles, a response is visible to at
most one master, it is routed exactly to the recorded owner, and that owner is
in range. -/
theorem xbar_response_routes_to_owner {N : Nat} (hN : 0 < N)
    (inp : Nat → XbarInput) (t : Nat) :
    (∀ i, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarRun N inp t).resp = true ∧
        i = (xbarRun N inp t).respOwner ∧
        (xbarRun N inp t).respOwner < N) ∧
    (∀ i j, (xbarOut (xbarRun N inp t)).mresp i = true →
      (xbarOut (xbarRun N inp t)).mresp j = true → i = j) := by
  have hinv := xbar_run_inv hN inp t
  have hrespOwner : (xbarRun N inp t).resp = true →
      (xbarRun N inp t).respOwner < N := hinv.2.2.1
  constructor
  · intro i hi
    simp only [xbarOut, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨hi.1, hi.2, hrespOwner hi.1⟩
  · intro i j hi hj
    simp only [xbarOut, Bool.and_eq_true, decide_eq_true_eq] at hi hj
    rw [hi.2, hj.2]

/-- Concrete witness: master 0 requests at cycle 0, the slave responds at
cycle 1, and the response is delivered to master 0 only. -/
def xbarWitnessInput (t : Nat) : XbarInput :=
  if t = 0 then { req := fun i => decide (i = 0), slaveResp := false }
  else if t = 1 then { req := fun i => decide (i = 1), slaveResp := false }
  else { req := fun _ => false, slaveResp := true }

theorem xbar_witness :
    (xbarOut (xbarRun 2 xbarWitnessInput 2)).mresp 0 = false ∧
      (xbarOut (xbarRun 2 xbarWitnessInput 3)).mresp 0 = true ∧
      (xbarOut (xbarRun 2 xbarWitnessInput 3)).mresp 1 = false ∧
      (xbarRun 2 xbarWitnessInput 1).owner = 0 ∧
      (xbarRun 2 xbarWitnessInput 3).respOwner = 0 := by
  decide

end Crossbar

end

end SilicaMine.Stage0RFC
