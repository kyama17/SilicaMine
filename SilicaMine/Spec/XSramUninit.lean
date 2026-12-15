import SilicaMine.Spec.XSramCollision

/-!
# Uninitialized SRAM/array X: sparse target write and persistence (issue #89)

Additive artifact extension of the frozen stateful X detector (#53), its width
lift (#67), the latency blind spot (#73), and the SRAM read/write-collision
array (#87).  A sparse FourState memory array over `Fin D → XState` is added
in this module only: every cell starts uninitialized (`reg = .x`, per-cell
uninitialized flag `underRst = true`).  An asserted write (`we = .one`)
initializes only the target cell (`reg := din`, `underRst := false`,
`muxX := false`) via `Function.update`; no asserted write is the identity on
every cell.

The cell separates the uninitialized flag `underRst` from the data register
`reg`: a write clears the flag only at its target and preserves every clean
neighbour cell-for-cell; an unwritten cell persists as the exact initial
uninitialized cell under arbitrary other-address accesses for every cycle
(`memUninit_unwritten_persists`); an initialized cell's flag is monotone
under every input for every duration (`memUninit_initialized_monotone`).
Against the frozen transported X-free ideal on the explicit no-write stream
`memUninitStream a`, the uninitialized cell blocks every sub-unity
`LatencyRefines` claim with observation gap exactly 1.

The R-W-collision branch of the seed boundary is owned by merged #87
(`XSramCollision`) and is not claimed here.  `SRAMInput`, `sramToSkidInput`,
`memFreeStreamSpec`, `xTopObs`, `xFreeStreamSpec` and `xTopObs_reg_x_eq_one`
are frozen declarations imported verbatim and never redefined.  There is no
electrical SRAM timing, no read-data path beyond cell state (`out := id`), no
new pin, no cost API, and no mathematical novelty: REFORMALIZATION.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## New definitions (new module only) -/

/-- Sparse uninitialized-memory step over the cells `Fin D → XState` (frozen
`XStateW D`).  An asserted write (`we = .one`) initializes only the target
cell: it stores `din` in `reg`, clears the per-cell uninitialized flag
`underRst` to `false`, and clears `muxX`.  No asserted write is the identity
on every cell.  The flag is independent of `reg`: a later write to an
initialized cell replaces `reg` but can never reassert `underRst`; an
unwritten cell keeps both `reg = .x` and `underRst = true`. -/
def memUninitStep {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    Function.update s i.waddr
      { reg := i.din, underRst := false, muxX := false }
  else s

/-- Uninitialized-memory circuit: every cell starts uninitialized
(`reg = .x`, `underRst = true`, the width image of frozen `xReset`), the
transition is `memUninitStep`, and the output is the cell array. -/
def memUninitCircuit (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := memUninitStep s i
  out s := s

/-- Witness stream: every cycle is an all-known read/no-write access to cell
`a` with `din = .one`, so cell `a` is never initialized.  The converted
frozen ideal sees the known input bit `.one` at `a` at cycle 1 through
`sramToSkidInput`, while the circuit keeps cell `a` uninitialized. -/
def memUninitStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-! ## L1: sparse write initializes only the target -/

/-- **First lemma.**  An asserted write initializes exactly the target cell:
the target becomes `{ reg := din, underRst := false, muxX := false }`, and
every clean neighbour `b ≠ waddr` is preserved cell-for-cell. -/
theorem memUninit_write_initializes_only_target (D : Nat) (s : XStateW D)
    (i : SRAMInput D) (hwe : i.we = .one) :
    memUninitStep s i i.waddr =
      { reg := i.din, underRst := false, muxX := false } ∧
    ∀ b : Fin D, b ≠ i.waddr → memUninitStep s i b = s b := by
  constructor
  · simp [memUninitStep, hwe, Function.update_self]
  · intro b hb
    simp [memUninitStep, hwe, Function.update_of_ne hb]

/-! ## L2: one-step no-write / other-address preservation -/

/-- A cell `a` is unchanged by one step whenever the access does not assert a
write to `a` (either no asserted write, or an asserted write to another
address). -/
theorem memUninit_step_preserves_other_cell (D : Nat) (s : XStateW D)
    (i : SRAMInput D) (a : Fin D) (h : i.we = .one → a ≠ i.waddr) :
    memUninitStep s i a = s a := by
  by_cases hwe : i.we = .one
  · have hne : a ≠ i.waddr := h hwe
    simp [memUninitStep, hwe, Function.update_of_ne hne]
  · simp [memUninitStep, hwe]

/-! ## L3: multi-cycle persistence of unwritten cells -/

/-- Multi-cycle persistence of unwritten cells: if no cycle before `k` writes
to cell `a`, then at cycle `k` cell `a` is still exactly the initial
uninitialized cell `{ reg := .x, underRst := true, muxX := false }`.  Other
cells may be written arbitrarily; this holds for every stream and every `k`
(`∀ k`). -/
theorem memUninit_unwritten_persists (D : Nat) (inp : Nat → SRAMInput D)
    (a : Fin D) (k : Nat)
    (hno : ∀ t, t < k → (inp t).we ≠ .one ∨ a ≠ (inp t).waddr) :
    ((memUninitCircuit D).eval inp k) a =
      { reg := .x, underRst := true, muxX := false } := by
  induction k with
  | zero =>
      simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit]
  | succ k ih =>
      have hk : ∀ t, t < k → (inp t).we ≠ .one ∨ a ≠ (inp t).waddr :=
        fun t ht => hno t (Nat.lt_succ_of_lt ht)
      have hprior := ih hk
      have hlast := hno k (Nat.lt_succ_self k)
      have hpres : memUninitStep ((memUninitCircuit D).run inp k) (inp k) a =
          ((memUninitCircuit D).run inp k) a := by
        apply memUninit_step_preserves_other_cell D _ (inp k) a
        intro hwe
        cases hlast with
        | inl hne => exact absurd hwe hne
        | inr hneq => exact hneq
      have heval : ((memUninitCircuit D).eval inp (k + 1)) a =
          memUninitStep ((memUninitCircuit D).run inp k) (inp k) a := rfl
      have hprior' : ((memUninitCircuit D).run inp k) a =
          { reg := .x, underRst := true, muxX := false } := hprior
      rw [heval, hpres, hprior']

/-! ## L4-L5: initialized-flag monotonicity -/

/-- One-step separation/monotonicity: an initialized cell (`underRst = false`)
stays initialized under any access, even if its data register is overwritten
by a later write with arbitrary `din`. -/
theorem memUninit_step_preserves_initialized (D : Nat) (s : XStateW D)
    (i : SRAMInput D) (a : Fin D) (h : (s a).underRst = false) :
    (memUninitStep s i a).underRst = false := by
  by_cases hwe : i.we = .one
  · by_cases ha : a = i.waddr
    · subst ha
      simp [memUninitStep, hwe, Function.update_self]
    · simp [memUninitStep, hwe, Function.update_of_ne ha, h]
  · simp [memUninitStep, hwe, h]

/-- Multi-cycle initialized-cell persistence: for every input stream, cell
`a`, start cycle `t` and duration `k`, once cell `a` is initialized at cycle
`t` (`underRst = false`) it remains initialized at cycle `t + k` (`∀ inp t k`).
The data register may change; only the initialization flag is monotone. -/
theorem memUninit_initialized_monotone (D : Nat) (inp : Nat → SRAMInput D)
    (a : Fin D) (t k : Nat)
    (h : ((memUninitCircuit D).eval inp t a).underRst = false) :
    ((memUninitCircuit D).eval inp (t + k) a).underRst = false := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hprev := ih
      have hprev' : (((memUninitCircuit D).run inp (t + k)) a).underRst = false := by
        simpa [SeqCircuit.eval, memUninitCircuit] using hprev
      have hnext : (((memUninitCircuit D).eval inp (t + k + 1)) a).underRst = false := by
        simp only [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit]
        exact memUninit_step_preserves_initialized D _ (inp (t + k)) a hprev'
      have harith : t + (k + 1) = t + k + 1 := by omega
      rw [harith]
      exact hnext

/-! ## L6: witness-stream state and spec companion -/

/-- On the no-write witness stream, cell `a` is still uninitialized at the
evaluation cycle `1 + l`: its data register is `.x` and its flag is `true`. -/
theorem memUninitStream_uninit_at_eval (D : Nat) (a : Fin D) (l : Nat) :
    (((memUninitCircuit D).eval (memUninitStream a) (1 + l)) a).reg = .x ∧
    (((memUninitCircuit D).eval (memUninitStream a) (1 + l)) a).underRst = true := by
  have hno : ∀ t, t < 1 + l →
      ((memUninitStream a : Nat → SRAMInput D) t).we ≠ .one ∨
        a ≠ ((memUninitStream a : Nat → SRAMInput D) t).waddr := by
    intro t _
    left
    simp [memUninitStream]
  have h := memUninit_unwritten_persists D (memUninitStream a) a (1 + l) hno
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The frozen transported X-free ideal observes a known bit at component `a`
at cycle 1 on the witness stream (`xTopObs = 0`), so the observation gap is
exactly 1. -/
theorem memUninitStream_spec_zero (D : Nat) (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memUninitStream a) 1) = 0 := by
  simp [memFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet, sramToSkidInput,
    memUninitStream]

/-! ## L7: vacuity witness at D = 2 -/

/-- G4 vacuity witness at `D = 2`: a cycle-0 write to cell 0 initializes only
cell 0 (`reg = .one`, `underRst = false`), while clean neighbour cell 1 stays
uninitialized (`reg = .x`, `underRst = true`).  The transported frozen ideal
observes 0 at cell 0, and the uninitialized cell 1 is observed as top
(`xTopObs = 1`). -/
theorem memUninit_nonvacuous :
    ∃ inp : Nat → SRAMInput 2,
      ((memUninitCircuit 2).eval inp 1) 0 =
        { reg := .one, underRst := false, muxX := false } ∧
      ((memUninitCircuit 2).eval inp 1) 1 =
        { reg := .x, underRst := true, muxX := false } ∧
      xTopObs 0 (memFreeStreamSpec 0 false inp 1) = 0 ∧
      xTopObs 1 ((memUninitCircuit 2).eval inp 1) = 1 := by
  let inp : Nat → SRAMInput 2 := fun n =>
    if n = 0 then
      { waddr := 0, raddr := 1, we := .one, re := .zero, din := .one }
    else
      { waddr := 1, raddr := 1, we := .zero, re := .one, din := .one }
  refine ⟨inp, ?_, ?_, ?_, ?_⟩
  · simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit, memUninitStep, inp]
  · simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit, memUninitStep, inp]
  · simp [memFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet, sramToSkidInput, inp]
  · have h1 : (((memUninitCircuit 2).eval inp 1) 1).reg = .x := by
      simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit, memUninitStep, inp]
    exact xTopObs_reg_x_eq_one 1 _ h1

/-! ## L8: headline -/

/-- **Uninitialized-memory blind spot.**  For every positive depth `D`, cell
`a`, shift `l` and `ε < 1`, `LatencyRefines` fails against the frozen
transported X-free ideal: on `memUninitStream a` the circuit observes 1 at
cell `a` at cycle `1 + l` (uninitialized `.x` cell persists), while the ideal
observes 0 at cycle 1, so the gap is exactly 1 and `1 ≤ ε` contradicts `hε`. -/
theorem memUninit_blocks_latencyRefines (D : Nat) [NeZero D] (a : Fin D) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs a) ε l (memUninitCircuit D) (memFreeStreamSpec a false) := by
  intro h
  have hcirc : xTopObs a ((memUninitCircuit D).eval (memUninitStream a) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one a _ (memUninitStream_uninit_at_eval D a l).1
  have hspec : xTopObs a (memFreeStreamSpec a false (memUninitStream a) 1) = 0 :=
    memUninitStream_spec_zero D a
  have hle := h (memUninitStream a) 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec
