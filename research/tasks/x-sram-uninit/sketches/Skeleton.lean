import SilicaMine.Spec.XSramCollision

/-!
# G2 skeleton for `x-sram-uninit` (issue #89, candidate A1)

Status: **G2 typecheck sketch only — no G3 proof exists yet.** The frozen
signatures from `contract.json` are reproduced verbatim with intentionally
open `by sorry` bodies. This file lives outside `SilicaMine/` in
`research/tasks/x-sram-uninit/sketches/` so an open proof never pollutes the
production build; the closed module will be `SilicaMine.Spec.XSramUninit`
(Stage 3).

Frozen imports reused verbatim (never redefined): `SRAMInput`,
`sramToSkidInput`, `memFreeStreamSpec` (and its `memFreeStreamSpec_apply`
adapter leaf) from `SilicaMine.Spec.XSramCollision` (#87), and through it
`xTopObs`, `xFreeStreamSpec`, `xTopObs_reg_x_eq_one` (#73), `XState`,
`xReset`, `xDet` (#53), `XStateW` (#67), and `SeqCircuit` / `LatencyRefines`.

The R/W-collision branch of the seed's boundary is already owned by #87 and
is not re-claimed here. This task adds only the uninitialized-cell boundary:
per-cell `underRst` (uninitialized flag) separated from `reg` (data), sparse
write initializing only the target cell and clearing its flag, persistence of
unwritten cells under other-address accesses, and monotone persistence of the
initialized flag under arbitrary inputs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

/-- Frozen new sparse uninitialized-memory step over the cells `Fin D → XState`
(frozen `XStateW D`).  An asserted write (`we = .one`) initializes only the
target cell: it stores `din` in `reg`, clears the per-cell uninitialized flag
`underRst` to `false`, and clears `muxX`.  No asserted write is the identity
on every cell.  The cell flag is deliberately independent of `reg`: a later
write to an already-initialized cell replaces `reg` but can never reassert
`underRst`; an unwritten cell keeps both `reg = .x` and `underRst = true`. -/
def memUninitStep {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    Function.update s i.waddr
      { reg := i.din, underRst := false, muxX := false }
  else s

/-- Frozen uninitialized-memory circuit: every cell starts uninitialized
(`reg = .x`, `underRst = true`, the width image of frozen `xReset`), the
transition is `memUninitStep`, and the output is the cell array. -/
def memUninitCircuit (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := memUninitStep s i
  out s := s

/-- Frozen witness stream: every cycle is an all-known read/no-write access
to cell `a` with `din = .one`, so cell `a` is never initialized.  The
converted frozen ideal spec sees the known input bit `.one` at `a` at cycle 1
through `sramToSkidInput`, while the circuit keeps cell `a` uninitialized. -/
def memUninitStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun _ => { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

-- L1 first lemma: sparse write initializes only the target ------------------

/-- **First lemma.**  An asserted write initializes exactly the target cell:
the target becomes `{ reg := din, underRst := false, muxX := false }`, and
every clean neighbour `b ≠ waddr` is preserved cell-for-cell.  This is the
sparse target-only initialization and clean-neighbour preservation content. -/
theorem memUninit_write_initializes_only_target (D : Nat) (s : XStateW D)
    (i : SRAMInput D) (hwe : i.we = .one) :
    memUninitStep s i i.waddr =
      { reg := i.din, underRst := false, muxX := false } ∧
    ∀ b : Fin D, b ≠ i.waddr → memUninitStep s i b = s b := by
  sorry

-- L2 one-step off-target / no-write preservation -----------------------------

/-- A cell `a` is unchanged by one step whenever the access does not assert a
write to `a` (either no asserted write, or an asserted write to another
address). -/
theorem memUninit_step_preserves_other_cell (D : Nat) (s : XStateW D)
    (i : SRAMInput D) (a : Fin D) (h : i.we = .one → a ≠ i.waddr) :
    memUninitStep s i a = s a := by
  sorry

-- L3 multi-cycle persistence of unwritten cells ------------------------------

/-- Multi-cycle persistence of unwritten cells: if no cycle before `k` writes
to cell `a`, then at cycle `k` cell `a` is still exactly the initial
uninitialized cell `{ reg := .x, underRst := true, muxX := false }`.  Other
cells may be written arbitrarily; this holds for every such stream and every
`k` (`∀ k`). -/
theorem memUninit_unwritten_persists (D : Nat) (inp : Nat → SRAMInput D)
    (a : Fin D) (k : Nat)
    (hno : ∀ t, t < k → (inp t).we ≠ .one ∨ a ≠ (inp t).waddr) :
    ((memUninitCircuit D).eval inp k) a =
      { reg := .x, underRst := true, muxX := false } := by
  sorry

-- L4-L5 initialized-flag monotonicity ----------------------------------------

/-- One-step separation/monotonicity: an initialized cell (`underRst = false`)
stays initialized under any access, even if its data register is overwritten
by a later write with arbitrary `din`. -/
theorem memUninit_step_preserves_initialized (D : Nat) (s : XStateW D)
    (i : SRAMInput D) (a : Fin D) (h : (s a).underRst = false) :
    (memUninitStep s i a).underRst = false := by
  sorry

/-- Multi-cycle initialized-cell persistence: for every input stream, cell
`a`, start cycle `t` and duration `k`, once cell `a` is initialized at cycle
`t` (`underRst = false`) it remains initialized at cycle `t + k` (`∀ inp t k`).
The data register may change; only the initialization flag is monotone. -/
theorem memUninit_initialized_monotone (D : Nat) (inp : Nat → SRAMInput D)
    (a : Fin D) (t k : Nat)
    (h : ((memUninitCircuit D).eval inp t a).underRst = false) :
    ((memUninitCircuit D).eval inp (t + k) a).underRst = false := by
  sorry

-- L6 witness-stream state and spec companion --------------------------------

/-- On the no-write witness stream, cell `a` is still uninitialized at the
evaluation cycle `1 + l`: its data register is `.x` and its flag is `true`. -/
theorem memUninitStream_uninit_at_eval (D : Nat) (a : Fin D) (l : Nat) :
    (((memUninitCircuit D).eval (memUninitStream a) (1 + l)) a).reg = .x ∧
    (((memUninitCircuit D).eval (memUninitStream a) (1 + l)) a).underRst = true := by
  sorry

/-- The frozen transported X-free ideal observes a known bit at component `a`
at cycle 1 on the witness stream (`xTopObs = 0`), so the observation gap is
exactly 1. -/
theorem memUninitStream_spec_zero (D : Nat) (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memUninitStream a) 1) = 0 := by
  sorry

-- L7 vacuity witness at D = 2 -------------------------------------------------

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
  sorry

-- L8 headline -----------------------------------------------------------------

/-- **Uninitialized-memory blind spot.**  For every positive depth `D`, cell
`a`, shift `l` and `ε < 1`, `LatencyRefines` fails against the frozen
transported X-free ideal: on `memUninitStream a` the circuit observes 1 at
cell `a` at cycle `1 + l` (uninitialized `.x` cell persists), while the ideal
observes 0 at cycle 1, so the gap is exactly 1 and `1 ≤ ε` contradicts `hε`. -/
theorem memUninit_blocks_latencyRefines (D : Nat) [NeZero D] (a : Fin D) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs a) ε l (memUninitCircuit D) (memFreeStreamSpec a false) := by
  sorry

end SilicaMine.Spec.Skeleton
