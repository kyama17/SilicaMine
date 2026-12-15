import SilicaMine.Spec.XSramUninit

/-!
# Vacuity witnesses for `x-sram-uninit` (issue #89)

Concrete `D = 2` instantiations (cells `0` and `1`):

* the frozen non-vacuity witness `memUninit_nonvacuous`: a cycle-0 write to
  cell `0` initializes only the target (`reg = .one`, `underRst = false`) while
  clean neighbour cell `1` stays uninitialized (`reg = .x`, `underRst = true`);
* multi-cycle unwritten-cell persistence at cell `1` to cycle `1 + l` while
  cell `0` is written every cycle (`memUninit_unwritten_persists`);
* initialized-flag monotonicity from cycle 1 (`memUninit_initialized_monotone`),
  while overwriting `reg` never reasserts `underRst`;
* the headline witness stream `memUninitStream 0`: cell `0` stays `.x` with
  `underRst = true` through cycle `1 + l`, the transported ideal observes 0 at
  cycle 1, and `LatencyRefines` fails at `ε = 1 / 2`.

This file contains concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- Repeated asserted writes to the *other* address `0`, read at `1`. -/
def w2UninitOtherWriteStream : Nat → SRAMInput 2 := fun _ =>
  { waddr := 0, raddr := 1, we := .one, re := .zero, din := .one }

/-- A later write to cell `0` with arbitrary data; must not reassert flags. -/
def w2UninitSelfWrite : SRAMInput 2 :=
  { waddr := 0, raddr := 1, we := .one, re := .zero, din := .zero }

/-- A no-write read-only cycle. -/
def w2UninitRead : SRAMInput 2 :=
  { waddr := 1, raddr := 1, we := .zero, re := .one, din := .one }

/-! ## D = 2 non-vacuity witness and target/neighbour separation -/

/-- The frozen non-vacuity witness itself: cycle-0 write initializes only
cell `0`, neighbour cell `1` stays uninitialized, ideal 0 at cell `0`, top 1
at cell `1` (gap 1). -/
example : ∃ inp : Nat → SRAMInput 2,
      ((memUninitCircuit 2).eval inp 1) 0 =
        { reg := .one, underRst := false, muxX := false } ∧
      ((memUninitCircuit 2).eval inp 1) 1 =
        { reg := .x, underRst := true, muxX := false } ∧
      xTopObs 0 (memFreeStreamSpec 0 false inp 1) = 0 ∧
      xTopObs 1 ((memUninitCircuit 2).eval inp 1) = 1 :=
  memUninit_nonvacuous

/-- The first lemma instantiated at `D = 2`: target cell 0 is initialized and
the clean neighbour cell 1 is preserved cell-for-cell. -/
example (s : XStateW 2) (i : SRAMInput 2) (hwe : i.we = .one) :
    memUninitStep s i i.waddr =
      { reg := i.din, underRst := false, muxX := false } ∧
    ∀ b : Fin 2, b ≠ i.waddr → memUninitStep s i b = s b :=
  memUninit_write_initializes_only_target 2 s i hwe

/-! ## Multi-cycle persistence of unwritten cell 1 (∀ l) -/

/-- Cell `1` is never written while cell `0` is written every cycle, so cell
`1` remains the exact initial uninitialized cell at cycle `1 + l` for every
`l`. -/
example (l : Nat) :
    ((memUninitCircuit 2).eval w2UninitOtherWriteStream (1 + l)) 1 =
      { reg := .x, underRst := true, muxX := false } := by
  apply memUninit_unwritten_persists 2 w2UninitOtherWriteStream (1 : Fin 2)
  intro t _
  right
  simp [w2UninitOtherWriteStream]

/-- The same under the explicit no-write witness stream. -/
example (l : Nat) :
    (((memUninitCircuit 2).eval (memUninitStream (0 : Fin 2)) (1 + l)) 0) =
      { reg := .x, underRst := true, muxX := false } :=
  memUninit_unwritten_persists 2 (memUninitStream 0) 0 (1 + l) (by
    intro t _
    left
    simp [memUninitStream])

/-! ## Initialized-flag monotonicity from cycle 1 (∀ k) -/

/-- After the cycle-0 write initializes cell 0, its `underRst` flag stays
`false` at cycle `1 + k` for every duration `k`. -/
example (k : Nat) :
    (((memUninitCircuit 2).eval w2UninitOtherWriteStream (1 + k)) 0).underRst = false := by
  have h1 : (((memUninitCircuit 2).eval w2UninitOtherWriteStream 1) 0).underRst = false := by
    simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit, memUninitStep,
      w2UninitOtherWriteStream]
  exact memUninit_initialized_monotone 2 w2UninitOtherWriteStream 0 1 k h1

/-- Flag/reg separation: a later write replaces cell 0's data (`.one` -> `.zero`)
but never reasserts its uninitialized flag. -/
example :
    (((memUninitCircuit 2).eval
        (fun n => if n = 1 then w2UninitSelfWrite else w2UninitOtherWriteStream n) 2) 0).reg = .zero ∧
    (((memUninitCircuit 2).eval
        (fun n => if n = 1 then w2UninitSelfWrite else w2UninitOtherWriteStream n) 2) 0).underRst = false := by
  constructor <;>
    simp [SeqCircuit.eval, SeqCircuit.run, memUninitCircuit, memUninitStep,
      w2UninitOtherWriteStream, w2UninitSelfWrite]

/-! ## Witness stream persistence and gap-1 headline instance -/

/-- On `memUninitStream 0` at `D = 2`, cell 0 stays `.x` with flag `true`
through cycle `1 + 4`. -/
example :
    (((memUninitCircuit 2).eval (memUninitStream (0 : Fin 2)) (1 + 4)) 0).reg = .x ∧
    (((memUninitCircuit 2).eval (memUninitStream (0 : Fin 2)) (1 + 4)) 0).underRst = true :=
  memUninitStream_uninit_at_eval 2 0 4

/-- Transported ideal observation at cycle 1 is 0 on the witness stream. -/
example :
    xTopObs (0 : Fin 2) (memFreeStreamSpec 0 false (memUninitStream 0) 1) = 0 :=
  memUninitStream_spec_zero 2 0

/-- The headline blind spot instantiates at `ε = 1 / 2`, shift `3`. -/
example : ¬ LatencyRefines (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3
    (memUninitCircuit 2) (memFreeStreamSpec (0 : Fin 2) false) :=
  memUninit_blocks_latencyRefines 2 0 3 (by norm_num)

end SilicaMine.Spec
