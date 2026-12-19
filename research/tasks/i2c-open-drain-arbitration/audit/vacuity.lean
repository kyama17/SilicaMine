import SilicaMine.Protocol.I2cArbitration

/-!
# Vacuity witnesses for `i2c-open-drain-arbitration` (issue #124)

Concrete, non-empty instantiations of the frozen contract witnesses (all on
concrete `N = 2` witness frames; no empty/`False` hypotheses):

* (a) `i2cFrameDemo` (master 0 always `false`; master 1 `true` at bit 0 then
  `false`) at cycle 1: master 1 drops out, master 0 survives, the active set is
  nonempty, cycle-0 wire is low, and explicit applications of
  `i2c_open_drain_prefix_characterization`, `i2c_active_iff_prefix_le`,
  `i2c_nonempty_active`, `i2c_wire_eq_prefix_min` and `i2c_arbitration_witness`
  are exhibited;
* (b) `i2cFrameHighDemo` (both high at bit 0; from bit 1 master 0 low and
  master 1 high) via `i2c_wire_high_witness`: cycle-0 wire high with both
  masters surviving into cycle 1, cycle-1 wire low, master 1 dropout at cycle
  2, master 0 survival at cycle 2, plus a headline instantiation at cycle 0;
* (c) concrete nonempty survivors for `N = 2` and `N = 3`, a concrete
  prefix-minimal survivor witness at the nontrivial cycle `t = 2` (prefix
  length 3), concrete unique-survivor and eventual-unique-survivor instances,
  and an explicit equal-prefix co-survival tie showing that equal-prefix
  masters legitimately both survive (uniqueness is modulo equal prefix).

`N = 0` is a vacuous edge (all quantifiers empty and `I2cBusHigh` vacuously
true); it is deliberately not used as positive evidence.  This file contains
concrete instantiations, not replacements for the proofs, and adds or weakens
no frozen definition.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Vacuity

open SilicaMine.Protocol.I2cArbitration

/-! ## (a) Low-wire dropout witness `i2cFrameDemo` at cycle 1 -/

example :
    (∀ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i ↔
      ∀ j : Fin 2, PrefixLe i2cFrameDemo i j 1) ∧
    (∃ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i) ∧
    ¬ I2cActiveRun i2cFrameDemo 1 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameDemo 0 :=
  i2c_arbitration_witness

example : ¬ I2cWireHigh i2cFrameDemo 0 :=
  i2c_arbitration_witness.2.2.2.2

example : I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) :=
  i2c_arbitration_witness.2.2.2.1

example : ¬ I2cActiveRun i2cFrameDemo 1 (1 : Fin 2) :=
  i2c_arbitration_witness.2.2.1

/-- Explicit generic headline instantiation on `i2cFrameDemo` at cycle 1. -/
example :
    (∀ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i ↔
      ∀ j : Fin 2, PrefixLe i2cFrameDemo i j 1) ∧
    (0 < 2 → ∃ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i) ∧
    (I2cWireHigh i2cFrameDemo 1 ↔
      ∀ i : Fin 2, I2cActiveRun i2cFrameDemo (1 + 1) i →
        i2cFrameDemo i 1 = true) ∧
    (0 < 2 → ∃ i : Fin 2,
      (∀ j : Fin 2, PrefixLe i2cFrameDemo i j (1 + 1)) ∧
      (I2cWireHigh i2cFrameDemo 1 ↔ i2cFrameDemo i 1 = true)) :=
  i2c_open_drain_prefix_characterization i2cFrameDemo 1

/-- Explicit generic prefix characterization at `t = 1`, master 0. -/
example : I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ↔
    ∀ j : Fin 2, PrefixLe i2cFrameDemo (0 : Fin 2) j 1 :=
  i2c_active_iff_prefix_le i2cFrameDemo 1 (0 : Fin 2)

/-- Explicit generic nonempty-survivor application at `N = 2 > 0`, cycle 1. -/
example : ∃ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i :=
  i2c_nonempty_active (by decide : 0 < 2) i2cFrameDemo 1

/-- Explicit generic prefix-min wire witness at `t = 0`. -/
example : ∃ i : Fin 2,
    (∀ j : Fin 2, PrefixLe i2cFrameDemo i j (0 + 1)) ∧
    (I2cWireHigh i2cFrameDemo 0 ↔ i2cFrameDemo i 0 = true) :=
  i2c_wire_eq_prefix_min (by decide : 0 < 2) i2cFrameDemo 0

/-! ## (b) High-wire witness `i2cFrameHighDemo` -/

example :
    I2cWireHigh i2cFrameHighDemo 0 ∧
    I2cActiveRun i2cFrameHighDemo 1 (0 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 1 (1 : Fin 2) ∧
    ¬ I2cActiveRun i2cFrameHighDemo 2 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 2 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameHighDemo 1 :=
  i2c_wire_high_witness

example : I2cWireHigh i2cFrameHighDemo 0 :=
  i2c_wire_high_witness.1

example : I2cActiveRun i2cFrameHighDemo 1 (0 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 1 (1 : Fin 2) :=
  ⟨i2c_wire_high_witness.2.1, i2c_wire_high_witness.2.2.1⟩

example : ¬ I2cActiveRun i2cFrameHighDemo 2 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 2 (0 : Fin 2) :=
  ⟨i2c_wire_high_witness.2.2.2.1, i2c_wire_high_witness.2.2.2.2.1⟩

example : ¬ I2cWireHigh i2cFrameHighDemo 1 :=
  i2c_wire_high_witness.2.2.2.2.2

/-- Generic headline instantiation on the high-wire witness at cycle 0. -/
example :
    (∀ i : Fin 2, I2cActiveRun i2cFrameHighDemo 0 i ↔
      ∀ j : Fin 2, PrefixLe i2cFrameHighDemo i j 0) ∧
    (0 < 2 → ∃ i : Fin 2, I2cActiveRun i2cFrameHighDemo 0 i) ∧
    (I2cWireHigh i2cFrameHighDemo 0 ↔
      ∀ i : Fin 2, I2cActiveRun i2cFrameHighDemo 1 i →
        i2cFrameHighDemo i 0 = true) ∧
    (0 < 2 → ∃ i : Fin 2,
      (∀ j : Fin 2, PrefixLe i2cFrameHighDemo i j (0 + 1)) ∧
      (I2cWireHigh i2cFrameHighDemo 0 ↔ i2cFrameHighDemo i 0 = true)) :=
  i2c_open_drain_prefix_characterization i2cFrameHighDemo 0

/-! ## (c) Concrete nonempty/prefix-min/unique/eventual/tie instances -/

/-- Concrete nonempty survivor instance at `N = 3 > 0`, cycle 4. -/
example : ∃ i : Fin 3, I2cActiveRun (fun (_ : Fin 3) (_ : Nat) => false) 4 i :=
  i2c_nonempty_active (by decide : 0 < 3)
    (fun (_ : Fin 3) (_ : Nat) => false) 4

/-- Concrete prefix-minimal survivor witness at the nontrivial cycle `t = 2`
(length-3 prefix). -/
example : ∃ i : Fin 2,
    (∀ j : Fin 2, PrefixLe i2cFrameDemo i j (2 + 1)) ∧
    (I2cWireHigh i2cFrameDemo 2 ↔ i2cFrameDemo i 2 = true) :=
  i2c_wire_eq_prefix_min (by decide : 0 < 2) i2cFrameDemo 2

private theorem fin2_cases_v (i : Fin 2) : i = 0 ∨ i = 1 := by
  have h := i.isLt
  by_cases h0 : i.val = 0
  · left; exact Fin.ext h0
  · right
    have h1 : i.val = 1 := by omega
    exact Fin.ext h1

/-- Concrete unique-survivor instance: master 0 is the unique prefix-minimal
master of `i2cFrameDemo` at cycle 1. -/
example : I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ∧
    ∀ j : Fin 2, I2cActiveRun i2cFrameDemo 1 j → j = (0 : Fin 2) := by
  apply i2c_unique_survivor i2cFrameDemo 1 (0 : Fin 2)
  · intro j
    rcases fin2_cases_v j with rfl | rfl
    · simp [PrefixLe, prefixCode, i2cFrameDemo]
    · simp [PrefixLe, prefixCode, i2cFrameDemo]
  · intro j hj
    rcases fin2_cases_v j with rfl | rfl
    · rfl
    · exfalso
      have hle := hj (0 : Fin 2)
      simp [PrefixLe, prefixCode, i2cFrameDemo] at hle

/-- Concrete pairwise-distinct `N = 2` frame (master 0 always low, master 1
always high) for the eventual unique survivor theorem. -/
private def demoDistinct (i : Fin 2) (_ : Nat) : Bool :=
  decide (i.val = 1)

private theorem demoDistinct_sep :
    ∀ i j : Fin 2, i ≠ j → ∃ u : Nat, demoDistinct i u ≠ demoDistinct j u := by
  intro i j hij
  refine ⟨0, ?_⟩
  have hlt_i := i.isLt
  have hlt_j := j.isLt
  have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
  cases hi : i.val with
  | zero =>
      have hj1 : j.val = 1 := by omega
      simp [demoDistinct, hi, hj1]
  | succ n =>
      have hi1 : i.val = 1 := by omega
      have hj0 : j.val = 0 := by omega
      simp [demoDistinct, hi1, hj0]

example : ∃ T : Nat, ∀ t : Nat, T ≤ t →
    ∃ i : Fin 2, I2cActiveRun demoDistinct t i ∧
      ∀ j : Fin 2, I2cActiveRun demoDistinct t j → j = i :=
  i2c_eventual_unique_survivor (by decide : 0 < 2) demoDistinct
    demoDistinct_sep

private theorem allTrueActive (n : Nat) (i : Fin 2) :
    I2cActiveRun (fun (_ : Fin 2) (_ : Nat) => true) n i := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, Or.inr (by intro j _; rfl)⟩

/-- Concrete equal-prefix tie: two identical all-high frames co-survive and
are mutually prefix-minimal (uniqueness is modulo equal prefix). -/
example :
    I2cActiveRun (fun (_ : Fin 2) (_ : Nat) => true) 2 (0 : Fin 2) ∧
    I2cActiveRun (fun (_ : Fin 2) (_ : Nat) => true) 2 (1 : Fin 2) ∧
    PrefixLe (fun (_ : Fin 2) (_ : Nat) => true) (0 : Fin 2) (1 : Fin 2) 2 ∧
    PrefixLe (fun (_ : Fin 2) (_ : Nat) => true) (1 : Fin 2) (0 : Fin 2) 2 :=
  ⟨allTrueActive 2 0, allTrueActive 2 1,
    by simp [PrefixLe, prefixCode], by simp [PrefixLe, prefixCode]⟩

end SilicaMine.Protocol.I2cArbitration.Vacuity
