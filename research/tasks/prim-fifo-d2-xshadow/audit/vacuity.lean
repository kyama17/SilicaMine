import SilicaMine.Spec.PrimFifoXShadow

/-!
# G4 vacuity witnesses for `prim-fifo-d2-xshadow` (issue #115)

Concrete witnesses required by `contract.json#acceptance.vacuity_witness`:

(a) a concrete `PrimFifoXShadowState` with `mem 0 0 = .x` and known
    pointers/under_rst whose asserted-reset step preserves the storage `.x`
    while setting the pinned `$adff` pointers/under_rst to ARST `00/00/1`;
(b) a concrete all-known state with every storage lane `.zero` whose reset
    step and deasserted step both remain `primFifoXShadowKnown`, exhibiting
    `underRst = .one` on reset and `underRst = .zero` on deasserted step;
(c) an explicit unknown-reset `.x` witness proving the conservative all-`.x`
    branch;
(d) the deasserted taint leaf (unknown `underRst`, `inValid = true`, not-full
    pointer pair, low pointer bit `.zero`) yielding `wptr 0 = .x`, plus the
    deasserted no-push storage hold and non-full push lane-0 overwrite
    witnesses.

All hypotheses are satisfiable and concrete; this file must compile with
exit 0.
-/

set_option autoImplicit false

namespace Vacuity

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- A concrete shadow state with an `.x` storage bit at lane 0 bit 0 and
known `$adff` fields (wptr/rptr `00`, `underRst = 0`). -/
private def xState : PrimFifoXShadowState :=
  { wptr := fun _ => .zero
    rptr := fun _ => .zero
    underRst := .zero
    mem := fun lane bit => if lane = 0 ∧ bit = 0 then .x else .one }

/-- A concrete all-known state with every storage lane `.zero`. -/
private def knownState : PrimFifoXShadowState :=
  { wptr := fun _ => .zero
    rptr := fun _ => .zero
    underRst := .zero
    mem := fun _ _ => .zero }

/-- All inputs idle: `inValid = false`, `outReady = false`. -/
private def idleInput : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0, outReady := false }

/-- A non-full push input with LSB 1. -/
private def pushInput : FifoInput (BitVec 8) :=
  { inValid := true, inData := 1, outReady := false }

/-- (a) Concrete `.x`-storage state preserved through asserted reset. -/
example : ∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
    s.mem 0 0 = .x ∧
      s.wptr = (fun _ : Fin 2 => FourState.zero) ∧
      s.rptr = (fun _ : Fin 2 => FourState.zero) ∧
      s.underRst = FourState.zero ∧
      (primFifoXShadowStep s .zero i).mem 0 0 = .x ∧
      (primFifoXShadowStep s .zero i).wptr =
        (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStep s .zero i).rptr =
        (fun _ : Fin 2 => FourState.zero) ∧
      (primFifoXShadowStep s .zero i).underRst = FourState.one := by
  have hx : xState.mem 0 0 = .x := by simp [xState]
  have h := primFifoXShadow_reset_keeps_storage_x xState idleInput 0 0 hx
  exact ⟨xState, idleInput, hx, rfl, rfl, rfl, h.1, h.2.1, h.2.2.1,
    h.2.2.2⟩

/-- (b) Concrete all-known state whose reset and deasserted steps stay
all-known, with `underRst = .one` after reset and `.zero` after deassert. -/
example : ∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
    primFifoXShadowKnown s ∧
      (∀ (lane : Fin 2) (bit : Fin 8), s.mem lane bit = FourState.zero) ∧
      primFifoXShadowKnown (primFifoXShadowStep s .zero i) ∧
      primFifoXShadowKnown (primFifoXShadowStep s .one i) ∧
      (primFifoXShadowStep s .zero i).underRst = FourState.one ∧
      (primFifoXShadowStep s .one i).underRst = FourState.zero := by
  refine ⟨knownState, idleInput, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [primFifoXShadowKnown, knownState]
  · intro lane bit
    simp [knownState]
  · simp [primFifoXShadowKnown, primFifoXShadowStep, primFifoD2WptrArst,
      primFifoD2RptrArst, primFifoD2UnderRstArst, knownState]
  · simp [primFifoXShadowKnown, primFifoXShadowStep, knownState, idleInput,
      primFifoBool4, primFifoInc2Vec, primFifoPlusTwoVec, primFifoEq2Vec,
      primFifoEq4, primFifoXor4, primFifoFin2Bit4, and4, or4, not4, mux4]
  · simp [primFifoXShadowStep, primFifoD2UnderRstArst, knownState]
  · simp [primFifoXShadowStep, knownState, idleInput]

/-- (c) Explicit unknown-reset `.x` witness: conservative all-`.x` branch. -/
example : ∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
    (primFifoXShadowStep s .x i).wptr =
        (fun _ : Fin 2 => FourState.x) ∧
      (primFifoXShadowStep s .x i).rptr =
        (fun _ : Fin 2 => FourState.x) ∧
      (primFifoXShadowStep s .x i).underRst = FourState.x ∧
      (primFifoXShadowStep s .x i).mem =
        (fun (_ : Fin 2) (_ : Fin 8) => FourState.x) := by
  have h := primFifoXShadow_unknown_reset_all_x xState .x idleInput
    (by decide : ¬ (FourState.x = .zero ∨ FourState.x = .one))
  exact ⟨xState, idleInput, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- (d1) Deasserted taint witness: unknown `underRst` taints a known `.zero`
pointer bit to `.x` through the frozen `mux4` control path. -/
example : ∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
    s.underRst = .x ∧ i.inValid = true ∧
      primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero ∧
      s.wptr 0 = .zero ∧
      (primFifoXShadowStep s .one i).wptr 0 = .x := by
  let s : PrimFifoXShadowState :=
    { wptr := fun _ => .zero
      rptr := fun _ => .zero
      underRst := .x
      mem := fun _ _ => .zero }
  let i : FifoInput (BitVec 8) :=
    { inValid := true, inData := 0, outReady := false }
  have hnotfull : primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero := by
    decide
  have h := primFifoXShadow_deasserted_underRstX_taints_wptr s i rfl rfl
    hnotfull rfl
  exact ⟨s, i, rfl, rfl, hnotfull, rfl, h⟩

/-- (d2) Deasserted no-push hold witness: `inValid = false` holds an `.x`
storage bit unchanged. -/
example : ∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
    s.mem 0 0 = .x ∧ i.inValid = false ∧
      (primFifoXShadowStep s .one i).mem 0 0 = .x := by
  have hx : xState.mem 0 0 = .x := by simp [xState]
  have h := primFifoXShadow_deasserted_no_push_holds_mem xState idleInput
    rfl 0 0
  refine ⟨xState, idleInput, hx, rfl, ?_⟩
  rw [h, hx]

/-- (d3) Deasserted push lane-0 overwrite witness: a non-full push with
`underRst = .zero` and low pointer bit `.zero` overwrites an `.x` storage
lane 0 with the known encoded input bit. -/
example : ∃ (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)),
    s.underRst = .zero ∧ i.inValid = true ∧
      primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr) = .zero ∧
      s.wptr 0 = .zero ∧ s.mem 0 0 = .x ∧
      (primFifoXShadowStep s .one i).mem 0 0 = FourState.one := by
  have hnotfull : primFifoEq2Vec xState.wptr
      (primFifoPlusTwoVec xState.rptr) = .zero := by
    decide
  have h := primFifoXShadow_deasserted_push_writes_lane0 xState pushInput
    rfl rfl hnotfull rfl 0
  have hbit : primFifoBool4 (pushInput.inData.getLsbD ((0 : Fin 8).val)) =
      FourState.one := by
    decide
  refine ⟨xState, pushInput, rfl, rfl, hnotfull, rfl, ?_, ?_⟩
  · simp [xState]
  · rw [h, hbit]

end Vacuity
