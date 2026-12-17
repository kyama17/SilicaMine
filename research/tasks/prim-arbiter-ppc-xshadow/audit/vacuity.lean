import SilicaMine.Spec.PrimArbiterPpcXShadow

/-!
# G4 vacuity witnesses for `prim-arbiter-ppc-xshadow` (issue #116)

Concrete witnesses required by `contract.json#acceptance.vacuity_witness`:

(a) the all-X mask + all-one request witness: asserted reset clears every lane
    to `.zero` while deasserted ready = `.zero` preserves lane 0 `.x`;
(b) the concrete backpressure counterexample mask = [0, X, 0, 0],
    req = [1, 0, 0, 0], ready = `.zero` yields next mask all `.one`;
(c) an all-known mask/req/ready state (mask = 0000, req = 0000,
    ready = `.zero`) whose reset and deasserted steps stay `ppcXShadowKnown`,
    plus an instantiation of the headline theorem on a concrete known state;
(d) explicit unknown-reset `.x` and `.z` witnesses proving the conservative
    all-`.x` branch;
(e) all-X mask / all-one request at ready = `.one` yielding all grant lanes
    `.x`, and at ready = `.zero` yielding all grant lanes `.zero`.

All hypotheses are satisfiable and concrete; this file must compile with
exit 0.
-/

set_option autoImplicit false

namespace Vacuity

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

private def xState : PpcXShadowState := { mask := fun _ => .x }
private def zeroState : PpcXShadowState := { mask := fun _ => .zero }
private def allOneReq : Fin 4 → FourState := fun _ => .one
private def zeroReq : Fin 4 → FourState := fun _ => .zero

/-- (a) Stage 0 probe witness instantiated: all-X mask, all-one request,
asserted reset clears all lanes, deasserted ready=.zero keeps lane 0 `.x`. -/
example :
    let s : PpcXShadowState := { mask := fun _ => .x }
    let req : Fin 4 → FourState := fun _ => .one
    (∀ i, (ppcXStep s .zero req .one).mask i = .zero) ∧
      (ppcXStep s .one req .zero).mask 0 = .x := by
  exact primArbPpcXShadow_reset_witness

/-- (b) Concrete backpressure counterexample: mask=[0,X,0,0],
req=[1,0,0,0], ready=.zero yields next mask all `.one`. -/
example :
    let s : PpcXShadowState :=
      { mask := fun i => if i.val = 1 then .x else .zero }
    let req : Fin 4 → FourState :=
      fun i => if i.val = 0 then .one else .zero
    s.mask 1 = .x ∧
      (∀ i : Fin 4, ppcMaskNextX s req .zero i = .one) := by
  exact primArbPpcXShadow_backpressure_counterexample

/-- (c1) All-known state: reset and deasserted steps stay all-known. -/
example :
    ppcXShadowKnown zeroState ∧ ppcReqKnown zeroReq ∧
      ppcReadyKnown (FourState.zero : FourState) ∧
      ppcXShadowKnown (ppcXStep zeroState .zero zeroReq .zero) ∧
      ppcXShadowKnown (ppcXStep zeroState .one zeroReq .zero) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact Or.inl rfl
  · intro i; exact Or.inl rfl
  · exact Or.inl rfl
  · intro i; simp [ppcXStep, ppcN4MaskArst]
  · intro i
    have hstep : (ppcXStep zeroState .one zeroReq .zero).mask i =
        ppcMaskNextX zeroState zeroReq .zero i := by
      simp [ppcXStep]
    rw [hstep]
    rw [primArbPpcXShadow_maskNext_idle_branch zeroState zeroReq .zero
      (by decide) i]
    exact Or.inl rfl

/-- (c2) Headline instantiated on a concrete known state and known reset. -/
example :
    ppcXShadowToGState (ppcXStep zeroState .zero zeroReq .zero) =
      SilicaMine.Spec.Gen.PrimArbiterPpcN4.step
        (ppcXShadowToGState zeroState) (FourState.zero = FourState.one)
        (ppcXReqToBitVec4 zeroReq) (FourState.zero = FourState.one) := by
  exact primArbPpcXShadow_known_step_compatible zeroState .zero zeroReq .zero
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

/-- (d) Explicit unknown-reset `.x` and `.z` witnesses: conservative all-`.x`. -/
example :
    (ppcXStep zeroState .x allOneReq .one).mask = (fun _ : Fin 4 => .x) ∧
    (ppcXStep zeroState .z allOneReq .one).mask = (fun _ : Fin 4 => .x) := by
  constructor
  · exact primArbPpcXShadow_unknown_reset_all_x zeroState .x allOneReq .one
      (by decide)
  · exact primArbPpcXShadow_unknown_reset_all_x zeroState .z allOneReq .one
      (by decide)

/-- (e) Grant fan-out witnesses: all-X mask/all-one request at ready=.one gives
all grant lanes `.x`, and at ready=.zero gives all grant lanes `.zero`. -/
example :
    (let s : PpcXShadowState := { mask := fun _ => .x }
     let req : Fin 4 → FourState := fun _ => .one
     ∀ i : Fin 4, ppcGntX s req .one i = .x) ∧
      (∀ i : Fin 4, ppcGntX xState allOneReq .zero i = .zero) := by
  constructor
  · exact primArbPpcXShadow_fanout_x_witness
  · intro i
    simp [ppcGntX, mux4]

end Vacuity
