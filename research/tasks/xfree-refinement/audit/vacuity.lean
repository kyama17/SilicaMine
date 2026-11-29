import SilicaMine.Spec.XFreeRefinement

set_option autoImplicit false

/-!
# Vacuity witnesses for `xfree-refinement`

The trace theorem is instantiated on a concrete all-known stream, including the
delicate case where a `valid = 0` register keeps its stale data.  The X-optimism
necessity witness is instantiated at `t = 1` with the concrete stream `xInp`, and
both total collapses `X ↦ 0` / `X ↦ 1` are evaluated.
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- All-known stream: accept `1` with `outReady = 0`, then consume it with no
new input (`outReady = 1`), then idle. -/
def demoInp : Nat → SkidInput4
  | 0 => { inValid := .one, inData := .one, outReady := .zero }
  | 1 => { inValid := .zero, inData := .zero, outReady := .one }
  | _ => { inValid := .zero, inData := .zero, outReady := .zero }

/-- Its two-state image. -/
def demoInp2 : Nat → SkidInput Bool
  | 0 => { inValid := true, inData := true, outReady := false }
  | 1 => { inValid := false, inData := false, outReady := true }
  | _ => { inValid := false, inData := false, outReady := false }

/-- Reset abstracts to the two-state reset. -/
example : rtlSkidAbs4 rtlSkidInit4 = some (rtlSkidInit (α := Bool)) :=
  rtlSkidAbs4_init

/-- The image is defined at each sampled cycle of the demo stream. -/
example : (demoInp 0).to2 = some (demoInp2 0) := by decide
example : (demoInp 1).to2 = some (demoInp2 1) := by decide
example : (demoInp 2).to2 = some (demoInp2 2) := by decide

/-- At `t = 1` the accepted beat is in `main`. -/
example : rtlSkidAbs4 (rtlSkidRun4 demoInp 1) =
    some { mainValid := true, mainData := true, skidValid := false, skidData := false } :=
  rfl

/-- At `t = 2` the beat has been consumed: the register is invalid but keeps
its stale data `1`.  The abstraction preserves it (this is the case that the
`valid = 0` data clause must handle). -/
example : rtlSkidAbs4 (rtlSkidRun4 demoInp 2) =
    some { mainValid := false, mainData := true, skidValid := false, skidData := false } :=
  rfl

/-- The concrete trace equality, at a non-trivial cycle. -/
example : rtlSkidAbs4 (rtlSkidRun4 demoInp 2) = some (rtlSkidRun demoInp2 2) :=
  rfl

/-- The packaged trace theorem instantiated with the demo stream's image
hypothesis (checked pointwise above). -/
example : rtlSkidAbs4 (rtlSkidRun4 demoInp 2) = some (rtlSkidRun demoInp2 2) := by
  have h : ∀ t, (demoInp t).to2 = some (demoInp2 t) := by
    intro t
    rcases t with _ | _ | _ | t
    · decide
    · decide
    · decide
    · rfl
  exact rtlSkid_xfree_trace demoInp demoInp2 h 2

/-- `alpha_eval4` on a concrete expression: `1 & !0 = 1`. -/
example :
    alpha (eval4 (.and (.var 0) (.not (.var 1)))
      (fun n => if n = 0 then .one else .zero)) =
    eval2 (.and (.var 0) (.not (.var 1)))
      (fun n => alpha (if n = 0 then .one else .zero)) :=
  alpha_eval4 _ _

/-- The first input of the necessity witness is not X-free (`inData = X` under
`inValid = 1`). -/
example : ¬ xfreeInput (xInp 0) := by
  simp [xfreeInput, XFree, xInp, alpha]

/-- At `t = 1` the abstraction is unknown because `mainValid = 1` and the data
is `X`. -/
example : rtlSkidAbs4 (rtlSkidRun4 xInp 1) = none := rfl

/-- The observed output data is unknown at that cycle. -/
example : alpha (rtlSkidOut4 (rtlSkidRun4 xInp 1)).outData = none := by decide

/-- The `X ↦ 0` collapse emits `some false`. -/
example : (rtlSkidOut (rtlSkidRun (fun t => collapseInput false (xInp t)) 1)).outData =
    some false := by decide

/-- The `X ↦ 1` collapse emits `some true`, so the two collapses disagree. -/
example : (rtlSkidOut (rtlSkidRun (fun t => collapseInput true (xInp t)) 1)).outData =
    some true := by decide

/-- The packaged necessity theorem is non-vacuous. -/
example : ∃ (inp : Nat → SkidInput4) (t : Nat),
    ¬ xfreeInput (inp 0) ∧
    rtlSkidAbs4 (rtlSkidRun4 inp t) = none ∧
    alpha (rtlSkidOut4 (rtlSkidRun4 inp t)).outData = none ∧
    (∀ k : Bool,
      (rtlSkidOut (rtlSkidRun (fun s => collapseInput k (inp s)) t)).outData = some k) :=
  rtlSkid_xfree_necessary

end SilicaMine.Spec
