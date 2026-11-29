import SilicaMine.Protocol.SkidBuffer

set_option autoImplicit false

/-!
# G2 skeleton: `rtl-skid-link`

Frozen signatures for the skid-buffer RTL link.  Bodies are left open; this file
lives outside `SilicaMine/` so the production build never sees a placeholder.
Typecheck with:

    lake env lean research/tasks/rtl-skid-link/sketches/Skeleton.lean
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol

variable {α : Type}

/-- Registers of `rtl/skid_buffer.sv`. -/
structure RtlSkidState (α : Type) where
  mainValid : Bool
  mainData : α
  skidValid : Bool
  skidData : α

/-- Reset state. -/
def rtlSkidInit [Inhabited α] : RtlSkidState α where
  mainValid := false
  mainData := default
  skidValid := false
  skidData := default

/-- Clock-edge transition. -/
def rtlSkidStep [Inhabited α] (s : RtlSkidState α) (i : SkidInput α) :
    RtlSkidState α :=
  if !s.mainValid && !s.skidValid then
    if i.inValid then { s with mainValid := true, mainData := i.inData } else s
  else if s.mainValid && !s.skidValid then
    if i.outReady then
      if i.inValid then { s with mainValid := true, mainData := i.inData }
      else { s with mainValid := false }
    else if i.inValid then
      { s with skidValid := true, skidData := i.inData }
    else s
  else if s.mainValid && s.skidValid then
    if i.outReady then
      { s with mainValid := true, mainData := s.skidData, skidValid := false }
    else s
  else
    { s with mainValid := true, mainData := s.skidData, skidValid := false }

/-- Abstraction into the frozen abstract model. -/
def rtlSkidAbs (s : RtlSkidState α) : SkidState α where
  main := if s.mainValid then some s.mainData else none
  skid := if s.skidValid then some s.skidData else none

/-- RTL trajectory. -/
def rtlSkidRun [Inhabited α] (inp : Nat → SkidInput α) : Nat → RtlSkidState α
  | 0 => rtlSkidInit
  | t + 1 => rtlSkidStep (rtlSkidRun inp t) (inp t)

theorem rtlSkid_one_step [Inhabited α] (s : RtlSkidState α) (i : SkidInput α) :
    rtlSkidAbs (rtlSkidStep s i) = skidStep (rtlSkidAbs s) i := sorry

theorem rtlSkid_trace [Inhabited α] (inp : Nat → SkidInput α) :
    ∀ t, rtlSkidAbs (rtlSkidRun inp t) = (skidCircuit α).run inp t := sorry

end SilicaMine.Spec
