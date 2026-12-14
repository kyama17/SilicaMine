/-
INDEPENDENT MUTANT (Stage 4, authored from contract.json nl_spec /
xResetInit_eval_one only; not copied from implementer mutants): a
reset-seeded circuit whose step keeps `underRst = true` forever, so the
flag/reg separation "at cycle 1 `underRst = false` while `reg = .x`" fails.
Contract requires (xStep_clear): one frozen step deasserts underRst.
This mutant must FAIL to elaborate.
-/
import SilicaMine.Spec.XResetSticky

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

def indepAllKnown : Nat → SkidInput4W 2 := fun _ _ =>
  { inValid := .one, inData := .one, outReady := .one }

def indepFlagStuckCircuit (W : Nat) :
    SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s _ := fun j => { reg := .x, underRst := true, muxX := false }
  out s := s

/-- Contract kill: after one step the flag must be `false` (eval_one.2). -/
theorem indep_flag_never_clears_kill :
    (((indepFlagStuckCircuit 2).eval indepAllKnown 1) 0).underRst = false := by
  simp [SeqCircuit.eval, SeqCircuit.run, indepFlagStuckCircuit, indepAllKnown]

end SilicaMine.Spec.Mutants
