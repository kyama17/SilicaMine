import SilicaMine.Spec.StatefulXDetector

/-!
# G2 skeleton for `x-stateful-width` (issue #67)

The single target signature frozen in `contract.json` (`formal.statement`) is
reproduced here verbatim, with an intentionally open `by sorry` body.  This file
lives outside `SilicaMine/` so an open proof never pollutes the production
build; the closed proof lives in `SilicaMine.Spec.StatefulXDetectorWidth`.

`[NeZero W]` encodes `W >= 1` explicitly, and the statement contains no
`True`/`False`/`sorry`/`admit` in its type (the `sorry` is only the sketch body).
A clean `lake env lean` exits 0 with the expected `declaration uses 'sorry'`
warning.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

/-- Frozen first lemma (B1): a component whose register holds `.x` keeps
holding `.x` after one step, for every sampled input. -/
theorem xHold_step_width (W : Nat) [NeZero W] (s : Fin W → XState) (i : Fin W → SkidInput4) (j : Fin W) (h : (s j).reg = .x) : (xStep (s j) (i j)).reg = .x := by
  sorry

end SilicaMine.Spec.Skeleton
