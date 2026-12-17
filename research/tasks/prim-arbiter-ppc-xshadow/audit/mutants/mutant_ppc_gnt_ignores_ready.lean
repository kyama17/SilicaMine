/-
MUTANT (must be rejected): `ppcGntX` returns `ppcWinnerX` unconditionally
instead of the ready-gated `mux4 ready (ppcWinnerX s req i) .zero`.
Killed by `primArbPpcXShadow_backpressure_gnt_zero` and
`primArbPpcXShadow_known_out_compatible`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimArbiterPpcXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant grant fan-out: ignore ready. -/
def ppcGntXMut (s : PpcXShadowState) (req : Fin 4 → FourState)
    (ready : FourState) : Fin 4 → FourState :=
  fun i => ppcWinnerX s req i

/-- The kill: ready=.zero must force every grant lane to `.zero`. -/
theorem mutant_ppc_gnt_ignores_ready
    (s : PpcXShadowState) (req : Fin 4 → FourState) (i : Fin 4) :
    ppcGntXMut s req .zero i = .zero := by
  simp [ppcGntXMut]

end SilicaMine.Spec.Mutants
