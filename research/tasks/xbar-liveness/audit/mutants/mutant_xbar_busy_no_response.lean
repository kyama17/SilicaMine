/-
MUTANT (must be rejected): the busy branch ignores `slaveResp` and never
clears `busy` or asserts `resp`, so a busy transaction never responds.  Under
the concrete `N = 2` fair witness, the contract's Phase 1 response at the
busy cycle `t = 1` (response at `v = 2`) is lost.  Killed by
`xbar_busy_eventually_response`, `xbar_persistent_eventually_served` and
`xbar_fair_witness_serves_both`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

private def xbarStepMut (N : Nat) (s : XbarState) (inp : XbarInput) : XbarState :=
  if s.busy = true then
    -- Bug: ignores `slaveResp` and stays busy with `resp = false`.
    { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          ptr := (j + 1) % N, resp := false, respOwner := j }
    | none => { s with resp := false }

private def xbarRunMut (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStepMut N (xbarRunMut N inp t) (inp t)

/-- The kill: the concrete fair witness has `resp = true` at cycle 2
(Phase 1 response after busy at cycle 1 and `slaveResp` at cycle 1); the
ignoring mutant leaves `resp = false` forever. -/
theorem mutant_xbar_busy_no_response :
    (xbarRunMut 2 xbarFairWitnessInput 2).resp = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants
