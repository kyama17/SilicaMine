/-
MUTANT (must be rejected): the busy response branch routes the response to a
different master `(s.owner + 1) % N` instead of the locked owner `s.owner`.
On the concrete `N = 2` fair witness, the cycle-1 grant locks owner 0, so the
cycle-2 response must reach master 0 (`mresp 0 = true`); the mutant routes it
to master 1 instead.  Killed by `xbar_persistent_eventually_served` (for a
single persistent master the response is misrouted to the non-requester) and
the locked-owner response witness.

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
    if inp.slaveResp = true then
      -- Bug: wrong response owner instead of the locked `s.owner`.
      { s with busy := false, resp := true, respOwner := (s.owner + 1) % N }
    else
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

private def xbarOutMut (s : XbarState) : XbarOutput :=
  { mresp := fun i => s.resp && decide (i = s.respOwner) }

/-- The kill: starting from `t0 = 1`, master 0 persistently requests and the
locked owner at cycle 1 is master 0, so the contract's eventual-service
witness requires `mresp 0 = true` at cycle 2; the mutant routes the response
to master 1. -/
theorem mutant_xbar_response_wrong_owner :
    XbarPersistentReq xbarFairWitnessInput 0 1 ∧
      (xbarOutMut (xbarRunMut 2 xbarFairWitnessInput 2)).mresp 0 = true := by
  constructor
  · intro t _ht
    rfl
  · decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants
