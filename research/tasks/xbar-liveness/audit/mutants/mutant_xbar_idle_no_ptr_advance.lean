/-
MUTANT (must be rejected): the idle grant leaves the round-robin pointer
unchanged instead of advancing it to `(j + 1) % N`.  Under the concrete
`N = 2` fair witness the pointer stays 0, master 0 is granted on every
transaction, and master 1 is starved forever.  Killed by
`xbar_persistent_eventually_served` and `xbar_fair_witness_serves_both`.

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
      { s with busy := false, resp := true, respOwner := s.owner }
    else
      { s with resp := false }
  else
    match findGrant N s.ptr inp.req with
    | some j =>
        { busy := true, owner := j, ownerReq := inp.req j,
          -- Bug: pointer is not advanced past the granted master.
          ptr := s.ptr, resp := false, respOwner := j }
    | none => { s with resp := false }

private def xbarRunMut (N : Nat) (inp : Nat → XbarInput) : Nat → XbarState
  | 0 => xbarInit
  | t + 1 => xbarStepMut N (xbarRunMut N inp t) (inp t)

private def xbarOutMut (s : XbarState) : XbarOutput :=
  { mresp := fun i => s.resp && decide (i = s.respOwner) }

/-- The kill: with the frozen pointer at 0 and all requests true from `t0 = 0`
onward, every grant goes to master 0, so master 1 is never served; the
contract witness `xbar_fair_witness_serves_both` requires `mresp 1 = true` at
cycle 4. -/
theorem mutant_xbar_idle_no_ptr_advance :
    XbarPersistentReq xbarFairWitnessInput 1 0 ∧
      (xbarOutMut (xbarRunMut 2 xbarFairWitnessInput 4)).mresp 1 = true := by
  constructor
  · intro t _ht
    rfl
  · decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Mutants
