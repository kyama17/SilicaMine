/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: the busy branch ignores the `slaveResp` handshake and always
clears `busy` / presents `resp = true` on the next cycle.  This makes the
crossbar respond even under the constant `slaveResp = false` unfair stream.

Contract `xbar_unfair_not_fair` / `xbar_unfair_slave_no_mresp0` and `nl_spec`
require that the unfair constant-false stream never serves master 0
(`∀ t, mresp 0 = false`), demonstrating that fairness is necessary.  Under the
mutant, master 0 is granted at cycle 0 and receives `mresp 0 = true` at cycle 2
without any `slaveResp` pulse.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

private def xbarStepMut (N : Nat) (s : XbarState) (inp : XbarInput) : XbarState :=
  if s.busy = true then
    -- Bug: responds without waiting for `inp.slaveResp = true`.
    { s with busy := false, resp := true, respOwner := s.owner }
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

/-- The kill: on the unfair constant-false stream, contract `xbar_unfair_slave_no_mresp0`
requires `mresp 0 = false` at cycle 2; the handshake-ignoring mutant returns
`mresp 0 = true`. -/
theorem indep_xbar_unfair_stream_responds_without_slaveResp :
    (xbarOutMut (xbarRunMut 2 xbarUnfairInput 2)).mresp 0 = false := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.IndepMutants
