/-
INDEPENDENT REVIEWER MUTANT (must be rejected), authored from
`contract.json` semantics only.

Mutation: the `HsActiveTrace.cons` constructor omits the in-flight guard
`(s.req = true ∨ s.ack = true)` on the step source.  Contract clause (5)
(`hs_stable_trace_data`) requires every trace whose step sources stay in
flight to preserve `data`; with the guard removed, the quiescent `setData true`
step from `hsInit` is admitted into the "active" trace relation and changes
`data` from `false` to `true`, so the replay of the contract's one-step
payload-stability proof cannot close the cons case.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant active-trace relation: drops the in-flight source premise. -/
inductive HsActiveTraceMut : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsActiveTraceMut s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsStep s e s' →
      HsActiveTraceMut s' es s'' → HsActiveTraceMut s (e :: es) s''

/-- The kill: the contract's active-trace data-stability proof needs the
in-flight source hypothesis at each cons step to rule out `setData`; the
mutated relation does not supply it, so the proof obligations remain open. -/
theorem indep_active_relation_omits_inflight_guard
    {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTraceMut s es s') : s'.data = s.data := by
  induction h with
  | nil s => rfl
  | cons step rest ih =>
      exact ih.trans (hs_step_payload_stable step (by simp))

end SilicaMine.Protocol.AsyncHandshake.Mutants
