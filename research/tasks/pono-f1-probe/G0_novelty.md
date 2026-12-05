# G0 — F1 re-probe for the pono IC3 oracle (issue #60)

- **Date**: 2026-12-05
- **Verdict**: **KILL — negative result (F1' fired)**
- **Stage-1 comment**: <https://github.com/kyama17/SilicaMine/issues/60#issuecomment-7436608622>
- **Probe file**: `/tmp/opencode/F1_probe.lean` (read-only, outside the repo)

## Claim under test

Whether an untrusted IC3 oracle (`pono`) has a *necessary* role in the
`spec_blindspot` loop: are there stateful RTL invariants that a one-step
`decide +revert` cannot prove and that require a new inductive strengthening
discovered by IC3 and then re-proved in Lean?

## Measurement

- Baseline from `research/logs/proof_log.jsonl`: #50 recorded
  `n_one_step=7, n_stuck=0, pono_calls=0`; #56 recorded `F1 FIRED` over
  1,600 (N=4) and 165,888 (N=8) `decide +revert` cases.
- Five candidates scanned: N4 arbiter, N8/EDP1 arbiter, DEPTH=3 FIFO schema,
  `prim_fifo_async`, and a not-yet-existing credit/`underRst` design.
- Concrete probe results (`lake env lean /tmp/opencode/F1_probe.lean`, 1m49s):
  - T0 (mask step under `maskTopInv`): **closed** by `decide +revert`.
  - T3 (grant ∨ rank decrease): **closed**.
  - T4 (two-stage pipeline under `maskTopInv`): **closed**.
  - T1 (`∀ s req ready, maskTopInv (step s true req ready).mask`): **false** —
    the bare invariant is not one-step closed.
  - T2 (bare strict `rank4 (step …) < rank4 s`): **false** — fails at the
    granting step.
- Both failures are repaired by predicates **already frozen** in #50/#56:
  `primFifoInv`-style `maskTopInv` and the disjunctive rank certificate
  `grant_i ∨ rank' < rank`. There is no new predicate for pono to discover.

## Decision

F1' fires: IC3 has no demonstrated necessity. Phase 3 is **not implemented**
and is recorded as an unimplemented conditional backend. If a future design
(deep pipelined FIFO, credit router) yields a genuine stuck invariant, reopen
this topic with a new probe; do not add pono on speculation.

## Non-claims / boundaries

- `pono` was only inspected, never placed in the TCB; its SMT-LIB output
  (`INVAR: (not (= #b11 state4))`) is an untrusted candidate to be re-proved
  in Lean if this topic is ever reopened.
- ASIClib's use of pono and Pono 2.0's liveness support (FM 2026,
  DOI `10.1007/978-3-032-26220-2_1`) do not imply necessity here.
- No frozen theorem from #46/#50/#52/#56/#58 was modified. No arXiv or Zenodo
  publication action was taken.

## Prior art (API-verified)

- ASIClib `frontend/asiclib/invariant.py` — untrusted pono oracle re-proved in
  Lean for existing assertions; no spec blind-spot discovery.
- Pono 2.0, FM 2026, DOI `10.1007/978-3-032-26220-2_1` — supports liveness;
  cited only as a capability, not as evidence of necessity for our loop.
- QiMeng-TheoremV, arXiv:2611.36857 — agentic RTL→golden functional proofs.
- LeanHardware, arXiv:2612.05355 — NL→LLM-generated RTL with human oracle.
