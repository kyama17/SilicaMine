# G0 novelty — issue #85 `x-reset-sticky` (primary) + `x-isolation-clamp` dichotomy test

Date: 2026-12-14. Stage 2 (novelty gate G0). Classification: **REFORMALIZATION**
(expected; DUPLICATE abort rule below). Stage 0 + Stage 1 record: issue #85
comments (read in full). Stage 1 verdicts: Candidate 1 PASS to G0 conditional;
Candidate 2 CONDITIONAL PASS. This document freezes Candidate 1 and applies the
Candidate 2 dichotomy freeze test honestly.

## Query log

Stage 0 (authenticated `gh api search/code`): `metastability` 223 /
`synchronizer` 36 / `CDC` 8640 / `async reset` 816 / `power domain` 28480 /
`UPF` 8880 / `prim_flop_2sync` 0; decisive hit `jeffadickson/CDCForge`
(2026-12 Lean 4 CDC library). Later Stage-0 queries hit GitHub rate limit
(HTTP 403, partially SKIP); OpenAlex 503 UNVERIFIED at Stage 0.

Stage 1 (2026-12-14, retried past two 403s, all queries completed):
`FourState language:Lean reset` = 5 (only substantive hit
`zhanghongce/verilog-diff`, a tool-divergence model with no reset-release
sticky theorem); `"Unified Power Format" language:Lean` = 0;
`repo:jeffadickson/CDCForge FourState` = 0; `MetastableSample language:Lean`
= CDCForge only. OpenAlex retry succeeded (200). `mine_map check` for both
candidates: CLEAR_TO_MINE (0).

Stage 2 live re-spot-check (2026-12-14, this agent): `gh api search/code`
`FourState language:Lean reset` = 5, same five hits
(`zhanghongce/verilog-diff lean/VerilogSemantics.lean` substantive, no
reset-release sticky theorem); `repo:jeffadickson/CDCForge FourState` = 0;
`"Unified Power Format" language:Lean` = 0; CDCForge repo contents verified
via API (`lean/` tree present). DOI resolution re-checked: DATE 2011, PRIME
2014, VTS 2015, DAC 2010 all 302 to publisher pages; arXiv 2406.06533 and
1910.04907 both HTTP 200; Springer PA-Static 303 to chapter page.
`scripts/mine_map.py check "async reset release sticky X" --external` and
`"power domain isolation clamp X"` both CLEAR_TO_MINE (exit 0).

## Prior-art table

| Source | What it proves/shows | FourState-X sticky? | URL / DOI |
|---|---|---|---|
| CDCForge `ResetSync.lean` | All-Bool reset synchroniser: `recoveryPending`, `reset_sync_inv_preserved`, `async_assert_immediate`, `no_premature_release`, `clean_release_bounded` (release completes within stages+1 ticks) | No — no `.x` value exists | https://github.com/jeffadickson/CDCForge |
| CDCForge `SyncFF.lean`, `Transition.lean` | Bool/BitVec synchroniser flops, per-bit old/new choice (`MetastableSample`) | No — FourState occurrences 0 (Stage 1 direct file inspection; Stage 2 API re-check 0) | https://github.com/jeffadickson/CDCForge |
| DATE 2011 | RTL formal reset-recovery slack calculation (timing slack, not FourState persistence) | No | https://doi.org/10.1109/DATE.2011.5763286 |
| PRIME 2014 | Formal verification of async-circuit reset sequences (multi-value logic, non-Lean) | No (non-Lean, no LatencyRefines X-persistence) | https://doi.org/10.1109/PRIME.2014.6872652 |
| VTS 2015 | UPF formal low-power verification (golden ↔ UPF correspondence) | No | https://doi.org/10.1109/VTS.2015.7116288 |
| Springer PA-Static (2015) | Power-aware design-rule application over UPF (structural) | No | https://doi.org/10.1007/978-3-319-66619-8_7 |
| DAC 2010 | Power-intent verification via UPF-extracted assertions | No | https://doi.org/10.1145/1837274.1837469 |
| arXiv 2406.06533 | CDC formal methodology | No | https://arxiv.org/abs/2406.06533 |
| arXiv 1910.04907 | SFQ metastability FIFO | No | https://arxiv.org/abs/1910.04907 |
| Own substrate #53/#67/#73 | Frozen `xReset`/`xStep`/`xHold_step`, width lift, `xSticky_blocks_latencyRefines` (∃-witness injection, known init) | Yes — the substrate this task extends; #73 init is known-zero, release is not modelled | SilicaMine/Spec/StatefulXDetector.lean, StatefulXDetectorWidth.lean, XStickyLatency.lean |

Reusable frozen names verified by source grep (Stage 2): `xReset_reg_is_x`,
`xHold_step`, `xStep_clear`, `xHold_step_width`, `xRun_hold_width`,
`xSticky_until_clear_width`, `xTopObs_reg_x_eq_one`, `xShadow_eval_eq_xRunW`,
`xInjectStream`, `xSticky_blocks_latencyRefines` (all in source; #73 names
absent from the intentionally stale `lemma_index.json`, which is not rebuilt
here).

## Classification and falsifiers

**REFORMALIZATION.** Non-Lean reset/UPF verification exists; no mechanised
Lean FourState reset-release persistent-X theorem was found. This task adds,
in one new module, a reset-seeded circuit whose initial X persists for
**every** input stream (∀inp — the content distinguishing it from #73's
∃-injection witness), the flag/reg separation (`xStep` deasserts `underRst`
but never clears `.x`), and an unbounded-persistence contrast to CDCForge's
Bool bounded release (`clean_release_bounded`).

- **F1 (mandatory kill):** if the headline proof is a mere re-instantiation of
  frozen `xSticky_blocks_latencyRefines` and fewer than 2 of {∀inp persistence
  as an independent theorem (`xResetInit_eval_reg_x_all`), flag/reg separation
  (`xResetRelease_flag_clears_reg_stays_x` + width `xResetInit_eval_one`),
  CDCForge bounded-release contrast (`xResetRelease_unbounded_persistence`)}
  survive as standalone theorems → KILL the task (demote to note).
- **F2:** vacuity witness must exist at W=2 (`xResetSticky_nonvacuous`
  instantiated in the G4 audit); no witness → KILL.
- **F3:** any need to edit frozen files, add a pin, or claim
  resolution-after-window (frozen `xStep` never clears `.x`) → stop, escalate.
- **DUPLICATE abort:** if a live re-check finds a mechanised FourState
  reset-release persistent-X theorem, abort as DUPLICATE.

## Candidate 2 dichotomy freeze test — KILL (re-skin)

Concrete statements written and judged, per instructions:

```lean
def xIsoSample (en srcOff : Bool) (clamp d : FourState) : FourState :=
  if en && srcOff then clamp else d

-- X-branch (per-stream ∃ premise, never ∀inp):
theorem xIsoSample_x_persists ... :
    ∃ inp : Nat → SkidInput4W W, en ∧ srcOff ∧ clamp = .x →
      ∀ k, (((receiver W).eval inp (1 + k)) j).reg = .x
-- Known-branch:
theorem xIsoSample_known ... (h : clamp = .zero ∨ clamp = .one) :
    xIsoSample en srcOff clamp d = clamp  -- and no observation gap
```

Verdict: **KILL, re-skin of frozen machinery; nothing created** under
`research/tasks/x-isolation-clamp/`. Reasons: (1) both branches close by
one-step `if`-unfolding (`if_pos`/`if_neg` on `en && srcOff`); the only
multi-cycle content in the X-branch is frozen absorbing-`xStep` persistence
already proved as `xSticky_until_clear_width` / `xHold_step_width`, so the
pair adds no invariant beyond renaming #73's `xInjectStream` (a stream feeding
`.x` at cycle 0) with a Bool-gated select in front — the same shape as frozen
`mux4`/`xMux`. (2) The known branch is the definition unfolding plus a
two-case split; "no gap" re-runs #73's `xInjectStream_spec_zero` computation.
(3) No frozen substrate models isolation-enable synchronisation, clamp timing,
or power-domain state, so there is no isolation-specific theorem to state
without inventing new frozen semantics (F3). This matches Stage 1's own kill
condition for Candidate 2. Candidate 2 may be reopened only if a future task
first freezes genuine power-domain state semantics.

## Evidence caveats

Negative evidence is **bounded**: authenticated `gh api` code searches over
the queried scope, with Stage-0 rate limits (403, some queries skipped before
the Stage-1 retry completed them) and Stage-0 OpenAlex 503 (retried 200 at
Stage 1). Zero hits is not a completeness proof. Local `mine_map --external`
misses CDCForge-class external work and is weak evidence alone. Non-Lean
UPF/reset formalisation (table above) is real prior art; the claim is scoped
to: no mechanised Lean FourState reset-release persistent-X + `LatencyRefines`
theorem in the queried scope, and no such theorem in frozen SilicaMine.
