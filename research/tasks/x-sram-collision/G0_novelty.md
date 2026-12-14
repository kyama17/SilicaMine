# G0 novelty — issue #87 `x-sram-collision` (candidate A1, primary) + candidate B1 disposition

Date: 2026-12-14. Stage 2 (novelty gate G0). Classification for A1: **REFORMALIZATION**
(expected; DUPLICATE abort rule below). Stage 0 + Stage 1 record: issue #87
comments (read in full). Stage 1 verdicts: A1 PASS to G0; B1 CONDITIONAL PASS.
This document freezes A1 in `contract.json` / `blueprint.md` / `sketches/Skeleton.lean`
and records the B1 disposition (KILL, reasons below; nothing created under
`research/tasks/x-bounded-resolve/`).

## Query log

Stage 0 (authenticated `gh api search/code`): `sram` 693 / `clock gating` 192 /
`retention` 3556 / `metastable resolution` 3 (CDCForge only) / `multi-clock` 5.
The follow-up `FourState × sram/clock/retention` queries (3) hit **HTTP 403
rate-limit and were SKIP** at Stage 0, so the negative side was UNVERIFIED then.
Crossref ICG/CDC, SRAM-controller, retention-FF and synchronizer queries all
HTTP 200 VERIFIED (metadata); arXiv `2406.06533` / `1910.04907` VERIFIED;
OpenAlex SRAM 38 / ICG 57 / retention 161 / bounded-metastability 41 (non-Lean
general literature).

Stage 1 (2026-12-14, authenticated `gh api search/code`, retried past the
Stage-0 403s, all queries completed): `FourState sram language:Lean` = **0**,
`FourState "clock gating" language:Lean` = **0**, `FourState retention
language:Lean` = **0**; `boundedResolve language:Lean` = 15 (all resolvent
false positives); `ResolvedWithin language:Lean` = 1 (unrelated MeTTaIL hit).

Stage 2 live re-spot-check (2026-12-14, this agent): `FourState sram
language:Lean` = 0; `FourState "clock gating" language:Lean` = 0;
`boundedResolve language:Lean` = 15 (top hits inspected: resolvent-spectrum /
superdiffusion files, no bounded-resolution circuit); `ResolvedWithin
language:Lean` = 1 (MeTTaIL only); `memCollision language:Lean` = 0;
`SRAMInput language:Lean` = 0. Crossref metadata for `10.1109/acsd.2017.12`
HTTP 200 and OpenAlex resolves it as *Formal Design and Verification of an
Asynchronous SRAM Controller* (2017); arXiv 2406.06533 / 1910.04907 HTTP 200;
TC 2018 `10.1109/tc.2018.2808185` DOI resolves. `mine_map.py check
"memCollision_taints_only_target" --external` = CLEAR_TO_MINE (exit 0, Stage 2
re-run); `boundedResolve_latencyRefines_of_window` = SIMILAR_EXISTS (12, weak
similarity only: `proto_cdc_latency`, core cost refinement).

## Prior-art table

| Source | What it proves/shows | FourState array-collision sticky? | URL / DOI |
|---|---|---|---|
| ACSD 2017 | Formal design/verification of an asynchronous SRAM controller (speed-independent control) | No — no FourState collision-taint/persistence theorem, no `LatencyRefines` | https://doi.org/10.1109/acsd.2017.12 (Stage 1 VERIFIED(content); Stage 2 Crossref/OpenAlex re-resolved) |
| TC 2018 | Time/value-discrete model of metastability-containing circuits (physics-leaning) | No Lean latency theorem | https://doi.org/10.1109/tc.2018.2808185 |
| Electronics 2024 | DEVS-based CDC synchronizer simulation framework | No | https://doi.org/10.3390/electronics13245048 |
| ISCAS 2019 | Glitch-free ICG cell proposal (hardware cell) | No (different candidate; backup only) | https://doi.org/10.1109/iscas.2019.8702507 |
| arXiv 2406.06533 / 1910.04907 | CDC formal methodology / SFQ metastability FIFO | No | https://arxiv.org/abs/2406.06533 , https://arxiv.org/abs/1910.04907 |
| Own substrate #53/#67/#73/#85 | Frozen pointwise `xStep`/`xStepW` (per-component, no addresses), `xSticky_blocks_latencyRefines` (data-origin ∃-injection), reset-origin ∀inp persistence (`XResetSticky`) | Yes — substrate extended; none states sparse address-indexed collision, clean-neighbour preservation, or persistence under arbitrary other-address accesses | `SilicaMine/Spec/StatefulXDetector.lean`, `StatefulXDetectorWidth.lean`, `XStickyLatency.lean`, `XResetSticky.lean` |
| Own `RtlSyncFifo` | Two-state FIFO memory (`Fin D → α`), explicitly "one clock, 2-state, no X/Z"; sparse `Function.update` precedent (`rtlFifoMem_update_ne`) | No FourState array exists in repo (grep-verified Stage 0/1/2) | `SilicaMine/Spec/RtlSyncFifo.lean` |

Reusable frozen names verified by source grep (Stage 2; the committed
`lemma_index.json` is intentionally stale re #73/#85 and was not rebuilt):
`xStep` (StatefulXDetector:52), `xHold_step` (:96), `xStepW`
(StatefulXDetectorWidth:31), `xHold_step_width` (:41),
`xSticky_until_clear_width` (:68), `xTopObs` (XStickyLatency:54),
`xFreeStreamSpec` (:60), `xTopObs_reg_x_eq_one` (:102),
`xSticky_blocks_latencyRefines` (:147), `LatencyRefines`
(Core/LatencyRefinement:52), `SeqCircuit` (Core/Circuit:4).

## Classification, frozen design, and the one type-forced adaptation

**REFORMALIZATION** for A1. No mechanised Lean FourState SRAM/array-collision
theorem was found in the queried scope (bounded negative evidence, below).
The frozen claim is *target-only* taint: in one new module, a sparse
`Function.update` memory step over `Fin D → XState` where a same-address
asserted read+write forces the target cell to `.x` regardless of `din`, a
non-collision write applies frozen `xStep` at the target only, and no-write
is the identity; the collision-tainted cell then persists under arbitrary
later accesses (`memStep_preserves_x`, case split on address equality) while
clean neighbours are preserved (`memCollision_taints_only_target`). That
address-origin, sparse differentiation from #73 (data-origin injection into
pointwise `xStepW`) and #85 (reset-init origin, ∀inp) is the falsifier-tested
content. The headline blocks every sub-unity `LatencyRefines` claim against
the X-free ideal, witnessed by a cycle-0 collision write (known `din=.one`)
followed by all-known reads.

**Type-forced adaptation (recorded, not silent).** Stage 1 wrote the headline
shorthand `LatencyRefines (xTopObs a) ε l (memCircuit D) (xFreeStreamSpec a false)`.
Taken literally this does not typecheck: `LatencyRefines` requires one input
type for circuit and spec, but `memCircuit D` has input `SRAMInput D` while
frozen `xFreeStreamSpec` has input `SkidInput4W D`. The frozen form therefore
uses `memFreeStreamSpec a false`, defined as the frozen `xFreeStreamSpec`
transported along the explicit conversion `sramToSkidInput`
(`memFreeStreamSpec_apply` holds by `rfl`). `xTopObs`/`xFreeStreamSpec` are
imported verbatim from `SilicaMine.Spec.XStickyLatency` and never redefined;
Stage 4 faithfulness must confirm the adapter smuggles in no weakening (on
the witness stream the converted spec observes the known bit `.one` at
cycle 1, gap exactly 1).

- **F1 (mandatory kill):** if the headline reduces to pointwise
  `xStepW`/`update_noteq` one-step unfold with no persistence-under-arbitrary-access
  lemma (`memStep_preserves_x`) and no latency corollary surviving → KILL.
- **F2:** vacuity witness at D=2 must exist (`memCollision_nonvacuous`:
  collision at a=0, clean neighbour b=1 preserved as the known-zero init
  cell, spec observation 0 / gap 1); no witness → KILL.
- **F3:** any frozen-file edit, new pin, or whole-array-taint overclaim (the
  claim is target-only taint + clean preservation) → stop/escalate.
- **DUPLICATE abort:** if a live re-check finds a mechanised Lean FourState
  array-collision/sticky-latency theorem → abort as DUPLICATE. Stage 2
  re-check found none.

## Candidate B1 (`x-bounded-resolve`) — KILL, nothing created

Stage 1 form attempted concretely (single-cell `BRState` = reg + countdown +
latch; `ResolvedWithin inp j t k` = ∃u≤k, known sample at t+u equals the
`xFreeStreamSpec` bit at t, default `d`; headline per-stream premise →
`LatencyRefines (brTopObs j) 0 (k+2) (boundedCircuit W k) (xFreeStreamSpec j d)`).
The separation from #58 `resolve` *can* be written (FourState values vs
`BitVec 3` masks at `PrimFifoAsyncModel.lean:49-50`; time bound k vs
`stale ≤ 2` at :58-59; latch+agreement vs per-bit old/new choice; no
`LatencyRefines` in #58) — but the headline cannot be frozen with real
content, for three independent reasons:

1. **∀inp vacuity (the #73 death).** `LatencyRefines` quantifies over every
   input stream, so any hypothesis sufficient to prove it must cover ∀inp∀t
   `ResolvedWithin`. That premise is unsatisfiable: the all-`.x` stream has
   no known sample at any t+u, falsifying `ResolvedWithin` outright. The
   headline would then be vacuously true from a false premise — exactly the
   killed #73 repair shape the Stage 1 design forbids ("NEVER ∀inp").
2. **False for the prescribed single-cell countdown (per-stream reading).**
   Take d=true, k≥3, samples known `.one` at 0..s−1 (s≥3), `.x` at s, `.one`
   after: ∀t `ResolvedWithin` holds (u=0 at known t; u=1 at s). But the
   evaluation for t=s−3 lands at cycle s+k−1, inside the countdown window
   (reg `.x` from s+1 until expiry at ≈s+k), while the spec observes a known
   bit — gap 1 > 0. Under a bit-valued observation it also fails: a
   post-latch disagreeing known sample (`.zero` from cycle 2 after a cycle-0
   `.x`, cycle-1 `.one` latch) overwrites/tracks before t+k+2. Fulfilling
   ∀t at shift k+2 needs a (k+2)-deep delay-line state, not reg+countdown+latch.
3. **Top-observation trivialisation.** With top-style `brTopObs`, known
   `.zero`/`.one` both observe 0, so the latch+agreement bit content is
   unobservable in the headline; the only circuits satisfying it ignore `.x`
   samples entirely, emptying `boundedResolve_recovers_of_window` (`.x`
   window + latch) of content.

Nonvacuity alone does not rescue B1: the constant-`.one` stream (d=true) and
the inject-then-constant family do satisfy ∀t `ResolvedWithin`, yet (2)
shows the headline still fails on the inject family. **Verdict: KILL; no
`research/tasks/x-bounded-resolve/` created.** B1 may be reopened only as a
new Stage 0/1 candidate with redesigned state (delay-line of depth k+2),
bit-sensitive observation, and a per-injection-window (not ∀t `LatencyRefines`)
headline. The dichotomy's frozen half stands on its own: `xSticky_blocks_latencyRefines`
(#73, imported, not reproved) already gives the unconditional sticky block.

## Evidence caveats

Negative evidence is **bounded**: authenticated `gh api` code searches over
the queried scope, with Stage-0 rate limits (HTTP 403; the three FourState
queries were skipped then and completed at Stage 1) and rolling Crossref /
OpenAlex responses re-resolved at Stage 2. Zero hits is not a completeness
proof. `mine_map --external` is weak evidence alone. Non-Lean SRAM/CDC/
metastability formalisation is real prior art; the claim is scoped to: no
mechanised Lean FourState array-collision/sticky-latency theorem in the
queried scope, and none in frozen SilicaMine.
