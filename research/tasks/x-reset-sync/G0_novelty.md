# G0 novelty — issue #100 `x-reset-sync` (async-assert / sync-deassert reset synchronizer recovery/removal boundary × X)

Date: 2026-12-16. Stage 2 (novelty gate G0). Classification:
**REFORMALIZATION** (artifact / library extension; no mathematical novelty
claimed). Not DUPLICATE in the queried scope. Stage 0 + Stage 1 record: issue
#100 body and its Stage 1 survey comment (read in full). Stage 1 verdict:
PASS to G0 as a `REFORMALIZATION / artifact-extension` candidate A1
`x-reset-sync` (async-assert / sync-deassert multi-stage reset synchronizer
with recovery/removal-window uncertainty, `recoveryPending` state separated
from the stage chain and downstream `live : XStateW W` registers); the Stage 1
rejected reading (reset-seeded single-register sticky-X = #85 re-skin) is NOT
adopted. This document freezes A1 in `contract.json`, `blueprint.md` and
`sketches/Skeleton.lean` (G2 typecheck `lake env lean` exit 0, `sorry`
warnings only).

The seed's kill warning is respected: A1 is **not** a pointwise frozen
`xStepW` / `xHold_step_width` wrapper, **not** a one-step `Function.update` /
`if nearEdge then .x` top-level unfold re-skin, **not** a re-instantiation of
#85's `xResetInitCircuit` / `xResetRelease_blocks_latencyRefines` or of
#73/#85/#87/#89/#90/#95/#96/#99. The candidate freezes a genuinely new
reset-boundary FSM with independent state-variable groups:
`recoveryPending : Bool`, `released : Bool`, the N-stage four-state
synchronizer chain `sync : Fin S → FourState`, and the downstream data
registers `live : XStateW W`. It has async-assert immediate reset (known live
takes `.zero`, already-`.x` stays `.x`), a first-release tick that latches
`recoveryPending`, a pending-resolution tick where a recovery/removal window
event merges the reset-active `.zero` stage-0 branch and the release `.one`
branch via frozen `mux4` (known→`.x` at stage 0, and `nearEdge` without pending
does not taint: `resetSync_window_requires_pending`), an `S`-stage chain shift,
and an unknown final release stage that merges reset-held `.zero` with
functional `din` via frozen `mux4 .x din .zero` at each `live` lane (only
differing known lanes become `.x`, clean equal `.zero` neighbours stay known).
Clean release has fixed pipeline latency `S + 1` cycles and all live lanes stay
known. A `W = 2`, `S = 2` non-vacuity witness exists; on the explicit witness
stream `resetSyncWindowStream` (all `arstN`/`din` known; only the discrete
cycle-2 resolution event sets `nearEdge = true`) the target lane is `.x` at
cycle `S + 3 + l`, clean neighbour remains `.zero`, and the frozen transported
X-free ideal observes 0 at cycle `S + 3`, blocking every sub-unity
`LatencyRefines` claim with observation gap exactly 1.

## Query log

### Stage 1 record (from issue #100 survey comment, 2026-12-16)

Authenticated `gh api search/code`, arXiv API, OpenAlex, Crossref and
`mine_map.py --external` were run in Stage 1. Key Stage 1 results:

- `mine_map.py check --external`: `reset_x_sticky_persistence` =
  SIMILAR_EXISTS (12, only own `spec_x_reset_sticky` / `spec_x_power_retention`);
  `reset synchronizer four-state X persistence`,
  `recovery removal window four-state X refinement`,
  `multi-register reset domain X refinement`, `reset domain crossing four-state X`
  = SIMILAR_EXISTS (12, own X substrate only); `async reset release sticky X` =
  SIMILAR_EXISTS (12, own `spec_x_reset_sticky` only). No ALREADY_MINED /
  IN_PROGRESS.
- Authenticated `gh api search/code` (HTTP 200): `FourState "reset
  synchronizer" language:Lean` = 0; `FourState synchronizer language:Lean` = 0;
  `FourState "reset domain" language:Lean` = 0; `FourState "recovery"
  "removal" language:Lean` = 0; `"reset synchronizer" language:Lean` = 0;
  `"recovery removal" language:Lean` = 0; `FourState reset language:Lean` = 5
  (`zhanghongce/verilog-diff lean/VerilogSemantics.lean` tool-divergence
  4-value model, `google-deepmind/formal-papers-2024`
  `NonReversibleCounterexamples.lean`, `thomasnormal/svgolf` negative fixtures;
  no reset synchronizer sticky theorem); `"async reset" language:Lean` = 3
  (`Shoumei-RTL DSL.lean`, `LeanHardware Syntax.lean` + fork; syntax/DSL only);
  `"reset domain" language:Lean` = 3 (HDL type / VM preset noise).
- arXiv API (HTTP 200, 10 queries): 0-hit = `all:"reset synchronizer" AND
  all:"four-state"`, `all:"reset domain crossing" AND all:"formal verification"`,
  `all:"reset distribution" AND all:"formal verification"`, `all:"four-state"
  AND all:"reset" AND all:"X"`, `all:"reset" AND all:"X-propagation" AND
  all:"formal"`, `all:"asynchronous reset" AND all:"deassertion" AND
  all:"formal"`, `all:"reset release" AND all:"metastability" AND all:"formal"`.
  Non-zero unrelated: `all:"reset synchronizer" AND all:"formal"` = 1
  (arXiv:2608.13757 AI accelerator); `all:"recovery" AND all:"removal" AND
  all:"reset" AND all:"formal"` = 1 (2611.31727 Fork agents);
  `all:"reset" AND all:"unknown" AND all:"synchronizer" AND all:"formal"` = 2
  (2002.03635 motors / 1910.01935 dynamic constraints).
- OpenAlex / Crossref (HTTP 200): broad noisy counts; top hits inspected and
  resolved to the non-Lean works in the prior-art table (DATE 2011, PRIME 2014,
  VLSI-SoC 2017, EWDTS 2020, ACSD 2017, SIECPC 2013); CDCForge `ResetSync.lean`
  / `DualResetSync.lean` content-fetched via GitHub API, Bool-only, FourState
  0 occurrences. arXiv abs pages 2612.18767 / 2012.02791 / 2611.36723 fetched.
- Local grep verified reusable frozen names: `FourState` / `mux4` / `SkidInput4`
  (`XFreeRefinement`), `XState` / `xStep` / `xReset` (`StatefulXDetector`),
  `XStateW` / `SkidInput4W` / `xStepW` / `xHold_step_width`
  (`StatefulXDetectorWidth`), `xTopObs` / `xFreeStreamSpec` /
  `xTopObs_reg_x_eq_one` (`XStickyLatency`), `SeqCircuit` / `run` / `eval`
  (`Core/Circuit`), `LatencyRefines` / `StreamSpec`
  (`Core/LatencyRefinement`). No frozen definition is edited or redefined.

### Stage 2 live re-spot-check (2026-12-16, this agent)

- `python3 scripts/mine_map.py check --external` (live re-run):
  - `reset_x_sticky_persistence` = **SIMILAR_EXISTS (12)**; only own
    `spec_x_reset_sticky` (#85) and `spec_x_power_retention` (#90).
  - `async reset release sticky X` = **SIMILAR_EXISTS (12)**; only own
    `spec_x_reset_sticky`.
  - `reset synchronizer four-state X recovery removal` = **SIMILAR_EXISTS (12)**;
    own X substrate (`spec_stateful_x_detector`, `..._width`,
    `spec_x_sticky_latency`, `spec_x_reset_sticky`, `spec_x_sram_collision`,
    `spec_x_sram_uninit`, `spec_x_power_retention`, plus `spec_yosys_arbiter` /
    `spec_xfree_refinement` / `spec_xoptimism_check`).
  No ALREADY_MINED / IN_PROGRESS / new conflict.
- Authenticated `gh api search/code` (live re-query):
  - `FourState "reset synchronizer" language:Lean` = **0**
  - `FourState synchronizer language:Lean` = **0**
  - `FourState "reset domain" language:Lean` = **0**
  - `FourState "recovery" "removal" language:Lean` = **0**
  - `"reset synchronizer" language:Lean` = **0**
  - `"recovery removal" language:Lean` = **0**
  - `FourState reset language:Lean` = **5** (same Stage 1 five hits:
    `zhanghongce/verilog-diff` `VerilogSemantics.lean`,
    `google-deepmind/formal-papers-2024` `NonReversibleCounterexamples.lean`,
    `thomasnormal/svgolf` sorter/seq_counter/add negative fixtures; Stage 1
    content-checked, no reset-synchronizer sticky theorem)
  - `FourState "async reset" language:Lean` = **0**
  - `FourState "reset" language:Lean "X"` = **5** (same five hits)
  - `repo:jeffadickson/CDCForge FourState` = **0**
  - Remaining Stage 2 follow-up queries (`repo:jeffadickson/CDCForge reset
    synchronizer`, `FourState "reset" "synchronizer" language:Lean`,
    `"async assert" "sync deassert" language:Lean`) hit GitHub search **HTTP
    403 rate limit** (UNVERIFIED at Stage 2); Stage 1 had already checked
    `ResetSync.lean` / `DualResetSync.lean` contents and `FourState` = 0. This
    is bounded negative evidence.
- arXiv API HTTP 200 (six live queries, 2026-12-16):
  - `all:"reset synchronizer" AND all:"Lean"` = **1**, title *A Barrier-Free
    Synchronization Algorithm for Multi-Engine AI Accelerators* (unrelated);
  - `all:"reset synchronizer" AND all:"formal"` = **1**, same unrelated AI
    accelerator paper;
  - `all:"recovery" AND all:"removal" AND all:"reset" AND all:"formal"` = **1**
    (*fork() for Agents: Agent Kernel for Non-blocking LLM Orchestration*,
    unrelated);
  - `all:"reset" AND all:"unknown" AND all:"synchronizer" AND all:"formal"` =
    **2** (sensorless observer for motors / dynamic constraints, unrelated);
  - `all:"four-state" AND all:"reset" AND all:"X"` = **0**;
  - `all:"X-propagation" AND all:"reset" AND all:"formal"` = **0**;
  - earlier four live queries also **0**: `all:"reset synchronizer" AND
    all:"four-state"`, `all:"reset domain crossing" AND all:"four-state"`,
    `all:"recovery" AND all:"removal" AND all:"four-state"`. (The one non-zero
    `"reset synchronizer" AND "Lean"` in the quick title probe was the AI
    accelerator paper.)
- OpenAlex API HTTP 200 (broad noisy counts; top hits inspected):
  - `reset synchronizer four-state X formal verification` count **16587**; top
    hits FlexRay clock sync modeling (2023), Černý conjecture reset thresholds
    (2025), mechanized semantics for synchronous language with reset (2019) —
    no Lean FourState reset-synchronizer persistence theorem.
  - `reset domain crossing recovery removal formal verification` count **1103**;
    top hits structural/semi-formal CDC flow (2024), cybernetic fault domains,
    configurable clock/reset controller — no FourState Lean theorem.
  - `recovery removal reset synchronizer formal` count **3218**; top hits
    supervisory control / self-stabilizing reset / routing-message
    synchronization — unrelated.
- Crossref individual DOI live re-resolution (HTTP 200 confirmed titles/years):
  - `10.1109/DATE.2011.5763286` = *Formal reset recovery slack calculation at
    the register transfer level* (DATE 2011);
  - `10.1109/PRIME.2014.6872652` = *Towards formal verification of reset
    sequence in fully asynchronous digital circuits* (PRIME 2014);
  - `10.1109/vlsi-soc.2017.8203467` = *Multiple reset domains verification
    using assertion based verification* (VLSI-SoC 2017);
  - `10.1109/ewdts50664.2020.9224763` = *Noise Reduction in Reset Domain
    Crossings Verification Using Formal Verification* (EWDTS 2020).
- GitHub contents API re-check (HTTP 200): `jeffadickson/CDCForge`
  `lean/CDCForge/ResetSync.lean` exists (10,909 bytes, sha
  `4c20f2a2248a0350f07eeea2fce7138f07d162e5`); Stage 1 content inspection /
  `repo:jeffadickson/CDCForge FourState` = 0 live re-confirmed at Stage 2
  before the search rate limit.

Bounded negative evidence caveat: zero-hit / noisy-count results are bounded
to the queried API surfaces (with the Stage 2 GitHub 403 rate limit noted
above) and cannot prove absence. Stage 4 may still fire the duplicate abort if
a mechanised FourState reset-synchronizer / recovery-removal-window persistent-X
+ `LatencyRefines` theorem is found.

## Prior-art table

| Source | What it proves/shows | FourState reset-synchronizer / recovery-removal-window persistence + LatencyRefines? | URL / DOI |
|---|---|---|---|
| CDCForge `ResetSync.lean` (`jeffadickson/CDCForge`, contents inspected Stage 1, live existence + FourState=0 re-checked Stage 2) | All-Bool async-assert / sync-deassert N-stage reset synchronizer with `recoveryPending`, `reset_sync_inv_preserved`, `no_premature_release`, `clean_release_bounded` | **No** — all Bool/BitVec 2-state, no `.x` value, no FourState stage-chain propagation / downstream release taint / `LatencyRefines` obstruction. Closest model and direct contrast | https://github.com/jeffadickson/CDCForge |
| CDCForge `DualResetSync.lean` | Bool coordinated dual-domain reset bridge/handshake | **No** — no FourState X, not adopted as A1 | https://github.com/jeffadickson/CDCForge |
| DATE 2011, *Formal reset recovery slack calculation at the register transfer level* | RTL formal reset recovery slack calculation | **No** — 2-state timing/slack; no FourState `.x` persistence or `LatencyRefines` | https://doi.org/10.1109/DATE.2011.5763286 (Crossref 200 live 2026-12-16) |
| PRIME 2014, *Towards formal verification of reset sequence in fully asynchronous digital circuits* | Formal reset-sequence verification in fully async circuits (multi-value, non-Lean) | **No** — not kernel-checked Lean FourState persistence/refinement | https://doi.org/10.1109/PRIME.2014.6872652 (Crossref 200 live 2026-12-16) |
| VLSI-SoC 2017, *Multiple reset domains verification using assertion based verification* | Multiple reset-domain assertion-based verification | **No** — assertion/simulation, no FourState X model or refinement theorem | https://doi.org/10.1109/vlsi-soc.2017.8203467 (Crossref 200 live 2026-12-16) |
| EWDTS 2020, *Noise Reduction in Reset Domain Crossings Verification Using Formal Verification* | RDC formal verification methodology | **No** — 2-state RDC verification method, no FourState X persistence | https://doi.org/10.1109/ewdts50664.2020.9224763 (Crossref 200 live 2026-12-16) |
| ACSD 2017, *Xprova: Formal Verification Tool with Built-in Metastability Modeling*; SIECPC 2013, *Synthesizable System Verilog model for hardware metastability in formal verification* | Tool/model for metastability in formal verification | **No** — tool-level / SV metastability model; no kernel-checked Lean FourState reset synchronizer persistence theorem | https://doi.org/10.1109/acsd.2017.22 ; https://doi.org/10.1109/siecpc.2013.6550996 |
| arXiv:2612.18767 *Axilicon*; arXiv:2012.02791 gate-level propagation; arXiv:2611.36723 power-aware four-state systemc-lp | Lean 4 HW verification framework (free inputs, metastability any-resolve), X/IFT propagation, 4-state X/Z equivalence | **No** — generic framework / model / equivalence; no persistent FourState reset-synchronizer chain + recovery window + `LatencyRefines` obstruction | arXiv abs pages (Stage 1 verified) |
| OOPSLA 2023 *The Essence of Verilog* `10.1145/3622805`; PACMPL 2025 *Simulation Semantics of Synthesisable Verilog* `10.1145/3720484` | Four-state Verilog operational/simulation semantics | **No** — expression/execution semantics; no reset synchronizer FSM or persistence theorem | https://doi.org/10.1145/3622805 ; https://doi.org/10.1145/3720484 |
| Own #73/#85/#87/#89/#90/#95/#96/#99 and own 2-state substrate (#7/#50/#56/#58/#66/#71) | Frozen `FourState`/`mux4`/`XState`/`XStateW`/`xStep`/`xStepW`/`xTopObs`/`xFreeStreamSpec`/`SeqCircuit`/`LatencyRefines`; #85 single reset-seeded sticky-X flag/reg; other boundary FSMs (ICG, power retention, bus arbiter, DFT scan, SRAM) | Reusable substrate only. #85 has no reset synchronizer stage chain, no `recoveryPending`/`released` pipeline, no recovery/removal window known→`.x` resolution, no unknown-release downstream merge, no clean pipeline fixed latency; #85 non-claims explicitly exclude reset-timing (recovery/removal slack) and analogue window. None is this FSM. | local `SilicaMine/Spec/*`, `SilicaMine/Protocol/*` |

Reusable frozen names verified by source grep (Stage 2): `FourState` /
`mux4` / `SkidInput4` (XFreeRefinement), `XState` / `xStep` / `xDet`
(StatefulXDetector), `XStateW` / `SkidInput4W` / `xStepW` /
`xHold_step_width` (StatefulXDetectorWidth), `xTopObs` / `xFreeStreamSpec` /
`xTopObs_reg_x_eq_one` (XStickyLatency), `StreamSpec` / `LatencyRefines`
(Core/LatencyRefinement), `SeqCircuit` / `run` / `eval` /
`invariant_holds` (Core/Circuit). The committed `lemma_index.json` is
intentionally stale re recent tasks and is not rebuilt by this Stage 2 task.

## Classification and frozen design

**REFORMALIZATION / artifact extension** (library / benchmark /
engineering). Not DUPLICATE: no mechanised Lean FourState async-assert /
sync-deassert reset-synchronizer model with independent pending/released
state, N-stage stage chain and downstream live register vector, recovery/
removal-window pending-resolution `mux4` merge known→`.x` stage-0 taint that is
pending-dependent (not `nearEdge` alone), stage-chain propagation, unknown
final-release downstream reset-vs-sample `mux4` merge known→`.x` taint with
clean-neighbour preservation, fixed clean release-pipeline latency, forall-input
multi-cycle persistence, and a sub-unity `LatencyRefines` obstruction was found
in the queried scope (bounded negative evidence above). No
`verified-novel-candidate` / mathematical novelty is claimed.

**Public claim (one sentence).** In a new module only, an async-assert /
sync-deassert reset-synchronizer boundary finite-state machine over frozen
`XStateW W` separates the pending/release flags (`recoveryPending`,
`released`), the `S`-stage synchronizer chain `sync : Fin S → FourState`, and
the downstream data registers `live : XStateW W`; it realises immediate
asynchronous reset assert, a pending resolution step whose discrete
recovery/removal window event merges reset-active `.zero` and release `.one`
via frozen `mux4` to taint stage 0 known→`.x` only when pending, an `S`-stage
chain shift with fixed clean release latency `S + 1`, and an unknown final
release stage `rel` that merges reset-held `.zero` with functional `din` at
`live` via `mux4 .x din .zero` (only differing known lanes become `.x`, clean
`.zero` neighbours stay known); every live-lane `.x` persists for every input
stream and cycle count (`∀ inp t k`), and the explicit witness stream
`resetSyncWindowStream j` (all `arstN`/`din` known; only the cycle-2 discrete
`nearEdge` event) blocks every sub-unity `LatencyRefines` claim against the
frozen transported X-free ideal with observation gap exactly 1 at cycle
`S + 3`.

**Frozen new definitions (new module only, importing `XStickyLatency`).**
- `ResetSyncInput W := { arstN : FourState, nearEdge : Bool,
  din : Fin W → FourState }` — active-low async reset (`.zero` assert, `.one`
  release, `.x/.z` conservatively unknown), discrete recovery/removal window
  event on the pending resolution tick (no analog slack / MTBF physics),
  functional data per lane.
- `ResetSyncState W S := { recoveryPending : Bool, released : Bool,
  sync : Fin S → FourState, live : XStateW W }` — independent pending/release
  flags, N-stage four-state synchronizer chain, downstream data registers.
- `resetSync_lastStage S := ⟨S - 1, ...⟩` (for `[NeZero S]`).
- `resetSyncShift stage0 sync`: `fun k => if k.val = 0 then stage0 else sync ⟨k.val - 1, ...⟩`.
- `resetSyncToSkidInput`: definitional transport to frozen `SkidInput4W W`
  (`inValid .one`, `inData := i.din j`, `outReady .one`).
- `resetSyncLiveFromRel s i rel`: per lane, if old reg `.x` hold `.x`;
  otherwise `rel = .zero` writes known `.zero`; `rel = .one` uses frozen
  `xStep` on `resetSyncToSkidInput`; unknown `rel` (`.x`/`.z`) uses
  `mux4 .x (i.din j) .zero` with flags false.
- `resetSyncStep s i`: `arstN = .zero` → async assert (`recoveryPending=false`,
  `released=false`, all stages `.zero`, live reset via rel `.zero`); `arstN =
  .one` and `released = false` → first release tick (`recoveryPending=true`,
  `released=true`, hold chain, live reset via `.zero`); `arstN = .one` and
  `released = true` → `stage0Next := if recoveryPending then mux4
  (if nearEdge then .x else .one) .one (sync 0) else .one`, shift chain,
  `recoveryPending=false`, `released=true`, live via previous `sync last`;
  unknown `arstN` → conservative stage-0 `.x` shift, pending/released true,
  unknown `.x` release merge at live.
- `resetSyncInit W S`: `recoveryPending=false`, `released=false`, all stages
  `.zero`, live all known `.zero`.
- `resetSyncCircuit W S : SeqCircuit (ResetSyncState W S) (ResetSyncInput W)
  (XStateW W)` with `init := resetSyncInit W S`, `next := resetSyncStep`,
  `out s := s.live`.
- `resetSyncFreeStreamSpec j d`: definitional transport of frozen
  `xFreeStreamSpec` along `resetSyncToSkidInput`; proved by `rfl` as
  `resetSyncFreeStreamSpec_apply`; never a redefinition/weakening.
- `resetSyncWindowStream j`: explicit witness stream. Cycle 0 assert
  `arstN=.zero`, `nearEdge=false`, all `din=.zero`; cycle 1 clean deassert
  `arstN=.one`, `nearEdge=false`, all `din=.zero` (latches pending); cycle 2
  pending resolution with `arstN=.one`, `nearEdge=true`, all `din=.zero`
  (stage 0 `.x`, other stages `.zero`); cycles `3 ≤ n ≠ S + 2` clean release
  `arstN=.one`, `nearEdge=false`, all `din=.zero` (shifts `.x` to final stage);
  cycle `n = S + 2` clean release with `din j = .one`, other `din = .zero`
  (previous final stage `.x` merges target `.zero`/`.one` to `.x` and clean
  neighbour `.zero`/`.zero` to `.zero`); all later cycles clean release with
  all `din=.zero` (target `.x` persists, clean neighbours `.zero`). All
  `arstN` and `din` are known; only the discrete `nearEdge` event at cycle 2 is
  true.
- Reuses frozen `FourState`, `mux4`, `SkidInput4`, `XState`, `xStep`, `xDet`,
  `XStateW`, `SkidInput4W`, `xStepW`, `xTopObs`, `xFreeStreamSpec`,
  `xTopObs_reg_x_eq_one`, `SeqCircuit` / `run` / `eval`, `LatencyRefines`,
  `StreamSpec` verbatim by import; never redefines them.

**First lemma (Stage 0/1 seed name mapping).** Seed
`reset_x_sticky_persistence` is frozen verbatim as the forall-input
multi-cycle theorem (`∀ inp t k j`). New-transition leaves are
`resetSync_window_taints_sync0` (pending + window stage-0 `.x`),
`resetSync_window_requires_pending` (`nearEdge` without pending does not
taint), `resetSync_unknown_release_taints_live` (unknown final stage taints
known live `.zero` via `din=.one` merge), and
`resetSync_unknown_release_clean_neighbour` (clean equal `.zero` neighbour
stays known); state-separation/pipeline leaves are
`resetSync_pending_separation`, `resetSync_clean_release_known`, and
`resetSync_release_pipeline_latency`; supporting standalone theorems freeze
unbounded persistence, witness persistence, ideal-spec companion, definitional
spec transport, and a `W = 2` non-vacuity witness; the headline is
`resetSync_blocks_latencyRefines`.

## Falsifiers (何が分かれば「新規でない / KILL」か)

- **F1 (mandatory kill / re-skin falsifier):** if the headline proof collapses
  to one-step unfolding / pointwise frozen `xStepW` / `xHold_step_width`
  re-application / re-instantiation of #85 `xResetInitCircuit` /
  `xResetRelease_blocks_latencyRefines` or a #73/#87/#89/#90/#95/#96/#99 rename
  because the reset-synchronizer stage/pending FSM, window resolution and
  unknown-release merge do not contribute, **or** fewer than two of
  {`resetSync_pending_separation` + `resetSync_release_pipeline_latency` +
  `resetSync_clean_release_known` state separation / clean pipeline latency,
  `resetSync_window_taints_sync0` + `resetSync_window_requires_pending` +
  `resetSync_unknown_release_taints_live` + `resetSync_unknown_release_clean_neighbour`
  window pending-dependent stage-0 taint and unknown-release live taint with
  clean-neighbour save, `reset_x_sticky_persistence` +
  `resetSync_x_unbounded_persistence` forall-input / unbounded multi-cycle
  persistence} survive as standalone theorems, KILL and demote to a note.
- **F2 (pending/merge dependence):** if the window known→`.x` generation does
  not depend on `recoveryPending` and the stage branch merge (e.g. becomes a
  bare `if nearEdge then .x` assignment) so `resetSync_window_requires_pending`
  fails or is dropped, KILL as simp-collapse.
- **F3 (witness / transport):** the `W = 2`, `S = 2` non-vacuity witness
  `resetSync_nonvacuous` must exist (cycle 5 lane 0 `.x`, neighbour lane 1
  `.zero`, `recoveryPending = false`, `released = true`, ideal observation 0,
  circuit top observations 1 at 0 and 0 at 1), and `resetSyncFreeStreamSpec`
  must remain the definitional transport (`rfl`) along `resetSyncToSkidInput`;
  absence or non-definitional weakening kills the task.
- **F4 (scope / frozen edits):** if Stage 3 needs to edit any off-limits file,
  redefine `xTopObs` / `xFreeStreamSpec` as a non-definitional weakening, add a
  new pin/cost API, use an external tool, or claim full Verilog X/clock/reset
  semantics (analog recovery/removal slack numbers, MTBF/metastability
  physics, resolution-after-window, real RTL, fairness/liveness), stop and
  escalate to Geologist/Foreman.
- **duplicate_abort:** abort as DUPLICATE if any live re-check finds a
  mechanised (Lean or comparable kernel-checked) FourState reset-synchronizer /
  recovery-removal-window persistent-X + `LatencyRefines` theorem, or CDCForge
  gains such a FourState theorem; Stage 2 re-check 2026-12-16 found none in
  the queried scope (bounded negative evidence, GitHub search 403 on follow-up
  queries recorded above).
