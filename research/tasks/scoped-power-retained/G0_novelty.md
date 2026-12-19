# G0 novelty — issue #114 `scoped-power-retained` (Scoped Recovery A3: power-retention retained-only protocol positive latency recovery, both-clause necessity, unique namespace resolution)

- **Task id**: `scoped-power-retained` (candidate A3 of #109 `scoped-recovery-yosys-x`)
- **Issue**: [#114](https://github.com/kyama17/SilicaMine/issues/114)
- **Date**: 2026-12-19 (Stage 2)
- **Stage 0 / Stage 1 record**: `research/tasks/scoped-recovery-yosys-x/STAGE0.md` §3 A3;
  `research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean` (typechecked, exit 0);
  issue #114 body, human Gate 1 approval comment 2026-12-19, and Stage 1 survey comment
  (ledger commit `06d922c`), read in full.
- **Public claim (one sentence)**: on the already-frozen #90 multi-phase `save -> off -> restore`
  power-domain boundary `powerCircuit` and #85 reset-seeded boundary, add in a uniquely named new
  module only the protocol-scoped latency relation `PowerScopedLatencyRefines P obs ε l C F` with
  exact conservativity/error monotonicity and **contravariant** protocol-monotonicity laws against
  frozen `LatencyRefines` (with a kernel regression witness refuting the reversed #112 orientation),
  kernel-check positive zero-error recovery under the retained-only save plus known-din protocol
  `PowerRetainedReadProtocol j` for all `W, j, l` via the new multi-cycle invariant `PowerTargetInv`
  (not a wrapper of #90 `powerStickyInv`/`powerStickyInv_run`), and kernel-check clause-wise necessity
  for **both** clauses — #90 `powerLostStream j` for keep and the new `powerUnknownDinStream j` for
  known data — each with clause isolation, stream sharpness, and a protocol-level `∀ ε < 1`
  counterexample, plus a W=2 multi-phase non-vacuity witness, concrete `xTopObs` value mismatch,
  and #85 separation. Frozen `LatencyRefines`, 9 boundary modules, generated files and
  #112/#113/#121 files/worktrees are untouched. **Not** a full Verilog X semantics and **not** a
  mathematical novelty claim.

The authoritative machine-readable value is also recorded in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API/GitHub code-search and Stage 2 local/live spot-checks found UPF/power-intent formal verification, four-state Verilog semantics, power-gating/retention four-state simulation/equivalence, Lean 4 hardware frameworks, own X-boundary artifacts (#90/#85/#73/#27/#14/#53), and own adjacent scoped-recovery tasks (#112/#113), but no Lean mechanization of a uniquely named protocol-scoped latency-refinement relation over the multi-phase save/off/restore power-domain boundary with exact conservativity, correct contravariant protocol monotonicity, positive multi-cycle retained-only+known-din recovery via a target knownness invariant, and independent clause-wise keep/known-din necessity witnesses. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #90 (`XPowerRetention`), #85 (`XResetSticky`), #73 (`XStickyLatency`), #27 (`LatencyRefinement`) and #14/#53 (`XFreeRefinement` / `StatefulXDetector`). **No mathematical novelty, no power-domain timing/physics/retention novelty, no full Verilog X semantics novelty claimed.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive interface + invariant + dual-clause protocol characterization artifact** over the frozen multi-phase power-domain boundary, not a new theorem template. Certainty comes from: (a) exact interface conservativity `PowerScopedLatencyRefines PowerUnrestrictedProtocol ↔ LatencyRefines`, transport, error monotonicity and **contravariant** protocol monotonicity, so the new relation is a conservative extension and its direction is logically correct; (b) a kernel-checked regression witness refuting #112's reversed orientation at `P = PowerRetainedReadProtocol j`, `Q = PowerKnownDinOnlyProtocol j`, `ε = 0 < 1`; (c) the positive theorem is not a 1-step `simp` or #90/#85 rephrase — it needs the new multi-cycle target-cell invariant `PowerTargetInv` over `powerCircuit.run` with all 16 mode × command branches of `powerStep`, consuming both protocol clauses; (d) both protocol clauses have independent isolation/sharpness/protocol-level counterexamples, including the new `powerUnknownDinStream j` cycle-0 active-run unknown-din sample with sticky persistence via #90 `power_x_sticky_persistence`; (e) a concrete observer-mismatch witness proves known 0/1 data-value equality is false under the protocol while `xTopObs` sees both sides as 0, so no overclaim is needed; (f) #85 `xResetInitCircuit` satisfies the all-known active power stream but stays `.x` at `ε = 0`, proving reset-origin boundary separation rather than re-skin; (g) concrete clean/negative/W=2 multi-phase non-vacuous witnesses and no frozen edits. |
| **Value statement** | Value is the *certainty* that the protocol-scoped power-retention recovery interface, its correct orientation laws, its new knownness invariant, and both-clause necessity boundaries close additively over the frozen #90/#85 models with concrete, non-vacuous, kernel-checkable witnesses — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Frozen #90 `powerCircuit`/`powerStep`/`powerFreeStreamSpec`/`powerLostStream`/`power_x_sticky_persistence` + #85 `xResetInitCircuit` + frozen `LatencyRefines`/`xTopObs`: additive uniquely named `PowerScopedLatencyRefines` relation with conservativity, error monotonicity and contravariant protocol monotonicity (reversed orientation refuted); positive zero-error recovery for all `W, j, l` under `PowerRetainedReadProtocol j` via the new `PowerTargetInv` run invariant; independent clause-wise necessity streams and protocol-level counterexamples isolating `PowerSaveKeeps j` (#90 `powerLostStream j`, known-din satisfied) and `PowerDinKnown` (new `powerUnknownDinStream j`, keep vacuous); concrete W=2 multi-phase `save -> off -> restore` non-vacuity witness; concrete `xTopObs` known-value mismatch witness; and #85 reset-seeded boundary separation at `ε = 0`." |
| **Proceed to stage 3?** | **Yes**, subject to kill criteria in §6 and contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). |
| **Gate 1 RFC** | **Granted 2026-12-19** by human approval for additive `ScopedLatencyRefines` without changing frozen `LatencyRefines`, 9 boundary modules or generated files. This task uses uniquely named `PowerScopedLatencyRefines` in new module `SilicaMine/Spec/ScopedPowerRetained.lean` and records full SHA-256 anchors in `definitions_frozen`. |
| **Cross-task hazard** | #112's unmerged worktree/module `SilicaMine/Spec/ScopedLatencyRefines.lean` / `SilicaMine.Spec.ScopedLatencyRefines` and #113's merged module `SilicaMine/Spec/ScopedSramExclusive.lean` / `SilicaMine.Spec.ScopedSramExclusive` are **not** edited or touched. This task's module path `SilicaMine/Spec/ScopedPowerRetained.lean`, module/namespace `SilicaMine.Spec.ScopedPowerRetained`, and prefixed declaration names (`PowerScopedLatencyRefines`, `PowerRetainedReadProtocol`, `PowerProtocolWithoutKeep`, `PowerProtocolWithoutKnownDin`, `PowerTargetInv`, `powerScoped_*`, `power_scoped_*`, `powerUnknownDinStream*`, `powerLostStream_*`, etc.; helpers private or nested) avoid duplicate global declarations so all modules can later be imported in `SilicaMine.lean`. |
| **#112 erratum lesson** | #112's `ScopedLatencyRefines_mono_protocol` was logically reversed. This contract freezes the **contravariant** direction `(∀ inp, Q inp → P inp) → PowerScopedLatencyRefines P ... → PowerScopedLatencyRefines Q ...` (equivalently `P ⊆ Q` yields `Scoped Q → Scoped P`) and a regression theorem refuting the reversed orientation using positive retained recovery vs keep-clause failure at `ε = 0 < 1`. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-19, recorded in issue #114 Stage 1 comment; not re-fabricated)

- **Local registry** `python3 scripts/mine_map.py check "<topic>" --external`:
  `PowerRetainedReadProtocol` / `powerUnknownDinStream` / `PowerProtocolWithoutKeep` /
  `power_scoped_reversed_protocol_orientation_counterexample` → CLEAR_TO_MINE (exit 0);
  `power_scoped_retained_latencyRefines` / `power_scoped_blocks_if_admits_lost` →
  SIMILAR_EXISTS (exit 12, own #90 `spec_x_power_retention` only);
  topic queries (`protocol-scoped power retention latency refinement positive recovery`,
  `power retention four-state X latency`, `retained-only save protocol power domain`,
  `power domain retention latency recovery theorem`) → SIMILAR_EXISTS (exit 12, own X/proto
  substrate only); `ScopedLatencyRefines` / `PowerScopedLatencyRefines` → IN_PROGRESS (exit 11,
  **own #112 unmerged worktree substring match only, not external prior art**); no
  `ALREADY_MINED`.
- **arXiv API HTTP 200**: zero-hit: `all:"power retention" AND all:"formal"`=0,
  `all:"X propagation" AND all:"power gating"`=0, `all:"power_scoped_retained_latencyRefines"`=0,
  `all:"ScopedLatencyRefines"`=0. Other topical queries were 429/timeout and recorded
  **UNVERIFIED**. ID checks: systemc-lp `2611.36723v2` (UPF power gating/isolation/state retention
  + four-state X/Z simulation/equivalence, C++17 SystemC, Btor2/SystemVerilog proofs, no Lean
  kernel protocol-scoped latency recovery), Axilicon `2612.18767v1` (Yosys→Lean, undefined-value
  free inputs, refinement proofs, no four-state/retention/latency recovery), LeanHardware
  `2612.05355v3`, InFormal `2612.05161v2`, BMC `2512.06643v1`. Rtl2lean `2607.16855` /
  CircuitProver `2607.27259` bibliographically confirmed via OpenAlex DOI because arXiv API gave
  timeout/429.
- **OpenAlex HTTP 200**: broad `search` 6 items were UPF application prior art (PNAS India 2026,
  ICCAD 2024, InFormal, etc.) or unrelated noise only. `filter=title_and_abstract.search:` 7
  queries: `protocol-scoped latency refinement hardware`=2 (unrelated),
  `four-state power gating retention formal`=9 (top systemc-lp, rest unrelated),
  `power domain retention X propagation formal`=1 (unrelated),
  `retention register four-state logic`=16 (noise),
  `Lean four-state hardware power retention`=1 (unrelated),
  `save restore power domain latency theorem`=0, `protocol-scoped refinement Lean`=4 (unrelated).
- **Crossref HTTP 200**: DAC 2010 `10.1145/1837274.1837469`, TVLSI 2013
  `10.1109/tvlsi.2011.2180548`, ISQED 2014 `10.1109/isqed.2014.6783382`, ICCAD 2024
  `10.1145/3676536.3676758`, TCSI 2015 `10.1109/tcsi.2014.2373031`, VTS 2015
  `10.1109/vts.2015.7116288`, VLSID 2017 `10.1109/vlsid.2017.43`, PNAS India A 2026
  `10.1007/s40010-026-01255-3`, TVLSI 2019 `10.1109/tvlsi.2019.2906820`, Chen OOPSLA 2023
  `10.1145/3622805`, Lööw PACMPL 2025 `10.1145/3720484`, Choi–Kim–Kang 2025
  `10.1145/3763084` — all titles/years matched, no correction needed.
- **GitHub code search**: `PowerRetainedReadProtocol`, `PowerScopedLatencyRefines`,
  `power_scoped_retained_latencyRefines`, `ScopedLatencyRefines`,
  `power_scoped_blocks_if_admits_lost`, `PowerTargetInv`, `FourState retention`,
  `"power gating"`, `"retention flop"`, control `LatencyRefines` all returned `total_count=0`.
  Control also returned 0, so these are recorded **UNVERIFIED / non-diagnostic**.
- **Bounded caveat**: zero-hit/noise results are bounded to queried API surfaces and not a proof
  of absence. Stage 1 did not claim novelty; Stage 2 classifies as REFORMALIZATION.

### Stage 2 observation record and local verification (2026-12-19, this agent)

- **Local registry** `python3 scripts/mine_map.py check "<query>" --external`:
  - `PowerTargetInv` → **CLEAR_TO_MINE (exit 0)**
  - `PowerRetainedReadProtocol` → **CLEAR_TO_MINE (exit 0)**
  - `PowerProtocolWithoutKeep` → **CLEAR_TO_MINE (exit 0)**
  - `PowerProtocolWithoutKnownDin` → **CLEAR_TO_MINE (exit 0)**
  - `powerUnknownDinStream` → **CLEAR_TO_MINE (exit 0)**
  - `powerScoped_retained_run_invariant` / `power_scoped_retained_latencyRefines` →
    own #90 substrate only SIMILAR_EXISTS (exit 12; no external prior art)
  - `power_scoped_retained_recovery_and_clause_necessity` → **SIMILAR_EXISTS (exit 12)** — own
    `spec_x_power_retention` / `spec_x_reset_sync` / `spec_fifo_depth_harness` substrate only; no
    external prior art.
  - `PowerScopedLatencyRefines` → **IN_PROGRESS (exit 11)** — substring-matched own #112 unmerged
    `ScopedLatencyRefines` worktree (`task/scoped-reset-sync`, 29 theorems, own worktree only; not
    external prior art). The nested namespace `SilicaMine.Spec.ScopedPowerRetained` and prefixed
    names (`PowerScopedLatencyRefines`, `powerScoped_*`, `power_scoped_*`) are globally distinct
    from #112's `SilicaMine.Spec.ScopedLatencyRefines` and #113's
    `SilicaMine.Spec.ScopedSramExclusive.SramScopedLatencyRefines`; no `ALREADY_MINED`.
  - Exit-code convention in `scripts/mine_map.py`: 0 = CLEAR_TO_MINE, 10 = ALREADY_MINED,
    11 = IN_PROGRESS, 12 = SIMILAR_EXISTS.
- **arXiv API live (Stage 2, HTTPS HTTP 200)**:
  - `all:"power retention" AND all:"latency refinement"` = **0**
  - `all:"protocol-scoped" AND all:"power"` = **0**
  - `all:"PowerScopedLatencyRefines"` = **0**
  - `all:"ScopedPowerRetained"` = **0**
- **OpenAlex live (Stage 2, HTTP 200)**:
  - `title_and_abstract.search:protocol-scoped power retention latency refinement` = 1, top item
    is an unrelated construction-project payment-delay/blockchain review (noise).
  - `title_and_abstract.search:power retention four-state formal` = 8, top items are unrelated
    virtual-reality motor rehabilitation, sport sponsorship, and MSME accounting reviews (noise).
  - `title_and_abstract.search:PowerRetainedReadProtocol` = **0**.
- **GitHub code search live (Stage 2)**: unauthenticated REST returned HTTP **401 Requires
  authentication**; recorded **UNVERIFIED** rather than claiming zero hits. Stage 1 authenticated
  results remain the only code-search evidence.
- **Frozen SHA-256 re-measured locally (2026-12-19)**:
  `Core/LatencyRefinement.lean` `32e8de4cac54f204f689f0b2107a1109d21fc081e72745b7d7fda1e9cfed18d0`,
  `Core/Circuit.lean` `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b`,
  `Spec/XPowerRetention.lean` `c4ab915bdf33936c57fc93f0e4b6f2676854587bb0cdfa00a85f09d1456f9139`,
  `Spec/XResetSticky.lean` `75d3a53f1df009a0f5a886285f2127695749474da674592f95dad0cd4d9b1954`,
  `Spec/XStickyLatency.lean` `bc098be6a3243cfe08416c7bb70fa926e9e25d96e0a0b3b345b9865d14b7cf2d`,
  `Spec/StatefulXDetector.lean` `b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1`,
  `Spec/StatefulXDetectorWidth.lean` `ceb81a30bab85d3ef6af9f52c498df814da090cfbced21c53258cc16d451455c`,
  `Spec/XFreeRefinement.lean` `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a`,
  `Spec/XSramCollision.lean` `c463da53…`, `Spec/XSramUninit.lean` `2895a3b7…`,
  `Spec/XBusArbiter.lean` `ee14aa24…`, `Spec/XDftScan.lean` `808efb19…`,
  `Spec/XClockGate.lean` `95da8d3b…`, `Spec/XResetSync.lean` `da7a574a…`,
  `SilicaMine.lean` `c37a7f111f6ce852b930221a59f7d3feaf5b6f8771562ae7ba3ed38d1b721f89`,
  `scripts/check_axioms.lean` `0dfca63aa48632698b17c8151bab06b0bd4d6ee434a2f304750ef18c0fccb489`.
  The last two fixed append-only anchors shifted from the Stage 1 prefixes (`89c100e6…`,
  `8972fff3…`) because merged #113/#115/#116 appended their import lines / `#print axioms`
  blocks to `main`; full list for all boundary modules/dependencies/anchors is in
  `contract.json#definitions_frozen`. No frozen file was edited.
- **Local verification of Stage 2 artifacts**: `sketches/Skeleton.lean` typechecks with
  `lake env lean` exit 0 under `set_option autoImplicit false` (only `sorry` warnings; 24 frozen
  theorem signatures). A scratch Lean file outside the repo
  (`/tmp/opencode/ScopedPowerRetainedFeasibility.lean`, not committed) typechecked exit 0 with
  closed proofs for all 24 theorem statements: interface laws, positive `PowerTargetInv`
  multi-cycle invariant/recovery (16 mode × command branches), both clause
  isolation/sharpness/protocol counterexamples, reversed-orientation regression, vacuity/negative
  witnesses, W=2 multi-phase non-vacuity, observer value-mismatch witness, and #85 separation,
  confirming feasibility without frozen edits.
- **Bounded negative evidence caveat**: zero-hit searches are bounded to queried API surfaces and
  are not a proof of absence. Yosys/Verilog semantics, UPF power-intent verification, and 4-state
  value tables are background, not novelty evidence; the trusted base is the frozen Lean model.

## 3. Stage 1 safeguards mapped to Stage 2 frozen contract

| Safeguard | How frozen |
| --- | --- |
| 1. Frozen untouched / unique namespace | `definitions_frozen` records full SHA-256s for `LatencyRefinement`, `Circuit`, `CostRefinement`, `XPowerRetention`, `XResetSticky`, `XStickyLatency`, `StatefulXDetector`, `StatefulXDetectorWidth`, `XFreeRefinement`, `XOptimismCheck`, `RtlCost`, `RtlSkid`, `SyncFifo`, all 9 boundary modules (#73/#85/#87/#89/#90/#95/#96/#99/#100), `SilicaMine.lean`, `scripts/check_axioms.lean`, and null hash for the new Stage 3 module. New module is `SilicaMine/Spec/ScopedPowerRetained.lean` with module/nested namespace `SilicaMine.Spec.ScopedPowerRetained` and prefixed declarations avoiding #112's `ScopedLatencyRefines` and #113's `SramScopedLatencyRefines`; helpers private/nested. Generated files and #112/#113/#121 worktrees are off-limits. Import only for #112/#113. |
| 2. Non-wrapper headline + corrected interface laws | Headline `power_scoped_retained_recovery_and_clause_necessity` pairs positive recovery with protocol-level counterexamples for **both** clause omissions. Supporting theorems freeze `powerScoped_unrestricted_iff` (exact conservativity), `powerScoped_of_latencyRefines`, `powerScoped_mono_error`, and the **contravariant** `powerScoped_mono_protocol_contravariant` (`Q ⊆ P` implies `Scoped P → Scoped Q`). Reversed orientation is forbidden; `power_scoped_reversed_protocol_orientation_counterexample` refutes it using P=`PowerRetainedReadProtocol j`, Q=`PowerKnownDinOnlyProtocol j` at `ε = 0 < 1`. Positive recovery consumes new `PowerTargetInv` multi-cycle run invariant (`powerScoped_retained_run_invariant`), not a wrapper of #90 `powerStickyInv`/`powerStickyInv_run`. Sharpness consistency across inclusion is frozen by `power_scoped_blocks_mono_wider_protocol` and `..._unknown_din`. |
| 3. Clause-wise necessity for both clauses | Split predicates `PowerDinKnown` and `PowerSaveKeeps j`; omission protocols `PowerProtocolWithoutKeep := PowerDinKnown` and `PowerProtocolWithoutKnownDin j := PowerSaveKeeps j` (plus alias `PowerKnownDinOnlyProtocol j`). Keep: #90 `powerLostStream j` with `powerLostStream_clauses` (known-din satisfied, keep violated at cycle 1 with save/keep j=false), stream sharpness `power_scoped_blocks_if_admits_lost`, protocol counterexample `power_scoped_drops_keep_counterexample`. Known-din: new `powerUnknownDinStream j` (cycle-0 active run `din j=.x`, other cells `.one`, later all-known, no save so keep vacuously satisfied) with `powerUnknownDinStream_reg_x_at_eval` via `power_x_sticky_persistence`, `powerUnknownDinStream_spec_zero`, `powerUnknownDinStream_clauses` (keep satisfied, known-din violated at cycle 0), stream sharpness `power_scoped_blocks_if_admits_unknown_din`, protocol counterexample `power_scoped_drops_known_din_counterexample`. |
| 4. Vacuity / negative / #85・#90 separation / observer limitation | Frozen concrete all-known active-run witness `powerRetainedReadProtocol_witness` (`powerActiveKnownStream`), negative protocol witnesses `powerRetainedReadProtocol_rejects_lost` and `powerRetainedReadProtocol_rejects_unknown_din`, concrete W=2, j=0 multi-phase `save -> off -> restore` non-vacuity `power_scoped_nonvacuous` (`powerRetainedTargetStream`: target cell 0 retained known `.one`, neighbor 1 lost `.x`, eval cycle 4 mode restore, circuit top obs `(0,1)` vs ideal `(0,0)`); concrete observer mismatch `power_scoped_observer_value_mismatch` (circuit `.cst false` vs ideal `.cst true`, both `xTopObs=0`); #85 separation `power_scoped_reset_sticky_separation` (`xResetInitCircuit` keeps `.x` and fails at `ε=0` even under the all-known active power stream; reset-seeded circuit has no power mode/save/off/restore/retMask). `nl_spec`/non-claims explicitly state `xTopObs` is `.top`-only, both positive observations 0, `l` observationally degenerate, no known 0/1 data-value equality (false under P), no new observer, no real timing/analytics/retention physics. #90 re-skin distinction recorded: new knownness invariant + both clause necessity, not wrapper of `powerStickyInv`. |
| 5. Audit plan | Implementer mutants planned 8 (drop known-din clause, drop keep clause, wrong target cell, off-branch no-taint/retention inversion, `PowerTargetInv` shadow-known/retMask implication drop, sharpness/`ε` weakening, observer data-value substitution, reversed protocol monotonicity direction); Stage 4 independent mutant plan >=1 (`indep_*.lean`, `--require-independent-mutants 1`); stdlib exact-arithmetic crosscheck `scripts/crosscheck/scoped-power-retained.py` for small W in {2,3} with exact 16-entry mode × command four-state transition tables, P membership/negation, PowerTargetInv multi-cycle knownness, save/off/restore taint persistence, both clause counterexamples, interface laws and contravariant orientation, reversed orientation refutation, non-vacuity, observer mismatch, #85 separation, sabotage detection; axiom whitelist `[propext, Classical.choice, Quot.sound]`; `verify.sh` exit 0. |
| 6. Non-claims | No external publication or artifact-v1.6/Zenodo/alphaXiv metadata changes; no new pin/Yosys rerun; no full Verilog X semantics (Z/tri-state/multiple drivers/delay/scheduling); no analog power-domain retention/leakage/timing physics; no new known-bit value observer (separate Gate 1); no edits to #112/#113/#121 files/worktrees. |

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Own #90 `x-power-retention`: `XPowerRetention` | issue #90; `SilicaMine/Spec/XPowerRetention.lean`; frozen SHA `c4ab915b…` | multi-phase `save -> off -> restore` power-domain FSM with mode/shadowValid/retMask/live/shadow; off taints known non-retained live cell to `.x`; retained neighbour preserved; restore reloads retained only; lost `.x` persists (`power_x_sticky_persistence`); `powerLostStream` blocks universal `LatencyRefines` for all `ε<1` | Negative obstruction only for `∀ inp`; no protocol-scoped relation, no positive retained-only recovery, no interface conservativity/contravariant orientation, no known-din-only necessity witness, no new knownness invariant. **Substrate imported only, not the claim.** |
| 2 | Own #85 `x-reset-sticky`: `XResetSticky` | issue #85; `SilicaMine/Spec/XResetSticky.lean`; frozen SHA `75d3a53f…` | reset-seeded `xResetInitCircuit` keeps `.x` for every input/time despite flag clearing; blocks universal `LatencyRefines` for all `ε<1` | Different boundary/model: single reset origin, no power mode/save/off/restore/retMask, no protocol-scoped retained recovery; imported only to freeze the separation witness that `xResetInitCircuit` is not recovered under the all-known active power stream. **Not a re-skin.** |
| 3 | Own #73 `XStickyLatency` | issue #73; `SilicaMine/Spec/XStickyLatency.lean`; SHA `bc098be6…` | `xTopObs` (`.top`→1 else 0), `xFreeStreamSpec`, sticky-X latency blind spot | Static observer/ideal only; no protocol-scoped relation, no power protocol clauses, and `xTopObs` is not a known-value equality observer. |
| 4 | Own #27 `LatencyRefinement` | issue #27; `Core/LatencyRefinement.lean`; SHA `32e8de4c…` | frozen `LatencyRefines`, weakening/register/seq composition, pipeline latency | Universal `∀ inp`; no input-stream protocol predicate, no conservativity theorem with a scoped relation, no contravariant orientation law. |
| 5 | Own #14/#53 `XFreeRefinement` / `StatefulXDetector` / #67 width lift | `SilicaMine/Spec/` SHAs `a1667ac4…`, `b596f06c…`, `ceb81a30…` | four-state value layer, stateful X detector `xStep`/`xDet`, width lift | Base value/state layer only; no protocol-scoped latency recovery over the power FSM or clause necessity artifact. |
| 6 | Own #112 `scoped-reset-sync` (unmerged) and #113 `scoped-sram-exclusive` | issues #112/#113; separate boundaries/jobs | additive scoped latency interface + reset-synchronizer clean-release recovery (and SRAM R/W-exclusive recovery) | Distinct physical boundaries and protocol clauses (nearEdge/arstN/din vs SRAM exclusivity/known din vs power save-keep/known din); #112's monotonicity statement was reversed and its worktree is untouched here; #113 module is untouched. #114 uses unique module/nested namespace/declaration names and the corrected contravariant orientation plus reversed-direction regression. Not a duplicate. |
| 7 | UPF/power-intent formal verification: DAC 2010 `10.1145/1837274.1837469`, TVLSI 2013 `10.1109/tvlsi.2011.2180548`, ISQED 2014 `10.1109/isqed.2014.6783382`, ICCAD 2024 `10.1145/3676536.3676758`, TCSI 2015 `10.1109/tcsi.2014.2373031`, VTS 2015 `10.1109/vts.2015.7116288`, VLSID 2017 `10.1109/vlsid.2017.43`, PNAS India A 2026 `10.1007/s40010-026-01255-3`, TVLSI 2019 `10.1109/tvlsi.2019.2906820` | live Crossref/OpenAlex Stage 1 (titles/years matched) | UPF power-intent, power-gating/isolation/retention verification flows and applications | Engineering/formal-flow literature for UPF and power intent; no Lean 4 kernel-checked protocol-scoped latency-refinement relation, no target knownness invariant over a 16-branch save/off/restore FSM, no keep/known-din clause-isolation artifact. |
| 8 | systemc-lp `2611.36723v2`; Axilicon `2612.18767v1`; Rtl2lean `2607.16855v1`; CircuitProver `2607.27259v1`; LeanHardware `2612.05355v3`; InFormal `2612.05161v2`; BMC `2512.06643v1` | live arXiv Stage 1 / OpenAlex DOI | systemc-lp: UPF power gating/isolation/state retention + four-state X/Z simulation/equivalence with C++17/Btor2/SystemVerilog proofs; Axilicon: Yosys→Lean two-state/free-input refinement; others: Lean 4 HW frameworks/informal semantics/BMC | systemc-lp has no Lean kernel protocol-scoped latency recovery and no clause-necessity artifact; Axilicon treats undefined as two-state free inputs, no 4-state persistent X/power-retention recovery; remaining frameworks lack the frozen power-FSM protocol characterization. |
| 9 | Chen et al. OOPSLA 2023 `10.1145/3622805`; Lööw PACMPL 2025 `10.1145/3720484`; Choi–Kim–Kang 2025 `10.1145/3763084` | live Crossref/OpenAlex Stage 1 | four-state Verilog operational/simulation semantics; two-state foundational Verilog (Choi is 2-state, no X/Z) | General semantics foundations; no power-retention protocol-scoped latency recovery theorem, no keep/known-din clause-wise witness artifact. |
| 10 | X-optimism methodology (Sutherland DVCon 2013, Greene–Salz–Booth SNUG 2012, etc.) | Stage 0/Stage 1 background | X-optimism taxonomy/removal/analysis techniques | Methodology/background only; not a kernel-checked protocol-scoped latency recovery + both-clause necessity theorem. |
| 11 | Own #87/#89/#95/#96/#99/#100 boundary modules | `SilicaMine/Spec/` boundary modules; SHAs in contract | negative universal `LatencyRefines` obstructions per physical boundary | All negatives for universal `∀ inp`; none adds a scoped positive relation over the power-domain FSM with interface laws and both-clause necessity. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module
`SilicaMine/Spec/ScopedPowerRetained.lean` (module/nested namespace
`SilicaMine.Spec.ScopedPowerRetained`); new definitions
`PowerScopedLatencyRefines`, `PowerUnrestrictedProtocol`, `PowerDinKnown`,
`PowerSaveKeeps`, `PowerRetainedReadProtocol`, `PowerProtocolWithoutKeep`,
`PowerProtocolWithoutKnownDin`, `PowerKnownDinOnlyProtocol`, `PowerTargetInv`,
witness streams `powerActiveKnownStream`, `powerUnknownDinStream`,
`powerDataMismatchStream`, `powerRetainedTargetStream`; interface
conservativity, transport, error monotonicity and correct contravariant
protocol monotonicity with reversed-orientation regression; positive
multi-cycle invariant and zero-error recovery for all `W, j, l`; clause
isolation, stream sharpness, inclusion-consistency and protocol-level
counterexample theorems for both clauses; vacuity/negative/W=2 multi-phase
non-vacuous witnesses, observer value-mismatch witness, and #85 separation
witness; Stage 3 audit (vacuity, >=8 implementer mutants + >=1 reviewer
independent mutant, stdlib exact crosscheck with sabotage detection, axiom
whitelist).

**Out of scope / non-claims:** no mathematical novelty claimed
(REFORMALIZATION / artifact-library extension); no known-bit 0/1 data-value
observer (`xTopObs` only tests `.top`), no known-bit value equality (false
under P; concrete mismatch exists), no real power-domain latency/cycle-cost
equality (both sides observe 0, so `l` is observationally degenerate), no new
observer such as `xDefObs` (separate Gate 1 required); no full Verilog X
semantics (no Z strength, tri-state resolution, multiple drivers,
gate/transport delay, event scheduling, IEEE-1800 conformance); no RTL
parser/emitter or new pin/Yosys re-run; no analog power-domain
retention/leakage/power-switch physics or timing claim; no edit or weakening
of any frozen definition, theorem, boundary module, generated file or
checked-in data; no edits to #112/#113/#121 files/worktrees; no external
publication or artifact-v1.6/Zenodo/alphaXiv metadata change without explicit
user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (wrapper-only / probe re-package).** If the contract or Stage 3 result
   reduces to the Stage 0 probe's two theorems (positive recovery + generic
   lost sharpness), without independent interface conservativity/contravariant
   monotonicity laws, reversed-orientation regression, the new `PowerTargetInv`
   run invariant, and both clause-wise necessity witnesses (especially the
   known-din-only `powerUnknownDinStream` witness), kill and demote to an
   engineering note.
2. **F2 (frozen edit / observer overreach / cross-task collision).** If Stage 3
   requires editing any frozen file/module/theorem/generated file, weakening
   frozen definitions, changing `xTopObs`, claiming known 0/1 data-value
   equality / a new observer / real power timing or retention physics equality,
   colliding with #112's `ScopedLatencyRefines` or #113's
   `SramScopedLatencyRefines` declarations, or touching #112/#113/#121
   files/worktrees, stop and escalate as a scope violation.
3. **F3 (clause witnesses / orientation / separation infeasible).** If the
   known-din-only or keep-only necessity statements, reversed-orientation
   refutation, W=2 multi-phase non-vacuity, or #85 separation witness cannot be
   proved within the frozen model, stop and report for KILL/narrow; do not
   invent a wrapper contract. (Scratch Lean feasibility check already passed
   exit 0 for all 24 statements.)
4. **F4 (vacuity / audit failure).** If concrete clean/negative/non-vacuous/
   observer-mismatch witnesses are missing or vacuous, implementer mutants (<3
   or any kill failure), Stage 4 independent mutant (0 killed), stdlib
   crosscheck/sabotage detection fails, or axioms exceed
   `[propext, Classical.choice, Quot.sound]`, kill/fix.
5. **F5 (prior-art duplicate).** If a live re-check finds an existing Lean 4
   mechanized protocol-scoped latency recovery theorem with power-retention
   retained-only/known-din clause-necessity content, abort as DUPLICATE and
   retract the novelty claim.
6. **F6 (overclaim).** If any prose/paper/intro claims data-value equality,
   real power timing/retention physics, full Verilog X semantics, reversed
   protocol monotonicity as a positive law, #90 or #85 re-skin, or unapproved
   publication/metadata change, revise/kill.
7. **Escalation/fallback**: 3 consecutive compile retries without progress on
   one lemma -> `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the
   closed prefix, never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library
extension of #90 + #85 + #73 + #27 + #14/#53.** No direct external duplicate in
the queried surfaces (bounded negative evidence); exact remaining gap, wrapper
critique safeguards, both-clause isolation, contravariant orientation
regression, new `PowerTargetInv` invariant, W=2 multi-phase non-vacuity,
observer limitation, #112/#113 namespace resolution, and kill criteria are
frozen above. Stage 2 artifacts `contract.json`, `blueprint.md` and
`sketches/Skeleton.lean` are committed on `main`; contract lint PASS and G2
skeleton typecheck (exit 0, sorry warnings only, 24 theorem signatures) pass
before the label moves to `stage:3-mining`.
