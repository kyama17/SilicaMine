# G0 novelty — issue #113 `scoped-sram-exclusive` (Scoped Recovery A2: SRAM R/W-exclusivity plus known-write-data positive latency recovery, both-clause necessity, unique namespace resolution)

- **Task id**: `scoped-sram-exclusive` (candidate A2 of #109 `scoped-recovery-yosys-x`)
- **Issue**: [#113](https://github.com/kyama17/SilicaMine/issues/113)
- **Date**: 2026-12-19 (Stage 2)
- **Stage 0 / Stage 1 record**: `research/tasks/scoped-recovery-yosys-x/STAGE0.md` §3 A2;
  `research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean` (typechecked, exit 0);
  issue #113 body, human Gate 1 approval comment `2026-12-19T01:03:44Z`, and Stage 1 survey comment
  `2026-12-19T02:40:46Z` (ledger commit `c24f8d2`), read in full.
- **Public claim (one sentence)**: on the already-frozen #87 sparse initialized SRAM boundary and
  #89 uninitialized boundary, add in a uniquely named new module only the protocol-scoped latency
  relation `SramScopedLatencyRefines P obs ε l C F` with exact conservativity/error monotonicity and
  **contravariant** protocol-monotonicity laws against frozen `LatencyRefines` (with a kernel
  regression witness refuting the reversed #112 orientation), kernel-check positive zero-error
  recovery under the same-address R/W-exclusive plus known-write-data protocol
  `SramExclusiveKnownProtocol` for all `D, a, l` via a multi-cycle all-known/flags invariant, and
  kernel-check clause-wise necessity for **both** clauses — #87 `memCollisionStream a` for
  exclusivity and the new `memUnknownDinStream a` for known write data — each with clause isolation,
  stream sharpness, and a protocol-level `∀ ε < 1` counterexample, plus concrete `xTopObs` value
  mismatch and #89 separation witnesses. Frozen `LatencyRefines`, 9 boundary modules, generated
  files and #112/#114 files/worktrees are untouched. **Not** a full Verilog X semantics and **not** a
  mathematical novelty claim.

The authoritative machine-readable value is also recorded in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API/GitHub code-search and Stage 2 local/live spot-checks found four-state Verilog semantics, SRAM/embedded-memory formal verification/BMC, X-optimism methodology, Lean 4 hardware frameworks, own X-boundary artifacts (#87/#89/#73/#27), and own adjacent scoped-recovery tasks (#112/#114), but no Lean mechanization of a uniquely named protocol-scoped latency-refinement relation over the sparse SRAM collision boundary with exact conservativity, correct contravariant protocol monotonicity, positive multi-cycle exclusive+known recovery, and independent clause-wise exclusivity/known-din necessity witnesses. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #87 (`XSramCollision`), #89 (`XSramUninit`), #73 (`XStickyLatency`), #27 (`LatencyRefinement`) and #14/#53 (`XFreeRefinement` / `StatefulXDetector`). **No mathematical novelty, no SRAM timing/physics/read-data novelty, no full Verilog X semantics novelty claimed.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive interface + clause-wise protocol characterization artifact** over the frozen initialized sparse SRAM boundary, not a new theorem template. Certainty comes from: (a) exact interface conservativity `SramScopedLatencyRefines SramUnrestrictedProtocol ↔ LatencyRefines`, transport, error monotonicity and **contravariant** protocol monotonicity, so the new relation is a conservative extension and its direction is logically correct; (b) a kernel-checked regression witness refuting #112's reversed orientation at `P = SramExclusiveKnownProtocol`, `Q = SramUnrestrictedProtocol`, `ε = 0 < 1`; (c) the positive theorem is not a 1-step `simp` or #87/#89 rephrase — it needs a multi-cycle all-known/flags invariant over `memCircuit.run` with sparse `Function.update`/address case splits and consumes both protocol clauses; (d) both protocol clauses have independent isolation/sharpness/protocol-level counterexamples, including the new `memUnknownDinStream a` non-colliding unknown-din write with persistence via `memStep_preserves_x`; (e) a concrete observer-mismatch witness proves known 0/1 data-value equality is false under the protocol while `xTopObs` sees both sides as 0, so no overclaim is needed; (f) #89 `memUninitCircuit` satisfies the same protocol but stays `.x` at `ε = 0`, proving boundary separation rather than re-skin; (g) concrete clean/negative/non-vacuous witnesses and no frozen edits. |
| **Value statement** | Value is the *certainty* that the protocol-scoped recovery interface, its correct orientation laws, and both-clause necessity boundaries close additively over the frozen #87/#89 SRAM models with concrete, non-vacuous, kernel-checkable witnesses — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Frozen #87 `memCircuit`/`memStep`/`memFreeStreamSpec` + frozen `LatencyRefines`/`xTopObs`: additive uniquely named `SramScopedLatencyRefines` relation with conservativity, error monotonicity and contravariant protocol monotonicity (reversed orientation refuted); positive zero-error recovery for all `D, a, l` under `SramExclusiveKnownProtocol` via a multi-cycle all-known/flags invariant; independent clause-wise necessity streams and protocol-level counterexamples isolating `SramExclusive` (#87 `memCollisionStream a`, known-din satisfied) and `SramDinKnown` (new `memUnknownDinStream a`, exclusivity satisfied); concrete `D = 2, a = 0` clean/negative/non-vacuous witnesses; concrete `xTopObs` known-value mismatch witness; and #89 `memUninitCircuit` separation at `ε = 0`." |
| **Proceed to stage 3?** | **Yes**, subject to kill criteria in §6 and contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). |
| **Gate 1 RFC** | **Granted 2026-12-19** by human approval for additive `ScopedLatencyRefines` without changing frozen `LatencyRefines`, 9 boundary modules or generated files. This task uses uniquely named `SramScopedLatencyRefines` in new module `SilicaMine/Spec/ScopedSramExclusive.lean` and records full SHA-256 anchors in `definitions_frozen`. |
| **Cross-task hazard** | #112's unmerged worktree/module `SilicaMine/Spec/ScopedLatencyRefines.lean` and relation `SilicaMine.Spec.ScopedLatencyRefines` are **not** edited or touched. This task's module path `SilicaMine/Spec/ScopedSramExclusive.lean`, module/namespace `SilicaMine.Spec.ScopedSramExclusive`, and prefixed declaration names (`SramScopedLatencyRefines`, `sramScoped_*`, `mem_scoped_*`, `memUnknownDinStream_*`, etc.) avoid duplicate global declarations so both modules can later be imported in `SilicaMine.lean`. |
| **#112 erratum lesson** | #112's `ScopedLatencyRefines_mono_protocol` was logically reversed. This contract freezes the **contravariant** direction `(∀ inp, Q inp → P inp) → SramScopedLatencyRefines P ... → SramScopedLatencyRefines Q ...` (equivalently `P ⊆ Q` yields `Scoped Q → Scoped P`) and a regression theorem refuting the reversed orientation using positive exclusive-known recovery vs #87 unrestricted failure at `ε = 0 < 1`. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-19, recorded in issue #113 Stage 1 comment; not re-fabricated)

- **Local registry** `python3 scripts/mine_map.py check "<topic>" --external`:
  `ScopedLatencyRefines` → IN_PROGRESS (exit 11, own #112 unmerged worktree only, not external
  prior art); `SramExclusiveKnownProtocol` / `mem_scoped_exclusive_latencyRefines` → CLEAR_TO_MINE
  (exit 0); `mem_scoped_blocks_if_admits_collision` → SIMILAR_EXISTS (exit 12, own #87
  `spec_x_sram_collision` only); topic SRAM queries → SIMILAR_EXISTS (exit 12, own core/X boundary
  only); no `ALREADY_MINED`.
- **arXiv API HTTP 200**: 18 zero-hit queries including `all:"protocol-scoped" AND all:"latency"`=0,
  `all:"protocol-scoped" AND all:"refinement"`=0, `all:"protocol-scoped" AND all:"SRAM"`=0,
  `all:"SRAM" AND all:"read-write" AND all:"formal"`=0, `all:"SRAM" AND all:"read/write" AND
  all:"verification"`=0, `all:"same-address" AND all:"read" AND all:"write" AND all:"formal"`=0,
  `all:"read-write conflict" AND all:"formal verification"`=0, `all:"four-state" AND all:"Verilog"
  AND all:"theorem"`=0, `all:"LatencyRefines"`=0, `all:"ScopedLatencyRefines"`=0,
  `all:"SRAM" AND all:"X-propagation"`=0, `all:"memory" AND all:"collision" AND all:"four-state"`=0,
  `all:"Lean" AND all:"SRAM" AND all:"verification"`=0, `all:"memory array" AND all:"formal
  verification"`=0, `all:"X-optimism" AND all:"Verilog"`=0, `all:"latency refinement" AND
  all:"protocol"`=0. Non-zero hits were unrelated/background: `all:"four-state" AND all:"Verilog"`=3;
  `all:"memory" AND all:"read-write" AND all:"verification"`=8 (top `0710.4666v1` Efficient Memory
  Modeling 2007, BMC memory abstraction without 4-state X or scoped latency); `all:"four-state" AND
  all:"Lean"`=4; `all:"X-propagation" AND all:"formal"`=1 (unrelated). IDs checked: Axilicon
  `2612.18767v1`, Rtl2lean `2607.16855v1`, CircuitProver `2607.27259v1`, LeanHardware
  `2612.05355v3`, systemc-lp `2611.36723v2`, Lööw `2502.19348v2`, Qihe `2601.11408v1`, gate-level X
  propagation `2012.02791v1`.
- **OpenAlex HTTP 200**: `title_and_abstract.search:"SRAM" AND "formal verification"`=0,
  `"memory controller" AND "formal verification"`=0, `"read-write" AND "hardware" AND
  "verification"`=0, `"protocol-scoped" AND "latency"`=0, `"protocol-scoped" AND "refinement"`=0,
  `"four-state" AND "Verilog"`=0, `"four-valued" AND "Verilog"`=0, `"four-state" AND "formal"`=0,
  `"X-propagation" AND "formal"`=0, `"latency refinement" AND "protocol"`=0, `"four-state" AND
  "Lean"`=0, `"SRAM" AND "verification"`=0, `"memory array" AND "formal verification"`=0.
  `"X-optimism"`=10 (Toggle MUX DAC 2017 `10.1145/3061639.3062328`, ICMRA 2015
  `10.2991/icmra-15.2015.75`, ISQED 2014 `10.1109/isqed.2014.6783381`, Sutherland 2013 etc., all
  methodology/background). Broad queries (`read-write conflict`=144, `SRAM formal verification read
  write conflict`=1320 etc.) are analog SRAM cell / DB transaction / unrelated noise.
- **Crossref / OpenAlex DOI**: Chen OOPSLA 2023 `10.1145/3622805`, Lööw PACMPL 2025
  `10.1145/3720484`, Choi–Kim–Kang 2025 `10.1145/3763084` bibliographically confirmed by HTTP 200.
  **ACSD 2017 `10.1109/ACSD.2017.22` was checked and corrected: it is Xprova, a formal-verification
  tool with built-in metastability modeling, NOT SRAM formal verification** (the Stage 0 candidate
  description is retracted). Crossref bibliographic search found no direct match (top 5 unrelated or
  background).
- **GitHub code search**: `"SramExclusiveKnownProtocol" language:Lean`=0,
  `"ScopedLatencyRefines" language:Lean`=0, `"mem_scoped_exclusive_latencyRefines" language:Lean`=0,
  `"protocol-scoped" "refinement" language:Lean`=0, `"LatencyRefines" language:Lean`=0,
  `"four-state" "SRAM" language:Lean`=0, `"read-write collision" language:Lean`=0. Control
  `repo:kyama17/SilicaMine LatencyRefines` was also 0; subsequent HTTP 403 rate limit means those
  searches are **UNVERIFIED / non-diagnostic** as recorded in Stage 1.
- **Bounded caveat**: zero-hit/noise results are bounded to queried API surfaces and not a proof of
  absence. Stage 1 did not claim novelty; Stage 2 classifies as REFORMALIZATION.

### Stage 2 observation record and local verification (2026-12-19, this agent)

- **Local registry** `python3 scripts/mine_map.py check "<query>" --external`:
  - `SramExclusiveKnownProtocol` → **CLEAR_TO_MINE (exit 0)**
  - `SramProtocolWithoutExclusivity` → **CLEAR_TO_MINE (exit 0)**
  - `memUnknownDinStream` → **CLEAR_TO_MINE (exit 0)**
  - `mem_scoped_exclusive_latencyRefines` → **CLEAR_TO_MINE (exit 0)**
  - `mem_scoped_exclusive_recovery_and_clause_necessity` → **SIMILAR_EXISTS (exit 12)** — own
    `spec_x_reset_sync` only; no external prior art.
  - `mem_scoped_blocks_if_admits_collision` → **SIMILAR_EXISTS (exit 12)** — own #87
    `spec_x_sram_collision` only.
  - `protocol-scoped SRAM read write exclusivity latency refinement positive recovery` →
    **SIMILAR_EXISTS (exit 12)** — own core/X boundary / protocol targets only, no `ALREADY_MINED`.
  - `sramScopedLatencyRefines_unrestricted_iff` → **IN_PROGRESS (exit 11)** — substring-matched
    own #112 unmerged `ScopedLatencyRefines` worktree (`task/scoped-reset-sync`, 29 theorems, own
    worktree only; not external prior art). Interface-law declarations in this contract use the
    distinct `sramScoped_*` prefix (`sramScoped_unrestricted_iff`,
    `sramScoped_of_latencyRefines`, `sramScoped_mono_protocol_contravariant`,
    `sramScoped_mono_error`) and module/namespace `SilicaMine.Spec.ScopedSramExclusive` to avoid
    any short or full declaration collision with #112. Exit-code convention in
    `scripts/mine_map.py`: 0 = CLEAR_TO_MINE, 10 = ALREADY_MINED, 11 = IN_PROGRESS,
    12 = SIMILAR_EXISTS.
- **arXiv API live (Stage 2, HTTPS HTTP 200)**: `all:"protocol-scoped" AND all:"SRAM"` = **0**;
  `all:"SRAM" AND all:"read-write" AND all:"formal"` = **0**; `all:"ScopedLatencyRefines"` = **0**.
- **OpenAlex live (Stage 2, HTTP 200)**:
  `title_and_abstract.search:protocol-scoped SRAM read-write exclusivity` = **0**;
  `title_and_abstract.search:SramExclusiveKnownProtocol` = **0**;
  `title_and_abstract.search:latency refinement protocol SRAM` = **0**;
  `title_and_abstract.search:four-state SRAM formal verification` = **3**, all broad noise
  (SRAM thermal-integrity/neuromorphic/position-based sieve entries, none Lean or scoped latency).
- **GitHub code search live (Stage 2)**: unauthenticated REST returned HTTP **401 Requires
  authentication**; recorded **UNVERIFIED** rather than claiming zero hits. Stage 1 authenticated
  results remain the only code-search evidence.
- **Frozen SHA-256 re-measured locally (2026-12-19)**:
  `Core/LatencyRefinement.lean` `32e8de4cac54f204f689f0b2107a1109d21fc081e72745b7d7fda1e9cfed18d0`,
  `Core/Circuit.lean` `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b`,
  `Spec/XSramCollision.lean` `c463da53967072c22a219dcf038a1e4e0880907fa43942da03095c972dbe4a35`,
  `Spec/XSramUninit.lean` `2895a3b759dfabd3c206d93bb67a6201841f9a9496ac08fbb7afc905aec2ae05`,
  `Spec/XStickyLatency.lean` `bc098be6a3243cfe08416c7bb70fa926e9e25d96e0a0b3b345b9865d14b7cf2d`,
  `Spec/StatefulXDetector.lean` `b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1`,
  `Spec/StatefulXDetectorWidth.lean` `ceb81a30bab85d3ef6af9f52c498df814da090cfbced21c53258cc16d451455c`,
  `Spec/XFreeRefinement.lean` `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a`,
  `SilicaMine.lean` `89c100e6c276ef8ad2abe8638e004646a06b2029b90bbc16d089399406fe1d01`,
  `scripts/check_axioms.lean` `8972fff371ae8d1b8f7fb29983167600a36f7e163f637acb738e72c73c51595e`;
  full list for all boundary modules/dependencies/anchors is in `contract.json#definitions_frozen`.
  No frozen file was edited.
- **Local verification of Stage 2 artifacts**: `sketches/Skeleton.lean` typechecks with
  `lake env lean` exit 0 under `set_option autoImplicit false` (only `sorry` warnings; 24 frozen
  theorem signatures). A scratch Lean file outside the repo (not committed) typechecked exit 0 with
  closed proofs for all supporting interface laws, the positive multi-cycle invariant/recovery,
  both clause isolation/sharpness/protocol counterexamples, vacuity/negative/non-vacuous witnesses,
  the observer value-mismatch witness, the #89 separation witness, the contravariant laws, and the
  reversed-orientation regression counterexample, confirming feasibility without frozen edits.
- **Bounded negative evidence caveat**: zero-hit searches are bounded to queried API surfaces and
  are not a proof of absence. Yosys/Verilog semantics and 4-state value tables are background, not
  novelty evidence; the trusted base is the frozen Lean model.

## 3. Stage 1 safeguards mapped to Stage 2 frozen contract

| Safeguard | How frozen |
| --- | --- |
| 1. Frozen untouched / unique namespace | `definitions_frozen` records full SHA-256s for `LatencyRefinement`, `Circuit`, `CostRefinement`, `XSramCollision`, `XSramUninit`, `XStickyLatency`, `StatefulXDetector`, `StatefulXDetectorWidth`, `XFreeRefinement`, `XOptimismCheck`, `RtlCost`, `RtlSkid`, `SyncFifo`, all 9 boundary modules (#73/#85/#87/#89/#90/#95/#96/#99/#100), `SilicaMine.lean`, `scripts/check_axioms.lean`, and null hash for the new Stage 3 module. New module is `SilicaMine/Spec/ScopedSramExclusive.lean` with module/namespace `SilicaMine.Spec.ScopedSramExclusive` and prefixed declarations avoiding #112's `ScopedLatencyRefines`; generated files and #112/#114 worktrees are off-limits. Import only for #112. |
| 2. Non-wrapper headline + corrected interface laws | Headline `mem_scoped_exclusive_recovery_and_clause_necessity` pairs positive recovery with protocol-level counterexamples for **both** clause omissions. Supporting theorems freeze `sramScoped_unrestricted_iff` (exact conservativity), `sramScoped_of_latencyRefines`, `sramScoped_mono_error`, and the **contravariant** `sramScoped_mono_protocol_contravariant` (`Q ⊆ P` implies `Scoped P → Scoped Q`). Reversed orientation is forbidden; `mem_scoped_reversed_protocol_orientation_counterexample` refutes it using positive exclusive-known P and #87 unrestricted Q at `ε = 0 < 1`. Sharpness consistency across inclusion is frozen by `mem_scoped_blocks_mono_wider_protocol` and `..._unknown_din`. |
| 3. Clause-wise necessity for both clauses | Split predicates `SramExclusive`, `SramDinKnown`, omission protocols `SramProtocolWithoutExclusivity := SramDinKnown` and `SramProtocolWithoutKnownDin := SramExclusive`. Exclusivity: #87 `memCollisionStream a` with `memCollisionStream_clauses` (known-din satisfied, exclusivity violated at cycle 0), stream sharpness `mem_scoped_blocks_if_admits_collision`, protocol counterexample `mem_scoped_drops_exclusivity_counterexample`. Known-din: new `memUnknownDinStream a` (cycle-0 non-colliding write `{waddr:=a,raddr:=a,we:=.one,re:=.zero,din:=.x}`, later read-only known) with `memUnknownDinStream_reg_x_at_eval` via `memStep_preserves_x`, `memUnknownDinStream_spec_zero`, `memUnknownDinStream_clauses` (exclusivity satisfied, known-din violated at cycle 0), stream sharpness `mem_scoped_blocks_if_admits_unknown_din`, protocol counterexample `mem_scoped_drops_known_din_counterexample`. |
| 4. Vacuity / negative / #89 separation / observer limitation | Frozen concrete write-only known witness `sramExclusiveKnownProtocol_witness` (`memExclusiveKnownStream`), negative protocol witnesses `sramExclusiveKnownProtocol_rejects_collision` and `sramExclusiveKnownProtocol_rejects_unknown_din`, concrete `D=2,a=0` non-vacuity `mem_scoped_nonvacuous`; concrete observer mismatch `mem_scoped_observer_value_mismatch` (circuit `.cst false` vs ideal `.cst true`, both `xTopObs=0`); #89 separation `mem_scoped_uninit_circuit_not_recovered` (`memUninitStream` satisfies P but `memUninitCircuit` fails at `ε=0` due untouched `.x` cells). `nl_spec`/non-claims explicitly state `xTopObs` is `.top`-only, both positive observations 0, `l` observationally degenerate, no known 0/1 data-value equality (false under P), no new observer, no read-data/timing claim. |
| 5. Audit plan | Implementer mutants plan 7 (drop exclusivity clause, drop known-din clause, ignore `re=.one`/`raddr=waddr` in collision condition, collision branch taints to known, sharpness/`ε` weakening, observer data-value substitution, reversed protocol monotonicity direction); Stage 4 independent mutant plan ≥1 (`indep_*.lean`, `--require-independent-mutants 1`); stdlib exact-arithmetic crosscheck `scripts/crosscheck/scoped-sram-exclusive.py` for small `D ∈ {2,3}` with four-state `memStep` tables, P membership/negation, knownness/flags invariant, taint persistence, both clause omission counterexamples, interface conservativity and contravariant orientation, reversed orientation refutation, sharpness consistency, observer mismatch, #89 separation, sabotage detection; axiom whitelist `[propext, Classical.choice, Quot.sound]`; `verify.sh` exit 0. |
| 6. Non-claims | No external publication or artifact-v1.6/Zenodo/alphaXiv metadata changes; no new pin/Yosys rerun; no full Verilog X semantics (Z/tri-state/multiple drivers/delay/scheduling); no analog SRAM physics/timing/read-data path; no new known-bit value observer (separate Gate 1); no edits to #112/#114 files/worktrees. |

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Own #87 `x-sram-collision`: `XSramCollision` | issue #87; `SilicaMine/Spec/XSramCollision.lean`; frozen SHA `c463da53…` | sparse four-state SRAM initialized array step `memStep`; collision taints only target and persists (`memStep_preserves_x`); collision stream witness; universal `LatencyRefines` obstruction for all `ε<1` | Negative obstruction only for `∀ inp`; no protocol-scoped relation, no positive recovery under exclusivity+known-din, no interface conservativity/contravariant orientation, no known-din-only necessity witness. **Substrate imported only, not the claim.** |
| 2 | Own #89 `x-sram-uninit`: `XSramUninit` | issue #89; `SilicaMine/Spec/XSramUninit.lean`; frozen SHA `2895a3b7…` | uninitialized SRAM circuit (`reg=.x`, `underRst=true`), sparse write initialization, unwritten-cell persistence, no-write stream obstruction | Different circuit/model boundary (uninitialized cells, not collision on initialized cells); this task imports only to freeze the separation witness that `memUninitCircuit` is not recovered under the same protocol. **Not a re-skin.** |
| 3 | Own #73 `XStickyLatency` | issue #73; `SilicaMine/Spec/XStickyLatency.lean`; SHA `bc098be6…` | `xTopObs` (`.top`→1 else 0), `xFreeStreamSpec`, sticky-X latency blind spot | Static observer/ideal only; no protocol-scoped relation, no SRAM protocol clauses, and `xTopObs` is not a known-value equality observer. |
| 4 | Own #27 `LatencyRefinement` | issue #27; `Core/LatencyRefinement.lean`; SHA `32e8de4c…` | frozen `LatencyRefines`, weakening/register/seq composition, pipeline latency | Universal `∀ inp`; no input-stream protocol predicate, no conservativity theorem with a scoped relation, no contravariant orientation law. |
| 5 | Own #14/#53 `XFreeRefinement` / `StatefulXDetector` / #67 width lift | `SilicaMine/Spec/` SHAs `a1667ac4…`, `b596f06c…`, `ceb81a30…` | four-state value layer, stateful X detector `xStep`/`xDet`, width lift | Base value/state layer only; no protocol-scoped latency recovery over SRAM or clause necessity artifact. |
| 6 | Own #112 `scoped-reset-sync` (unmerged) and #114 `scoped-power-retained` | issues #112/#114; separate boundaries/jobs | additive `ScopedLatencyRefines` interface + reset-synchronizer clean-release recovery (and power-retention candidate) | Distinct physical boundaries and protocol clauses (nearEdge/arstN/din vs SRAM exclusivity/known write data); #112's monotonicity statement was reversed and its worktree is untouched here; #113 uses unique module/namespace/declaration names and a corrected contravariant orientation plus reversed-direction regression witness. Not a duplicate. |
| 7 | Chen et al. OOPSLA 2023 `10.1145/3622805`; Lööw PACMPL 2025 `10.1145/3720484`; Choi–Kim–Kang `10.1145/3763084` | live Crossref/OpenAlex Stage 1 | four-state Verilog operational/simulation semantics; two-state foundational Verilog | General semantics foundations; no SRAM protocol-scoped latency recovery theorem, no exclusive/known-din clause-wise witness artifact. |
| 8 | Axilicon `2612.18767v1`; Rtl2lean `2607.16855v1`; CircuitProver `2607.27259v1`; LeanHardware `2612.05355v3`; systemc-lp `2611.36723v2`; Qihe `2601.11408v1` | live arXiv Stage 1 | Lean 4 hardware verification frameworks, generated-model proofs, fixed-instance FIFO/AXI properties, 4-state power/static analysis | Undefined values are two-state free inputs / non-Lean contracts; no protocol-scoped `LatencyRefines` recovery over a sparse SRAM collision boundary, no exclusive/known-din clause isolation. |
| 9 | Efficient Memory Modeling `0710.4666v1` (2007); broad OpenAlex SRAM formal verification/controller queries | live arXiv/OpenAlex Stage 1 | BMC memory abstraction/modeling; SRAM controller verification topics | General memory modeling/verification domain, no four-state persistent X, no Lean latency-refinement relation, no scoped positive recovery + both-clause necessity. Broad hits are noise/unrelated. |
| 10 | X-optimism methodology (Sutherland DVCon 2013, Greene–Salz–Booth SNUG 2012, Toggle MUX DAC 2017 `10.1145/3061639.3062328`, ISQED 2014 `10.1109/isqed.2014.6783381`, ICMRA 2015 `10.2991/icmra-15.2015.75`) | live OpenAlex Stage 1 | X-optimism taxonomy/removal/analysis techniques | Methodology/background only; not a kernel-checked protocol-scoped latency recovery + both-clause necessity theorem. |
| 11 | ACSD 2017 `10.1109/ACSD.2017.22` | live Crossref/DOI check Stage 1 (corrected) | **Xprova: formal verification tool with built-in metastability modeling** | **Correction**: not an SRAM formal-verification work; metastability tool, no Lean protocol-scoped SRAM recovery or clause necessity. |
| 12 | Own #85/#90/#95/#96/#99/#100 boundary modules | `SilicaMine/Spec/` boundary modules; SHAs in contract | negative universal `LatencyRefines` obstructions per physical boundary | All negatives for universal `∀ inp`; none adds a scoped positive relation over SRAM with interface laws and both-clause necessity. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module
`SilicaMine/Spec/ScopedSramExclusive.lean` (module/namespace
`SilicaMine.Spec.ScopedSramExclusive`); new definitions
`SramScopedLatencyRefines`, `SramUnrestrictedProtocol`, `SramExclusive`,
`SramDinKnown`, `SramExclusiveKnownProtocol`, `SramProtocolWithoutExclusivity`,
`SramProtocolWithoutKnownDin`, witness streams `memExclusiveKnownStream`,
`memUnknownDinStream`, `memReadOnlyKnownStream`; interface conservativity,
transport, error monotonicity and correct contravariant protocol monotonicity
with reversed-orientation regression; positive multi-cycle invariant and
zero-error recovery for all `D, a, l`; clause isolation, stream sharpness,
inclusion-consistency and protocol-level counterexample theorems for both
clauses; vacuity/negative/non-vacuous witnesses, observer value-mismatch
witness, and #89 separation witness; Stage 3 audit (vacuity, ≥7 implementer
mutants + ≥1 reviewer independent mutant, stdlib exact crosscheck with
sabotage detection, axiom whitelist).

**Out of scope / non-claims:** no mathematical novelty claimed
(REFORMALIZATION / artifact-library extension); no known-bit 0/1 data-value
observer (`xTopObs` only tests `.top`), no known-bit value equality (false
under P; concrete mismatch exists), no real SRAM timing/cycle-cost/read-data
path equality (both sides observe 0, so `l` is observationally degenerate), no
new observer such as `xDefObs` (separate Gate 1 required); no full Verilog X
semantics (no Z strength, tri-state resolution, multiple drivers,
gate/transport delay, event scheduling, IEEE-1800 conformance); no RTL
parser/emitter or new pin/Yosys re-run; no analog SRAM physics/timing/retention
or read-write margin claim; no edit or weakening of any frozen definition,
theorem, boundary module, generated file or checked-in data; no edits to
#112/#114 files/worktrees; no external publication or artifact-v1.6/Zenodo/
alphaXiv metadata change without explicit user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (wrapper-only / probe re-package).** If the contract or Stage 3 result
   reduces to the Stage 0 probe's two theorems (positive recovery + generic
   collision sharpness), without independent interface conservativity/
   contravariant monotonicity laws, reversed-orientation regression, and both
   clause-wise necessity witnesses (especially the known-din-only
   `memUnknownDinStream` witness), kill and demote to an engineering note.
2. **F2 (frozen edit / observer overreach / cross-task collision).** If Stage 3
   requires editing any frozen file/module/theorem/generated file, weakening
   frozen definitions, changing `xTopObs`, claiming known 0/1 data-value
   equality / a new observer / real SRAM timing or read-data equality, colliding
   with #112's `ScopedLatencyRefines` declarations, or touching #112/#114
   files/worktrees, stop and escalate as a scope violation.
3. **F3 (clause witnesses / orientation / #89 separation infeasible).** If the
   known-din-only or exclusivity-only necessity statements, reversed-orientation
   refutation, or #89 separation witness cannot be proved within the frozen
   model, stop and report for KILL/narrow; do not invent a wrapper contract.
   (Scratch Lean feasibility check already passed exit 0 for all.)
4. **F4 (vacuity / audit failure).** If concrete clean/negative/non-vacuous/
   observer-mismatch witnesses are missing or vacuous, implementer mutants (<3
   or any kill failure), Stage 4 independent mutant (0 killed), stdlib
   crosscheck/sabotage detection fails, or axioms exceed
   `[propext, Classical.choice, Quot.sound]`, kill/fix.
5. **F5 (prior-art duplicate).** If a live re-check finds an existing Lean 4
   mechanized protocol-scoped latency recovery theorem with SRAM
   exclusive/known-din clause-necessity content, abort as DUPLICATE and retract
   the novelty claim.
6. **F6 (overclaim).** If any prose/paper/intro claims data-value equality,
   real SRAM timing/read-data equality, analog SRAM physics, full Verilog X
   semantics, reversed protocol monotonicity as a positive law, #89 re-skin, or
   unapproved publication/metadata change, revise/kill.
7. **Escalation/fallback**: 3 consecutive compile retries without progress on
   one lemma → `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the
   closed prefix, never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library
extension of #87 + #89 + #73 + #27 + #14/#53.** No direct external duplicate in
the queried surfaces (bounded negative evidence); exact remaining gap, wrapper
critique safeguards, both-clause isolation, contravariant orientation regression,
#112 namespace resolution, observer limitation and kill criteria are frozen
above. Stage 2 artifacts `contract.json`, `blueprint.md` and
`sketches/Skeleton.lean` are committed on `main`; contract lint and G2 skeleton
typecheck (exit 0, sorry warnings only) pass before the label moves to
`stage:3-mining`.
