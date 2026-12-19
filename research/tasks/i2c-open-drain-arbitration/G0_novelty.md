# G0 novelty — issue #124 `i2c-open-drain-arbitration` (Open-drain multi-master wired-AND arbitration: arbitrary-N lexicographic-prefix survivor characterization, nonempty survivor, non-destructive wire correspondence, and concrete N=2 witnesses)

- **Task id**: `i2c-open-drain-arbitration`
- **Issue**: [#124](https://github.com/kyama17/SilicaMine/issues/124)
- **Date**: 2026-12-19 (Stage 2)
- **Stage 0 / Stage 1 record**: issue #121 Stage 0 RFC and typechecked probe
  `research/tasks/next-motif-rfc/sketches/Stage0Probe.lean` (I2C section, exit 0,
  no sorry/admit/custom axioms); issue #124 Stage 1 survey comment (2026-12-19)
  and `docs/novelty_ledger.md` Stage 1 row at ledger commit `76ad532`, read in
  full.
- **Public claim (one sentence)**: in a new additive module only
  (`SilicaMine/Protocol/I2cArbitration.lean`, namespace
  `SilicaMine.Protocol.I2cArbitration`), define the Boolean open-drain
  multi-master wired-AND frame-stream model (all `N` masters active from bit 0,
  `false` dominant low, `true` recessive high) and kernel-check its
  arbitrary-`N` lexicographic prefix characterization of the survivor set, a
  nonempty-survivor theorem for `0 < N`, non-destructive wire correspondence
  tying the wire waveform to prefix-minimal survivors, uniqueness modulo equal
  prefixes, eventual unique survival for pairwise-distinct frames, and concrete
  `N = 2` low-wire dropout / high-wire co-survival witnesses, with a
  stdlib exact crosscheck, implementer mutants and independent reviewer mutant,
  vacuity witness, and axiom audit. **Not** a mathematical novelty claim and
  **not** a full I2C/CAN, analog, four-state-X, or RoundRobin re-skin claim.
- **Authoritative machine-readable values** are in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API/GitHub code-search and Stage 2 local/live spot-checks found process-algebra, model-checking, SVA/UVM VIP, CAN/I2C verification and Lean 4 hardware/protocol artifacts, but no Lean 4 mechanization of an arbitrary-`N` open-drain multi-master wired-AND frame-stream model with the arbitrary-`N` multi-cycle lexicographic-prefix survivor characterization, nonempty-survivor theorem, non-destructive prefix-min wire correspondence, uniqueness/eventual-uniqueness corollaries, concrete `N = 2` witnesses and independent audit artifact. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of the existing frozen protocol library (`RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL`, `CdcFifo`, `CdcLatency`, `ValidReady`, `SkidBuffer`, `SyncFifo`, `XBusArbiter`). **No mathematical novelty, no new arbitration theory, no full I2C/CAN compliance, no analog/4-state-X behavior, no RTL/netlist novelty claimed.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive reusable Boolean protocol model + prefix-order characterization + concrete witness/audit artifact**, not a new theorem template. Certainty comes from: (a) exact prefix characterization `I2cActiveRun frame t i ↔ ∀ j, PrefixLe frame i j t` proven by multi-cycle induction on `t` for arbitrary `N` and arbitrary frame streams, using a transparent binary encoding of length-`t` lexicographic order (`false < true`, earliest bit most significant) with checked edge cases `t = 0`, equal prefixes, and `N = 0/1`; (b) the Stage 1 probe weaknesses are removed — the probe's `i2c_distinct_loses` is only a 1-step Boolean contradiction at any differing bit, `i2c_wire_eq_survivor` is definitional `.symm` of one-step `i2c_kept_matches_wire`, and survivor uniqueness / nonempty survivors / prefix characterization were absent in the probe; the Stage 2 headline instead conjoins the multi-cycle prefix characterization, nonempty survivor for `0 < N`, all-survivor wire equivalence, and prefix-minimal survivor matching the wire bit; (c) the full strengthened API typechecks in the G2 skeleton (exit 0, expected `sorry` warnings only) and closed proofs for all definitions and 14 theorems were independently checked in a scratch Lean file outside the repo (exit 0, no Mathlib import); (d) concrete `N = 2` low-wire (`i2cFrameDemo`: master 0 always low, master 1 high at bit 0 then low) and high-wire (`i2cFrameHighDemo`: both high at bit 0, master 0 low / master 1 high afterwards) witnesses exhibit dropout, survival, wire low and wire high non-vacuously; (e) the frozen model is threshold/arithmetic-free, so all objectives are exact and independently reconstructible by a stdlib-only Python crosscheck with sabotage variants; (f) the claim is scoped and additive with no frozen edits and no external publication. Bounded negative search supports the gap only; it is not a proof of absence. |
| **Value statement** | Value is the *certainty* that the open-drain wired-AND model, its arbitrary-`N` prefix/survivor/wire characterization, and its witness/audit artifact close additively over the frozen protocol library with exact, non-vacuous, kernel-checkable statements and a precise non-claim boundary — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Frozen protocol library (concentrated `RoundRobinArbiter`, single-slave `Axi4Lite`/`TileLinkUL`, CDC `CdcFifo`/`CdcLatency`, 4-state-X boundary `XBusArbiter`)": additive uniquely named `SilicaMine.Protocol.I2cArbitration` Boolean open-drain multi-master frame-stream model with `I2cBusHigh` wired-AND, dominant-low/recessive-high dropout `I2cNextActive`, all-active-from-bit-0 `I2cActiveRun`, `I2cWireHigh`; arbitrary-`N` lexicographic-prefix characterization `i2c_active_iff_prefix_le` with `PrefixLe` via `prefixCode` (`false < true`, bit 0 most significant); `0 < N` nonempty survivor `i2c_nonempty_active` and `N = 0` vacuity note; non-destructive wire correspondence `i2c_wire_iff_all_survivors_high` / `i2c_wire_eq_prefix_min` (prefix-min survivor matching wire bit); uniqueness modulo equal prefixes `i2c_unique_survivor`; eventual unique survivor for pairwise-distinct frames `i2c_eventual_unique_survivor`; concrete `N = 2` low-wire and high-wire witness theorems; vacuity witness, >=5 implementer mutants + >=1 reviewer independent mutant, stdlib exact crosscheck with sabotage detection, axiom whitelist and `verify.sh` gate. |
| **Proceed to stage 3?** | **Yes**, subject to kill criteria in §6 and contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). Contract lint PASS; skeleton typecheck PASS; scratch closed feasibility PASS. |
| **Gate 1 RFC** | **Not needed**: strictly additive new module `SilicaMine/Protocol/I2cArbitration.lean` with unique namespace and no frozen modifications; no existing protocol definition/theorem is changed. Frozen SHA-256 anchors are recorded in `contract.json#definitions_frozen`. |
| **Cross-task hazard** | Issues #112 (paused), #114 (Stage 3), #123/#125/#126 (other Stage 1 candidates) are separate; their files/worktrees are untouched. Unrelated dirty main-tree files (`docs/paper_radar.md`, `research/seeds.jsonl`, `research/logs/seed_digest.md`, `research/logs/auto_refill.jsonl`, untracked `research/paper_drafts/silicon-boundary-x-motif-saturation.md`) are untouched and never swept into commits. No external publication, artifact-v1.6, Zenodo or alphaXiv metadata changes. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-19, recorded in issue #124 Stage 1 comment; not re-fabricated)

- **Local registry / corpus** `python3 scripts/mine_map.py check "<topic>" --external`:
  - `I2C open-drain arbitration` / `i2c_distinct_loses` / `I2C` / `open-drain` /
    `wired-AND` / `open-drain arbitration` → `CLEAR_TO_MINE` (exit 0).
  - `open-drain wired-AND multi-master arbitration` → `SIMILAR_EXISTS` (exit 12),
    only vocabulary-neighbour matches in own `spec_x_power_retention` /
    `spec_x_bus_arbiter` entries (different motifs).
  - Local Lean grep: `I2C|I2c|open-drain|wired-AND` found only the Stage 0 probe
    (`research/tasks/next-motif-rfc/sketches/Stage0Probe.lean`) among task
    sketches; production `SilicaMine/Protocol/` has `RoundRobinArbiter`
    (centralized request/grant), `Axi4Lite`/`TileLinkUL` (single slave),
    `CdcFifo`/`CdcLatency` (CDC) and `XBusArbiter` (4-value X boundary), with no
    open-drain multi-master model.
- **arXiv API HTTP 200** (bounded): `all:"I2C" AND all:arbitration`=0,
  `all:"I2C" AND all:"formal verification"`=0, `all:"I2C" AND all:"Lean"`=0,
  `all:"open-drain"`=2 (unrelated THz FET / robotic arm),
  `all:"wired-AND" AND all:arbitration`=5 (unrelated), `all:"wired-AND"`=6
  (unrelated), `all:"open drain"`=2 (unrelated),
  `all:arbitration AND all:parameterized`=2 (unrelated),
  `all:"I2C" AND all:"model checking"`=1 (I2C-GRPO acronym, unrelated),
  `all:I2C` sanity=6 (unrelated), `all:CAN AND all:arbitration`=6 (unrelated).
- **OpenAlex HTTP 200**: `I2C open-drain arbitration` count 140, `I2C wired-AND
  arbitration` 499, `open-drain multi-master arbitration formal verification` 677
  (noise), `The I2C-bus in discrete-time process algebra` 319 (exact
  Bos–Reniers top), `I2C arbitration Lean 4 theorem` 3 (unrelated), `CAN bus
  arbitration formal verification` 6280 (Pan UPPAAL / Xia–Ashar / Kimm etc.).
  DOI lookups: `10.1016/S0167-6423(96)00036-6` (Bos–Reniers 1997, abstract None),
  `10.3390/electronics14183574` (Lu et al. 2025, abstract present),
  `10.1007/BFb0028766` (Emerson–Namjoshi 1998),
  `10.1007/978-3-030-84629-9_10` (Humbel et al. 2021),
  `10.1109/ICVD.2000.812648` (Xia–Ashar abstract),
  `10.1007/978-3-030-19063-7_17` (Kimm 2019, abstract None),
  `10.1016/j.entcs.2014.12.004` (Pan et al. 2014).
- **Crossref HTTP 200 (DOI metadata)**: the Bos–Reniers 1997, Lu et al. 2025,
  Humbel et al. 2021, Emerson–Namjoshi 1998 and Pan et al. 2014 DOI records
  verified. Four free-text bibliographic queries: `wired-AND arbitration
  multi-master` returned **HTTP 429** (recorded; not retried at Stage 1);
  others were analog/ESD/noise with no direct theorem prior art.
- **Semantic Scholar**: DOI `10.3390/electronics14183574` title/abstract
  confirmed; `10.1016/s0167-6423(96)00036-6` returned HTTP 404; four search
  queries returned HTTP 429; `I2C protocol model checking` succeeded (10,077
  general I2C model-checking/driver papers, no Lean theorem).
- **GitHub code search (authenticated bounded, relevance-ranked)**:
  `I2C arbitration language:Lean` → only `exaspec/leanexe` OLED register comment;
  `open-drain language:Lean` → `brentius/asiclib` `Expect.openDrain` predicate,
  `2AMLogic/sg13cmos5l-protocol-emulator` BitVec 8 pad-skew glitch-freedom
  (physical pad logic, no arbitration theorem), `brentius/metronome` image data,
  `leanexe` comment; `wired-AND language:Lean` / `recessive arbitration
  language:Lean` / `bus arbitration language:Lean` → `rootkiller6788/
  mini-industrial-communication-protocol` `Core/Frame.lean` (`BusLevel`
  dominant/recessive, only 2-frame ID comparison lemmas
  `arbitrationWinner_id_le`/`_comm`, no arbitrary-`N` bit-level frame-stream /
  prefix / survivor / wire theorem; generated-style file in a C-oriented repo,
  not a verified Lean library); `I2C arbiter language:Lean` / `I2C arbitration
  language:Isabelle` / `I2cActiveRun language:Lean` / `wiredAnd language:Lean`
  =0; `I2C arbitration language:Coq` only VHDL/Verilog-comment false positives.
  **Direct Lean 4 arbitrary-`N` open-drain theorems were not found in the
  bounded relevance-ranked search.** Search is not exhaustive.
- **External prior works (title/metadata/abstract checked)**:
  - Bos–Reniers 1997 SCP `10.1016/S0167-6423(96)00036-6`: discrete-time
    process algebra with wired-AND bus-lines process, masters/slaves, timing,
    §6.4 multi-master arbitration / clock sync. Not a Lean 4 kernel theorem.
  - Emerson–Namjoshi CAV 1998 `10.1007/BFb0028766`: SAE-J1850 single-wire
    on-the-fly arbitration with arbitrary-instance model checking and exact
    finite-state abstraction. Closest formal-verification parameterized
    arbitration work, but protocol-specific model checking, no reusable Lean
    theorem/API.
  - Humbel et al. SPIN 2021 `10.1007/978-3-030-84629-9_10`: layered I2C
    specification model checking in Promela/DSL; multi-controller unsupported
    and theorem prover listed as future work in the paper.
  - Lu et al. Electronics 2025 `10.3390/electronics14183574`: SystemVerilog I2C
    VIP + SVA monitors/error injection including multi-master arbitration
    verification; verification IP, not theorem-proving artifact.
  - Pan et al. ENTCS 2014 `10.1016/j.entcs.2014.12.004`: CAN bus UPPAAL timed
    automata verification. Not Lean kernel theorem.
  - Kimm–Kimm 2019 `10.1007/978-3-030-19063-7_17`: CAN starvation-free bitwise
    arbitration SPIN/Promela verification. Not Lean.
  - Xia–Ashar VLSI Design 2000/2002 `10.1109/ICVD.2000.812648`: 4-client base +
    inductive `N` SoC token-ring arbiter verification. Different motif
    (centralized token ring, not open-drain wired-AND distributed dropout).
  - DBLP API returned non-JSON and is **UNVERIFIED**; not used as evidence.
- **Bounded caveat**: zero-hit/noise results are bounded to queried API surfaces
  and are not a proof of absence. Stage 1 did not claim novelty; Stage 2
  classifies as REFORMALIZATION.

### Stage 2 observation record and local verification (2026-12-19, this agent)

- **Local registry** `python3 scripts/mine_map.py check "<query>" --external`:
  - `i2c_open_drain_prefix_characterization` → **CLEAR_TO_MINE (exit 0)**
  - `I2cNextActive` → **CLEAR_TO_MINE (exit 0)**
  - `PrefixLe prefixCode open drain arbitration` → **CLEAR_TO_MINE (exit 0)**
  - `i2c_eventual_unique_survivor` → **CLEAR_TO_MINE (exit 0)**
  - No `ALREADY_MINED`, no `IN_PROGRESS`, no `SIMILAR_EXISTS` hits for the new
    declaration names; our fresh namespace avoids the Stage 0 probe namespace
    `SilicaMine.Stage0RFC` and all existing protocol declarations.
- **Local frozen-boundary check**: `git status --short` shows only unrelated
  main-tree dirty files noted above before Stage 2 creates its task directory;
  no frozen protocol module (`RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL`,
  `CdcFifo`, `CdcLatency`, `ValidReady`, `SkidBuffer`, `SyncFifo`,
  `XBusArbiter`) and no `SilicaMine.lean` / `scripts/check_axioms.lean` was
  edited. SHA-256 anchors re-measured and recorded in `contract.json`.
- **Stage 2 scratch feasibility (outside repo, not committed)**:
  `/tmp/opencode/I2cCore.lean` defines the model and `PrefixLe` via
  `prefixCode` with no Mathlib import, and closed all 14 frozen theorem
  statements (including the strengthened headline, prefix characterization,
  nonempty survivor, wire correspondences, uniqueness and eventual uniqueness
  with a `Fin.foldr` separation-bound construction, and both concrete `N = 2`
  witnesses) with `lake env lean` **exit 0**, zero `sorry`, no custom axioms.
  This directly confirms the strengthened headline is feasible and not merely a
  skeleton placeholder, and also confirms the local dead-end risks (e.g., the
  probe's `i2c_distinct_loses` collapsing to a 1-step contradiction at any
  differing bit; the need for a genuine induction/arithmetic proof of the
  prefix characterization) are addressed rather than hidden.
- **G2 skeleton check**:
  `lake env lean research/tasks/i2c-open-drain-arbitration/sketches/Skeleton.lean`
  → **exit 0**, expected 14 `sorry` warnings only, under
  `set_option autoImplicit false`. Definitions and statements compile against
  the Lean prelude only.
- **Contract lint**: `scripts/audit_runner.py` `lint_contract` on
  `research/tasks/i2c-open-drain-arbitration/contract.json` → `errors: []`,
  **PASS**; headline statement contains no `True`/`False`/`sorry`/`admit`/
  `by trivial` forbidden patterns and `formal.theorem` is present in
  `formal.statement`.
- **Bounded negative caveat**: Stage 1 live API/GitHub evidence is the only live
  survey carried into Stage 2 (not re-fabricated); local Stage 2 checks are
  registry/namespace/frozen-boundary/feasibility checks. No live duplicate was
  found in the queried surfaces; this remains bounded negative evidence, not a
  proof of universal absence.

## 3. Stage 1 safeguards mapped to Stage 2 frozen contract

| Safeguard | How frozen |
| --- | --- |
| 1. Additive / frozen, unique namespace | New module path `SilicaMine/Protocol/I2cArbitration.lean`, module/namespace `SilicaMine.Protocol.I2cArbitration`, declarations prefixed `I2c*`/`i2c*`/`PrefixLe`/`prefixCode`; has no imports beyond the Lean prelude; no frozen protocol module or generated file edited; `SilicaMine.lean` and `scripts/check_axioms.lean` only append at Stage 3/G5; `definitions_frozen` records measured SHA-256 anchors and null hash for the new module. Gate 1 RFC not needed. |
| 2. Strengthened headline / substance | Headline `i2c_open_drain_prefix_characterization` conjoins (i) arbitrary-`N` multi-cycle prefix characterization `i2c_active_iff_prefix_le`, (ii) `0 < N` nonempty survivor `i2c_nonempty_active`, (iii) all-survivor non-destructive wire equivalence `i2c_wire_iff_all_survivors_high`, and (iv) prefix-minimal survivor matching the wire bit `i2c_wire_eq_prefix_min`. `PrefixLe` is explicitly defined by binary `prefixCode` encoding of length-`t` lexicographic order with `false < true` (bit 0 most significant), with t=0/equal-prefix/N=0/1 edge handling documented. Companions include active monotonicity, one-step survivor/wire leaves, multi-cycle prefix agreement, dropout, unique survivor modulo equal prefixes, and eventual unique survivor for pairwise-distinct frames (`N > 0`). Probe `i2c_distinct_loses` and `i2c_wire_eq_survivor` are retained only as support/corollaries, not headline. |
| 3. Concrete vacuity witness | `audit/vacuity.lean` plan freezes concrete `N = 2` `i2cFrameDemo` (master 0 always false; master 1 true at bit 0 then false) proving cycle-1 master 1 dropout, master 0 survival, nonempty active, cycle-0 wire low, with explicit applications of generic headline theorems; plus `i2cFrameHighDemo` (both high at bit 0, master 0 low and master 1 high afterwards) proving cycle-0 wire high with both active, cycle-1 wire low, master 1 dropout at cycle 2, master 0 survival, and concrete prefix/unique instantiation. All hypotheses are concrete and satisfiable, no empty/`False` hypotheses. |
| 4. Mutants / reviewer plan | Acceptance requires 5 implementer mutants (`mutants: 5`) covering `I2cBusHigh` drive-check inversion, `I2cNextActive` dominant/recessive swap, `I2cNextActive` dropping `I2cBusHigh` or active conjunct, `I2cActiveRun` initial active false mutation, and concrete witness frame mutation; all must fail `lake env lean` (killed). Stage 4 reviewer must author >=1 `indep_*.lean` mutant from the contract only (`--require-independent-mutants 1`), all killed. |
| 5. Independent exact crosscheck | `scripts/crosscheck/i2c-open-drain-arbitration.py` (stdlib only, no Lean import) re-implements exact model and PrefixLe/prefixCode, enumerates small `N ∈ {2,3,4}` and multiple frame schedules, checks active sets, prefix agreement, lex-min prefix characterization, dropout, nonempty survivor, uniqueness/eventual uniqueness, wire high/low, survivor/wire equality, all-survivor wire iff, prefix-min wire witness, concrete witnesses and headline instantiation, and runs sabotage variants (dominant/recessive inversion, BusHigh inversion, dropped `I2cBusHigh`/active conjunct, init false, wrong `PrefixLe` order, wrong wire definition) that MUST fail and be detected; ends with `Checker.finish()` JSON. |
| 6. Axioms / build / purity | Axiom whitelist `[propext, Classical.choice, Quot.sound]`; `#print axioms` block planned in `scripts/check_axioms.lean` at G5 for headline and key companions; no `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; `lake build SilicaMine.Protocol.I2cArbitration` and `bash scripts/verify.sh` exit 0 at Stage 3/G5. |
| 7. Scope non-claims | Non-claims freeze: analog rise/fall delay, 4-state X/Z, clock stretching/synchronization, START/STOP condition, address/ACK/byte framing, staggered/subset start, bus idle/busy, liveness/fairness/starvation, full I2C/CAN compliance, RTL/netlist, existing `RoundRobinArbiter` re-skin; all `N` masters active from bit 0; uniqueness modulo equal prefix/frame prefixes; `N = 0` vacuous edge documented separately. |
| 8. Novelty wording | `REFORMALIZATION` / artifact-library extension; no mathematical novelty; bounded negative prior art only; honest caveat and no external publication/metadata changes. Ledger row updated separately. |

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Bos–Reniers 1997, *The I2C-bus in discrete-time process algebra* | `10.1016/S0167-6423(96)00036-6` (Crossref/OpenAlex verified) | Process-algebra model of I2C wired-AND bus lines, master/slave behavior, timing, §6.4 multi-master arbitration/clock synchronization | Informal/process-algebra semantics model, not a Lean 4 kernel-checked arbitrary-`N` frame-stream theorem with lexicographic-prefix survivor characterization, nonempty survivor, prefix-min wire correspondence and witness/audit artifact. |
| 2 | Emerson–Namjoshi CAV 1998 | `10.1007/BFb0028766` (Crossref/OpenAlex verified) | Parameterized arbitrary-instance model checking and exact finite-state abstraction for SAE-J1850 single-wire on-the-fly arbitration | Protocol-specific model-checking/abstraction; no reusable Lean 4 arbitrary-`N` Boolean open-drain frame-stream API, lex-prefix characterization, or concrete witness/audit artifact. |
| 3 | Humbel et al. SPIN 2021 | `10.1007/978-3-030-84629-9_10` (Crossref/OpenAlex verified) | Layered I2C specification model checking in Promela/DSL | Multi-controller not supported; theorem prover future work; no arbitrary-`N` mechanized wired-AND prefix/survivor/wire theorems. |
| 4 | Lu et al. Electronics 2025 | `10.3390/electronics14183574` (Crossref/OpenAlex/S2 verified) | SystemVerilog I2C VIP, SVA monitors and error injection including multi-master arbitration verification | Verification IP/assertion simulation; not a theorem-prover artifact and no arbitrary-`N` prefix/min-survivor characterization. |
| 5 | Pan et al. ENTCS 2014 | `10.1016/j.entcs.2014.12.004` (Crossref/OpenAlex verified) | CAN bus UPPAAL timed-automata verification | Timed-automata model checking for CAN; not Lean kernel theorem and different model/claims. |
| 6 | Kimm–Kimm 2019 | `10.1007/978-3-030-19063-7_17` (CrossRef/OpenAlex verified) | CAN starvation-free bitwise arbitration SPIN/Promela verification | Model checking for CAN starvation-free arbitration; no Lean 4 arbitrary-`N` prefix/wire/uniqueness artifact; different protocol/tool. |
| 7 | Xia–Ashar VLSI Design 2000/2002 | `10.1109/ICVD.2000.812648` (OpenAlex verified) | 4-client base + inductive `N` SoC token-ring arbiter verification | Different motif: centralized token-ring arbitration, not distributed open-drain wired-AND dropout/prefix semantics. |
| 8 | GitHub Lean bounded hits: `rootkiller6788/mini-industrial-communication-protocol` `Core/Frame.lean` | GitHub code search (bounded, authenticated, relevance-ranked) | `BusLevel` dominant/recessive and two-frame ID comparison lemmas `arbitrationWinner_id_le`/`_comm` | Only 2-frame ID comparison lemmas in a generated-style C-oriented repo file; no arbitrary-`N` bit-level frame stream, prefix characterization, survivor nonemptiness, wire correspondence, audit or crosscheck. Not a verified Lean library artifact. |
| 9 | GitHub Lean bounded hits: `brentius/asiclib` `Expect.openDrain`, `2AMLogic/sg13cmos5l-protocol-emulator`, `exaspec/leanexe` | GitHub code search (bounded) | `openDrain` predicate; BitVec 8 physical pad skew glitch-freedom; OLED register comment | Physical pad/comment/predicate fragments; no arbitrary-`N` arbitration model or prefix/survivor/wire theorems. |
| 10 | Own protocol library: `RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL`, `CdcFifo`, `CdcLatency`, `XBusArbiter` | Frozen SHAs in `contract.json#definitions_frozen` | Centralized request/grant arbiter, single-slave protocols, CDC FIFO/latency, four-state X bus boundary | Different protocol motifs; none models multiple masters contending on one open-drain wired-AND wire with per-bit dominant-dropout survivor sets and prefix characterization. Import/untouched substrate and non-re-skin boundary, not the claim. |
| 11 | Own Stage 0 probe `research/tasks/next-motif-rfc/sketches/Stage0Probe.lean` | local file | I2C section first lemmas (`i2c_distinct_loses`, `i2c_active_agree`, `i2c_wire_eq_survivor`) and `i2cFrameDemo` witness | Stage 1 found `i2c_distinct_loses` collapses to a 1-step Boolean contradiction at any differing bit (no `Nat.find` minimality / cycle induction needed); `i2c_wire_eq_survivor` is definitional `.symm`; survivor uniqueness, prefix characterization and nonempty-survivor theorem absent; `N=0` vacuity not documented. This Stage 2 contract explicitly strengthens beyond it (or kills under falsifier #2). |
| 12 | Own X-boundary protocol/tasks: `XPowerRetention` (#90), `XSramCollision` (#87), `ScopedSramExclusive` (#113), `ScopedPowerRetained` (#114 work) | Internal issues/SHAs | Four-state X boundary, rate/latency refinement, scoped protocols | Different model layer and claims; no Boolean open-drain wired-AND frame-stream model or lexicographic-prefix characterization. No cross-task namespace reuse. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module
`SilicaMine/Protocol/I2cArbitration.lean` (module/namespace
`SilicaMine.Protocol.I2cArbitration`, no imports beyond the Lean prelude) with
definitions `I2cActive`, `I2cBusHigh`, `I2cNextActive`, `I2cActiveRun`,
`I2cWireHigh`, `prefixCode`, `PrefixLe`, concrete witness frames
`i2cFrameDemo`, `i2cFrameHighDemo`; headline
`i2c_open_drain_prefix_characterization` and companion theorems
`i2c_active_iff_prefix_le`, `i2c_active_monotone`, `i2c_nonempty_active`,
`i2c_kept_matches_wire`, `i2c_wire_eq_survivor`,
`i2c_wire_iff_all_survivors_high`, `i2c_wire_eq_prefix_min`,
`i2c_active_agree`, `i2c_distinct_loses`, `i2c_unique_survivor`,
`i2c_eventual_unique_survivor`, `i2c_arbitration_witness`,
`i2c_wire_high_witness`; Stage 3 audit (vacuity, >=5 implementer mutants +
>=1 independent mutant, stdlib crosscheck with sabotage detection, axiom
whitelist, `verify.sh`).

**Out of scope / non-claims:** no mathematical novelty
(REFORMALIZATION / artifact-library extension); analog rise/fall delay, wire
capacitance, wired-AND voltage/current physics, clock stretching/clock
synchronization, metastability or 4-value X/Z/tri-state modeling; no full
I2C/CAN protocol (START/STOP, address/ACK/byte framing, bus idle/busy,
repeated start, CRC, compliance); no liveness/fairness/starvation; no
staggered or subset start (all `N` masters active from bit 0); no uniqueness
claim for equal-prefix masters (equal prefixes co-survive, uniqueness modulo
equal prefix); no `N = 0` non-vacuity claim (documented vacuous edge); no RTL,
netlist, synthesis, timing or new cost/observer relation; no existing
`RoundRobinArbiter` re-skin; no frozen-definition edit; no unrelated dirty
main-tree file or #112/#114/#123/#125/#126 file/worktree touched; no external
publication or artifact-v1.6/Zenodo/alphaXiv metadata change without explicit
user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (direct duplicate).** If a live re-check finds an existing Lean 4
   mechanized arbitrary-`N` open-drain multi-master wired-AND arbitration
   theorem with prefix/survivor/wire/witness/audit content, abort as DUPLICATE
   and retract novelty claim. (Bounded Stage 1 search found none; rootkiller6788
   CAN `Frame.lean` has only 2-frame ID comparison lemmas.)
2. **F2 (wrapper-only / probe re-package / trivial collapse).** If the contract
   or Stage 3 result reduces the headline to the Stage 0 probe's 1-step Boolean
   contradiction (`i2c_distinct_loses`), definitional `.symm`
   (`i2c_wire_eq_survivor`), finite `N = 1/2` case check, or an existing
   one-step lemma re-packaging without the genuine arbitrary-`N` multi-cycle
   lexicographic-prefix characterization, nonempty survivor for `0 < N`, and
   prefix-minimal wire correspondence, **STOP and KILL** rather than freeze a
   weak wrapper. Stage 2 feasibility already checked all 14 closed statements
   in scratch Lean (exit 0), including the strengthened headline.
3. **F3 (frozen edit / scope violation / namespace collision).** If Stage 3
   requires editing any frozen protocol module/definition/theorem/generated
   file, changing an append-only anchor beyond the single import/axiom block,
   importing or modifying another task's module, or claiming analog/4-state
   X/full I2C/CAN/RTL/RoundRobin re-skin, stop and escalate; new additive module
   only.
4. **F4 (vacuity / audit failure).** If concrete `N = 2` witnesses are missing
   or vacuous, `PrefixLe` is wrong on `t = 0` / equal-prefix / `N = 0/1` edges,
   fewer than 3 implementer mutants or any mutant kill fails, Stage 4
   independent mutant absent/un-killed, stdlib crosscheck or sabotage detection
   fails, or axioms exceed `[propext, Classical.choice, Quot.sound]`, kill/fix.
5. **F5 (overclaim).** If any prose/paper/intro claims mathematical novelty,
   full I2C/CAN compliance, analog timing, liveness/fairness, RTL/netlist, or
   unapproved publication/metadata change, revise/kill.
6. **F6 (rewrite of frozen model to prove).** Never weaken a frozen signature
   (e.g., add `0 < N` to the headline's first clause, restrict to `N = 2`,
   assume distinctness to hide equal-prefix tie behavior, or replace `PrefixLe`
   with an ad-hoc order after the fact). If a frozen statement cannot close,
   report `STUCK`/KILL rather than silently altering the contract.
7. **Escalation/fallback**: 3 consecutive compile retries without progress on
   one lemma -> `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the
   closed prefix, never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library
extension of the existing SilicaMine protocol library.** No direct external
duplicate in the queried surfaces (bounded negative evidence); the Stage 1
probe triviality is addressed by a strengthened arbitrary-`N` headline with
multi-cycle lexicographic-prefix survivor characterization, nonempty survivor,
prefix-min wire correspondence, uniqueness/eventual uniqueness, and concrete
`N = 2` low-wire/high-wire witnesses, all closed in scratch Lean feasibility
(exit 0) and reproduced as G2 skeleton signatures (exit 0, sorry warnings
only). Stage 2 artifacts `contract.json`, `blueprint.md` and
`sketches/Skeleton.lean` are committed on `main`; contract lint PASS and G2
skeleton typecheck PASS before the label moves to `stage:3-mining`.
