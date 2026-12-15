# G0 novelty — issue #89 `x-sram-uninit` (candidate A1, primary only)

Date: 2026-12-15. Stage 2 (novelty gate G0). Classification: **REFORMALIZATION**
(artifact / library extension; no mathematical novelty claimed). Not DUPLICATE.
The R-W-collision branch of #89's boundary is already owned by merged #87
(`x-sram-collision`, PR #88) and is **excluded** from this contract; only the
uninitialized-memory-array boundary is frozen here. Stage 0 + Stage 1 record:
issue #89 body and its single Stage 1 survey comment (read in full). Stage 1
verdict: PASS to G0 as REFORMALIZATION / artifact-extension candidate, no
novelty claim yet. This document freezes A1 in `contract.json` / `blueprint.md`
/ `sketches/Skeleton.lean` (G2 typecheck exit 0, `sorry` warnings only).

## Query log

Stage 1 (2026-12-15, record from issue #89 comment; authenticated `gh api
search/code`): `FourState uninitialized language:Lean` = 1 (`zhanghongce/
verilog-diff`, content-checked: tool-divergence interface only);
`"memory array" FourState language:Lean` = 0; `SRAM uninitialized
language:Lean` = 7 (LeanHardware + noise, content-checked);
`"FourState" "memory" language:Lean` = 0; `"FourState" "array" language:Lean`
= 6 (math/unrelated); `"X-pessimism" language:Lean` = 0; `"X-optimism"
language:Lean` = 4 (`thomasnormal/proglib`, `svgolf`, content-checked);
`"uninitialized" "SkidInput4" language:Lean` = 0; `"FourState"
language:Lean` hit HTTP 403 rate-limit and stayed **UNVERIFIED**. Local
`mine_map.py check --external`: `uninitialized memory X propagation` = 0,
`SRAM uninitialized X` = 0, `memory_x_sticky_persistence` = 0,
`four-valued memory uninitialized hardware` = SIMILAR_EXISTS (12, local X
detector substrate only), `memory array uninitialized formal semantics` =
SIMILAR_EXISTS (12, 2-state FIFO memory only).

Stage 2 live re-spot-check (2026-12-15, this agent):
- `python3 scripts/mine_map.py check "uninitialized memory array FourState X
  sparse write persistence" --external` = `SIMILAR_EXISTS` (exit 12), only
  reusable target `spec_yosys_fifo_param` (2-state FIFO memory, no X/Z).
- `python3 scripts/mine_map.py check "memory_x_sticky_persistence" --external`
  = `CLEAR_TO_MINE` (exit 0).
- arXiv API: `all:"uninitialized memory" AND all:"formal" AND all:Lean` = **0**;
  `all:"FourState" AND all:"memory"` = **0**; `all:"uninitialized" AND
  all:"SRAM" AND all:"verification"` = 1 irrelevant hit (wireless embedded
  entropy bootstrapping). Bounded negative evidence, not completeness.
- OpenAlex: `uninitialized memory formal verification hardware` = 2 (software
  reachability 2012; bare-metal avionics core 2026, neither a four-valued
  memory-array persistence/refinement theorem); `four-valued memory array
  uninitialized X propagation` = **0**; `Lean 4 four-valued memory
  uninitialized` = **0**.
- Crossref metadata resolved (HTTP 200): `10.1109/asic.2002.1158031` = *Using
  formal techniques for identifying uninitialized registers in SoC designs*;
  `10.1109/acsd.2017.12` = *Formal Design and Verification of an Asynchronous
  SRAM Controller* (2017); `10.1109/tc.2018.2808185` = *Metastability-Containing
  Circuits* (2018).
- GitHub code search re-spot-check from this shell returned **HTTP 401
  Unauthorized** (no token in this Stage 2 process), so `FourState
  uninitialized language:Lean` and `"memory array" FourState language:Lean`
  are **UNVERIFIED** at Stage 2; the Stage 1 authenticated results above are
  the best available bounded negative evidence (one irrelevant tool-divergence
  hit, no memory-array persistence theorem). This is recorded honestly rather
  than claiming an authenticated zero.

## Prior-art table

| Source | What it proves/shows | FourState uninit array sparse-init + persistence + LatencyRefines? | URL / DOI |
|---|---|---|---|
| `hkust-zhiyao/LeanHardware` (content-checked Stage 1) | 2-state `BitVec` `MemBlock`; `init : Option (...) := none` leaves memory unconstrained; modules with `mems` excluded from whole-design cycle theorem | No — 2-state only, no per-cell uninit flag, no write-initializes-one-cell persistence, no latency theorem | https://github.com/hkust-zhiyao/LeanHardware |
| `zhanghongce/verilog-diff` (content-checked Stage 1) | 4-value `LogicVal`; `initialRegisterDiverges` models Icarus X vs Verilator 0 tool divergence | No — tool-divergence interface, no memory array, no sparse write persistence or `LatencyRefines` | https://github.com/zhanghongce/verilog-diff |
| `thomasnormal/proglib` (content-checked Stage 1) | 4-value `Logic`/`LVec` expression semantics and driver resolution | No — expression layer only, no memory-array uninit persistence theorem | https://github.com/thomasnormal/proglib |
| ASIC 2002 | BDD constant-propagation identification of uninitialized registers in SoC designs | No — register-identification tool, non-Lean, no FourState array flag/write-init/persistence | https://doi.org/10.1109/asic.2002.1158031 |
| ACSD 2017 | Formal design/verification of asynchronous SRAM controller | No — speed-independent controller, no FourState uninit persistence theorem | https://doi.org/10.1109/acsd.2017.12 |
| TC 2018 | Metastability-containing circuits time/value-discrete model | No — physics-leaning model, no Lean uninit-array persistence | https://doi.org/10.1109/tc.2018.2808185 |
| arXiv 2012.02791 | Unified gate-level propagation analysis (X/fault/IFT) | No — non-Lean analysis model, no memory-array sparse init / refinement theorem | https://arxiv.org/abs/2012.02791 |
| arXiv 2407.08663 / 2401.08881 | Software/GPU uninitialized-memory defenses/attacks | No — software/GPU security, not hardware 4-value semantics or Lean refinement | https://arxiv.org/abs/2407.08663 , https://arxiv.org/abs/2401.08881 |
| Own #87 `XSramCollision` (merged PR #88) | Sparse R/W-collision memory over `XStateW D`, known-zero init; collision taints target `.x`, persists under arbitrary accesses; blocks `LatencyRefines` | Yes — substrate reused via `SRAMInput` / `sramToSkidInput` / `memFreeStreamSpec`; but init is all-known-zero and frozen `xStep` is absorbing `.x`, so it has no uninitialized cell flag, no write-clears-uninit initialization, and no unwritten-cell/initialized-flag separation | `SilicaMine/Spec/XSramCollision.lean` |
| Own #85 `XResetSticky` (merged PR #86) | Single-register reset-seeded sticky `.x` under ∀inp; flag clears but reg never clears | No — single register, no sparse array, no uninit flag cleared by writes, no clean-neighbour preservation | `SilicaMine/Spec/XResetSticky.lean` |
| Own #73/#67/#53 (`XStickyLatency`, `StatefulXDetectorWidth`, `StatefulXDetector`) | Frozen `xStep` (absorbing `.x`), `xRunW`, `xTopObs`, `xFreeStreamSpec`, `xTopObs_reg_x_eq_one` | Reused verbatim; none states per-cell uninit flag + sparse write initialization + unwritten/initialized persistence | `SilicaMine/Spec/XStickyLatency.lean`, `StatefulXDetectorWidth.lean`, `StatefulXDetector.lean` |
| Own `RtlSyncFifo` | 2-state FIFO memory with sparse `Function.update` precedent | No — explicitly 2-state, no X/Z, no uninit flag | `SilicaMine/Spec/RtlSyncFifo.lean` |

Reusable frozen names verified by source grep (Stage 2): `SRAMInput`
(XSramCollision:48), `sramToSkidInput` (:79), `memFreeStreamSpec` (:84),
`memFreeStreamSpec_apply` (:191), `xTopObs` (XStickyLatency:54),
`xFreeStreamSpec` (:60), `xTopObs_reg_x_eq_one` (:102), `XState`
(StatefulXDetector:42), `xReset` (:65), `xDet` (:76), `XStateW`
(StatefulXDetectorWidth), `SeqCircuit` (Core/Circuit:4), `LatencyRefines`
(Core/LatencyRefinement:52). The committed `lemma_index.json` is intentionally
stale re #73/#85/#87 and is not rebuilt by this Stage 2 task.

## Classification and frozen design

**REFORMALIZATION / artifact extension** (library/benchmark/engineering).
Not DUPLICATE: no mechanised Lean FourState uninitialized-memory-array model
with per-cell uninitialized flag separated from data, sparse write
initialization of only the target cell, multi-cycle persistence of unwritten
cells and initialized flag, and a sub-unity `LatencyRefines` obstruction was
found in the queried scope (bounded negative evidence above). No
verified-novel-candidate / mathematical novelty is claimed.

**Public claim (one sentence).** In a new module only, a sparse FourState
memory array whose cells start uninitialized (`reg = .x`, per-cell `underRst =
true`) has a write step that initializes only the target cell (`reg := din`,
`underRst := false`, neighbours preserved), while unwritten cells persist
under arbitrary other-address accesses and an initialized flag persists
monotonically under every input; this blocks every sub-unity `LatencyRefines`
claim with an explicit no-write witness stream and observation gap exactly 1.

**Frozen new definitions (new module only, after `XSramCollision` import).**
- `memUninitStep s i`: if `i.we = .one` then
  `Function.update s i.waddr { reg := i.din, underRst := false, muxX := false }`,
  else `s`. Deliberately NOT frozen `xStep`: frozen `xStep` is `.x`-absorbing
  and cannot clear uninitialized state, which is exactly the technical gap.
  No collision branch is included (collision is #87's claim).
- `memUninitCircuit D`: init every cell `{ reg := .x, underRst := true, muxX :=
  false }` (width image of frozen `xReset`), next `memUninitStep`, out `id`.
- `memUninitStream a`: every cycle a no-write read-style access with `waddr =
  a`, `raddr = a`, `we = .zero`, `re = .one`, `din = .one`.
- Reuses frozen `SRAMInput`, `sramToSkidInput`, `memFreeStreamSpec` from #87
  and `xTopObs`, `xFreeStreamSpec`, `xTopObs_reg_x_eq_one` from #73 verbatim by
  import; never redefines them. The ideal spec is therefore already the
  explicitly documented transport `memFreeStreamSpec` (with frozen
  `memFreeStreamSpec_apply` by `rfl`), with no new adapter.
- Frozen new sub-state variables: per-cell `underRst` (uninitialized flag)
  and per-cell `reg` (data), plus target/neighbour cells — at least two
  independent state variables as required by the seed checklist.

**First lemma (Stage 0/1 name mapping).** Seed `memory_x_sticky_persistence`
is realised as the leaf `memUninit_write_initializes_only_target` plus the
persistence core `memUninit_unwritten_persists` (and initialized-flag
monotonicity `memUninit_initialized_monotone`), with headline
`memUninit_blocks_latencyRefines`. `formal.statement` freezes the headline;
`formal.supporting_theorems` freezes all seven companions.

**Honest relation to #85/#87 (re-skin check).** #85 has one register with
reset-seeded `.x` that is never cleared; #87 has a known-zero-initialised
array whose frozen `xStep` is `.x`-absorbing and whose step adds collision
taint, never clearing uninit. This task's content is the opposite direction on
a sparse array: a separate uninitialized flag is *cleared* on a target-only
write while data is installed, an unwritten cell's flag/reg stays fixed under
other-address accesses, and an initialized cell's flag is monotone under every
later write. If Stage 3 can only prove the one-step `Function.update` unfold
without the multi-cycle persistence and flag/data separation theorems
surviving standalone, the task is killed/demoted per F1.

## Falsifier (確実な新規性)

- **F1 (mandatory kill):** if the headline collapses to a one-step
  `Function.update` / pointwise `xStepW` / `xRst_x_optimism_width`
  re-application, or reduces to a #85/#87 re-skin because the new step's
  uninitialized flag cannot be cleared/persisted independently, so that the
  multi-cycle persistence (`memUninit_unwritten_persists`,
  `memUninit_initialized_monotone`), flag/data separation, and latency
  conclusion do not survive as standalone theorems → **KILL** and demote to a
  note.
- **F2:** the `D = 2` non-vacuity witness (`memUninit_nonvacuous`: write cell
  0, cell 1 remains uninitialized, target/neighbour separation, observation
  gap 1) must exist; absence → KILL.
- **F3:** if Stage 3 needs to edit any frozen file/definition, redefine
  `xTopObs` / `xFreeStreamSpec` / `memFreeStreamSpec` / `SRAMInput`, or claim
  R-W collision (owned by #87), full Verilog X semantics (Z strength,
  multiple drivers, gate delay), electrical SRAM timing, a new pin or a new
  cost API → stop/escalate.
- **Duplicate abort:** a live re-check finding a mechanised (Lean or
  comparable kernel-checked) FourState uninitialized-memory-array sparse-init
  persistence / refinement theorem aborts as DUPLICATE.

## Non-claims

No R-W collision claim (owned by #87); no full Verilog X semantics; no Z
strength resolution, multiple drivers, gate/transport delay, scheduling or
IEEE-1800 conformance; no electrical SRAM/bitline/sense-amplifier/retention
physics; no read-data-path semantics beyond cell state (`out := id`); no
`we`/`re` value other than `.one` asserted; no new pin/cost API/external tool
(Yosys/pono/BTOR2/bv_decide/native_decide); no publication (new arXiv/Zenodo
version or external posting prohibited without explicit user approval); no
mathematical novelty claim.

## Frozen file hashes (measured live 2026-12-15)

```
b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1  SilicaMine/Spec/StatefulXDetector.lean
ceb81a30bab85d3ef6af9f52c498df814da090cfbced21c53258cc16d451455c  SilicaMine/Spec/StatefulXDetectorWidth.lean
bc098be6a3243cfe08416c7bb70fa926e9e25d96e0a0b3b345b9865d14b7cf2d  SilicaMine/Spec/XStickyLatency.lean
c463da53967072c22a219dcf038a1e4e0880907fa43942da03095c972dbe4a35  SilicaMine/Spec/XSramCollision.lean
a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a  SilicaMine/Spec/XFreeRefinement.lean
d6456b5f12ea6ad477457dd95264d83d0dccc6c7cc73e31be57c255a6d1c375b  SilicaMine/Spec/XOptimismCheck.lean
05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b  SilicaMine/Core/Circuit.lean
32e8de4cac54f204f689f0b2107a1109d21fc081e72745b7d7fda1e9cfed18d0  SilicaMine/Core/LatencyRefinement.lean
2d00a4227d5ae521eeba234b6a074c08a8e0e13f44df78f5f3c5163fba822809  SilicaMine/Core/CostRefinement.lean
47a504e220d5258f52db94c8b51caef6818ad1df92036e159cb10848fb159e97  SilicaMine/Spec/RtlCost.lean
75d3a53f1df009a0f5a886285f2127695749474da674592f95dad0cd4d9b1954  SilicaMine/Spec/XResetSticky.lean
d78c9f6b956157694e13994c768e8e2e67211e097fdc1a62511c751d48f80a02  SilicaMine.lean
36749366b989ed2f1b2043dd901b7dfdea673b8b2ce61d6cafcec11e8f725e60  scripts/check_axioms.lean
```

`SilicaMine/Spec/XSramUninit.lean` is new in Stage 3 (`sha256: null` now; hash
recorded in `research/logs/proof_log.jsonl` at G5).
