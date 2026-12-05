# G0 — Novelty / scoping decision for #58 (`prim_fifo_async` CDC safety)

- **Date**: 2026-12-05
- **Issue**: [#58](https://github.com/kyama17/SilicaMine/issues/58); Stage 1 record = the issue body itself (no Stage 1 comment was posted on #58; this document is the first formal record).
- **Verdict**: **REFORMALIZATION + narrow NEW (integration artifact)**. Proceed to G1 / Stage 3. The headline is a kernel-checked link from an **adapted** OpenTitan `prim_fifo_async` netlist to an explicit **nondeterministic metastability-resolution premise** and a two-clock stale-pointer invariant, with a killer mutant. The Gray arithmetic and the abstract two-clock FIFO safety are already mined (`proto_cdc_fifo`, `proto_cdc_latency`) and are **inputs, not the claim**.

---

## 1. Gate inputs (checked at Stage 2; no worktrees, no Lean modules, no build)

| Check | Result |
| --- | --- |
| Local gate | `python3 scripts/mine_map.py check "OpenTitan prim_fifo_async CDC Gray pointer metastability abstraction two-clock FIFO" --external` → **`SIMILAR_EXISTS` (exit 12)**. **Not** `ALREADY_MINED`, **not** `IN_PROGRESS` → G0 passes. Reusable targets: `proto_cdc_fifo`, `proto_cdc_latency`, `spec_yosys_prim_fifo`, `spec_prim_fifo_observables`, `spec_prim_arbiter_ppc`, `spec_arbiter_liveness_n4/n8`. |
| Source / tool pins | OpenTitan commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (2025-05-19, Apache-2.0); Yosys `0.71+164` (git `9e75a4385`, oss-cad-suite 2026-12-01) at `/tmp/opencode/oss/oss-cad-suite/bin/yosys`. Read-only probe under `/tmp/opencode/cdc_async_probe`, **nothing added to the repo at Stage 2**. |
| Elaboration | Unmodified pinned `prim_fifo_async.sv` + **two-item shim** elaborates under Yosys 0.71. At `Depth=4, Width=8` (`PTR_WIDTH=3`, full `dec2gray`/`gray2dec` branch): **59 cells**, JSON SHA-256 **`290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08`**, reproduced byte-identically in two independent runs. At `Depth=2, Width=8` (probe only): 45 cells, `eca47e3265fe28e0bb639fc2100c64403a58ab970a8826fa5be52d87c8fcfd18` — not claimed. |
| Frozen reusable base | `SilicaMine/Protocol/CdcFifo.lean` (`65237bea…`, `gray_step_oneBit`, `sample_old_or_new`, `grayDecode_sample`, `sampled_pointer_conservative`, `kth_pop`, `Clock`/`wTime`/`rTime`), `SilicaMine/Protocol/CdcLatency.lean` (`39e077b9…`), `SilicaMine/Spec/YosysPrimFifo.lean` (`8f6e31c9…`), `external/opentitan/shim/prim_util_pkg.sv` (`121c9e80…`). Additive reuse only. |
| First-lemma feasibility (non-kernel probe) | Exact Python replay of the pinned 3-bit conversion and the Cummings Gray sequence: `gray` on `[0,8)` is `0,1,3,2,6,7,5,4`; all 8 cyclic steps have Hamming distance exactly 1; `gray2dec ∘ dec2gray = id` on all 8 values. Binary mutant at the wrap `3 (011) → 4 (100)`: `resolve 3 4 mask` yields the ghost codes `2,1,0,7,6,5` for 6 of 8 masks and the true endpoints only for `mask ∈ {0,7}`. Exploratory evidence only; Lean kernel at Stage 3 is the acceptance gate. |

**Classification rationale.** Every mathematical ingredient is known: Cummings' Gray-code CDC (SNUG 2002), two-flop synchronization, conservative full/empty tests, and the already-mined Lean two-clock FIFO model. The narrow new part is the **artifact**: a pinned external RTL image (not byte-identical upstream) whose Gray conversion facts are transferred to a **kernel-checked** explicit resolution premise and a two-clock stale invariant, with vacuity traces, three mutants, a stdlib cross-check, and an admittedly narrow non-claim boundary (digital abstraction only; no analog/MTBF).

---

## 2. Frozen headline (post-F1)

> For the adapted OpenTitan `prim_fifo_async` netlist at `Depth=4, Width=8` (3-bit pointers, 59 cells, SHA `290a762b…`), the netlist's Gray conversion agrees with the reflected Gray code on `[0,8)` (round-trip identity, one-bit cyclic steps); when a two-flop synchronizer samples a changing Gray pointer, modeling each bit as resolving independently to its old or new value gives `resolve g_old g_new mask`, and `hamming g_old g_new ≤ 1` implies the result is exactly `g_old` or `g_new` (no ghost pointer); under every `(tick_w, tick_r)` interleaving the synchronized pointers stay at most two pointer-steps stale, so `full_o`/`empty_o` are conservative (no overflow, no underflow) and the emitted beats are a prefix of the accepted writes in order. The kernel accepts every theorem with `decide`/existing theorems only; the digital resolution premise is explicit and analog convergence/MTBF is a non-claim.

**Explicit premise.** `resolve g_old g_new mask := (g_old &&& ~~~mask) ||| (g_new &&& mask)` is a *modeling choice* (the Cummings digital abstraction), not a proved physical fact. The theorem is conditional on `hamming g_old g_new ≤ 1`; it does not assert that real metastability always resolves within two cycles.

---

## 3. Prior art (API / URL verified 2026-12-05)

| Work | URL (verified) | What it establishes | Boundary vs #58 |
| --- | --- | --- | --- |
| Cummings, *Simulation and Synthesis Techniques for Asynchronous FIFO Design*, SNUG 2002 | <https://www.paradigm-works.com/hubfs/49408364/technical-library/Sunburst/CummingsSNUG2002SJ_FIFO1_rev1_3.pdf> (HTTP 200, `application/pdf`) | Gray pointers (one bit changes per count), two-flop synchronizers, full/empty tests, gray extra MSB trick. The standard **digital** abstraction. | No machine-checked model, no external RTL pin, no explicit nondeterministic `resolve` lemma, no mutant audit. This is our premise, not our novelty. |
| OpenTitan `prim` documentation + pinned RTL | <https://opentitan.org/book/hw/ip/prim/> (HTTP 200); <https://raw.githubusercontent.com/lowRISC/opentitan/d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e/hw/ip/prim/rtl/prim_fifo_async.sv> (HTTP 200) | `prim_fifo_async` instantiates `prim_flop_2sync` twice, uses `dec2gray`/`gray2dec` for `Depth>2`, and carries `GrayWptr_A`/`GrayRptr_A` Hamming assertions and `ParamCheckDepth_A`. | Upstream is a reference design with simulation/FPV assertions, not a Lean transfer. We claim a shim-adapted netlist image and a kernel theorem, not byte-identical upstream or its DV coverage. |
| QiMeng-TheoremV | <https://arxiv.org/abs/2611.36857v1> (arXiv API verified); full text §IV-D: “TheoremV targets synchronous single-clock synthesizable RTL … Extending support to multi-clock or gated-clock domains, tri-state/inout interfaces, and x/z semantics is left for future work.” | Agentic Lean 4 proofs of end-to-end **functional equivalence** for large synchronous designs. | Multi-clock explicitly out of scope; no CDC/metastability contract, no OpenTitan pin, no abstract stale-pointer transfer. |
| ASIClib SPEC, commit `09e586d` | <https://raw.githubusercontent.com/brentius/asiclib/09e586d/docs/SPEC.md> (HTTP 200) | Yosys→Lean models; `[clock] ports = ["clk_a", "clk_b"]` declares **independent clock domains**; safety assertions re-proved in Lean; per-interface stall safety. | It does **not** ignore CDC: it supports declared independent clocks. What is absent is an explicit nondeterministic metastability-resolution lemma, an async-FIFO stale-pointer invariant derived from a pinned external netlist, and our killer-mutant audit. Liveness is scoped out in ASIClib v1 — but Pono 2.0 (FM 2026, DOI `10.1007/978-3-032-26220-2_1`) supports liveness, so we never claim model checkers are safety-only. No ASIClib code is used or vendored. |
| LeanHardware | <https://arxiv.org/abs/2612.05355v1> (arXiv API verified) | Intent→RTL: designer oracle disambiguates the spec, then Lean-checked unbounded refinement from generated `LeanRTL` to `LeanSpec`. | Starts from a *newly generated* design; no externally authored RTL, no CDC/async FIFO, no metastability premise, no post-hoc mutation audit. |
| Lean 4 code search (negative evidence) | <https://github.com/search?q=prim_fifo_async+language%3ALean&type=code> (queried via `gh search code`) | `prim_fifo_async language:Lean` → **0** hits; `gray2dec language:Lean` → **0** hits. `metastability language:Lean` hits only transformer/optimization papers (`fxeqxmulfx/transformer`), and `async FIFO language:Lean` hits distributed/runtime FIFOs (`verse-lab/veil`, `syncom-systems/l2r`), not CDC hardware. arXiv `all:"asynchronous FIFO" AND all:"Lean"` → 0 entries. | Absence of hits is supporting evidence, not the novelty argument. |

**Precisely what is NOT yet done**: no artifact chains an externally authored, pinned, shim-adapted async-FIFO netlist through (i) RTL Gray conversion facts, (ii) an explicit nondeterministic bit-resolution lemma with a no-ghost corollary, (iii) a two-flop/two-clock stale-pointer invariant, and (iv) a mutant that deterministic simulation passes but the nondeterministic model kills — with vacuity, independent cross-check and axiom audit, inside the Lean kernel.

---

## 4. Falsifiers (verbatim from #58) and their G0 dispositions

- **F1** — *「Gray→binary の往復と Hamming ≤ 1 が 1 ステップ `decide` で全て閉じ、メタスタビリティ抽象が不要なら『抽象の必然性』を取り下げる。」* **Partially fired.** At pinned `PTR_WIDTH=3`, round-trip, Hamming-one and even `resolve_holds_old_or_new` are finite `decide` facts (512 mask/code pairs); Python replay above confirms the arithmetic. **Decision**: demote the Gray arithmetic to supporting lemmas and make **no** novelty/necessity claim for the proof method. The second clause does **not** fire: `resolve` remains a required *semantic premise* — the binary mutant's ghost codes exist because of the resolution model, not because of how the lemma is proved. Keep the premise in the contract; G3 must show the killer mutant is killed under it.
- **F2** — *「バイナリポインタ mutant が決定論シミュレーションでも kill でき、非決定性モデルが不要なら差別化主張を縮小。」* **Guard retained, not fired at G0.** The non-kernel replay shows a clean deterministic two-clock interleaving only ever observes `3` or `4` at the wrap, so the mutant survives there, while `resolve 3 4 mask` produces ghosts for 6/8 masks. **Procedure**: at G3 run the pinned deterministic two-clock replay as part of `scripts/crosscheck/cdc-fifo-async.py`; **if** the mutant is killed by that replay (e.g. by injecting the upstream `prim_cdc_rand_delay` simulation branch), drop the “only the nondeterministic model kills it” differentiation and keep the artifact as an RTL-link/audit contribution. Do not hide this result.
- **F3** — *「アナログ収束時間 / MTBF を主張したり、`native_decide` / 新 axiom / 前提弱化で幽霊ポインタを潰したら不採用。」* **Hard reject.** Any analog/MTBF statement, `native_decide`, axiom outside `[propext, Classical.choice, Quot.sound]`, `sorry`/`admit`, or weakened `hamming ≤ 1` / stale premise kills the affected theorem. The audit must check the axiom printout and grep for forbidden constructs; a ghost pointer removed by strengthening hypotheses is not an accepted proof.

---

## 5. Source feasibility and shim (read-only probe)

Files located at the pinned commit: `hw/ip/prim/rtl/prim_fifo_async.sv` (SHA `0fde480a…`, 9876 B, HTTP 200), `hw/ip/prim/rtl/prim_fifo_sync.sv` (`2655befe…`, reused from #46), `hw/ip/prim/rtl/prim_util_pkg.sv` (`6c351089…`), `hw/ip/prim/rtl/prim_assert.sv` (`d717d5db…`) plus the five assertion `.svh` files and `prim_flop_macros.sv`. There is **no** `prim_flop_2sync.sv` RTL file at that commit: the design uses a technology-select wrapper whose generic implementation is `hw/ip/prim_generic/rtl/prim_generic_flop_2sync.sv` (SHA `46b68f95…`), which also contains a `SIMULATION`-only `prim_cdc_rand_delay` branch and instantiates `prim_flop`.

**Documented two-item shim** (probe bytes under `/tmp/opencode/cdc_async_probe/shim/`; Stage 3 must check in the exact bytes and re-verify the hashes):

1. `prim_flop_2sync.sv` → minimal two-flop synchronizer with the same `Width`/`ResetValue` interface, both flops clocked by `clk_i` with async active-low reset; **no** `SIMULATION` branch, no `prim_cdc_rand_delay`, no technology wrapper. SHA-256 `8b4b63687b7cf5190ddf01846f783dd959d734c7e92fa1059bc98ee8ab3704cd`.
2. `prim_util_pkg.sv` → the existing assignment-form `vbits` stub from #46 (`121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920`), read first. It is **unused** by `prim_fifo_async.sv` but kept so the file closure matches #46.
3. **No patch to `prim_fifo_async.sv`**: unlike `prim_fifo_sync`, its unpacked `storage [Depth]` elaborates in Yosys 0.71 to `$memrd`/`$memwr_v2` (2-bit address, 8-bit word), so no storage flattening is needed.
4. Parameters are pinned: `Depth=4, Width=8, OutputZeroIfEmpty=0, OutputZeroIfInvalid=0`; `PTR_WIDTH=3`; assertion macros are read but no special `-D` defines are used; `delete t:$scopeinfo` removes the generate-scope marker.
5. Both clocks remain independent; no clock-gating or timing shim. Upstream files are never modified on disk.

**Pipeline (exact probe)**: `read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv shim/prim_flop_2sync.sv upstream/prim_fifo_async.sv; chparam -set Depth 4 -set Width 8 -set OutputZeroIfEmpty 0 -set OutputZeroIfInvalid 0 prim_fifo_async; hierarchy -top prim_fifo_async; proc; opt_clean; flatten; delete t:$scopeinfo; opt_clean; write_json <out>`. Census: `$add` 4, `$adff` 9, `$and` 2, `$eq` 5, `$memrd` 1, `$memwr_v2` 1, `$mux` 17, `$not` 4, `$sub` 12, `$xor` 4. The nine `$adff` include four 3-bit synchronizer flops (two stages × two directions, `ARST_VALUE=000`) and the binary/Gray pointer registers.

**Coexistence**: the new JSON is Yosys 0.71-only; every pre-existing 0.33 JSON keeps its own SHA and check. The claim is about this **adapted netlist**, not byte-identical upstream compilation: unmodified upstream needs the `prim_flop_2sync` technology wrapper that Yosys 0.71 cannot close in this closure.

---

## 6. First lemma (exact parameters and shape)

Pinned: `Depth = 4`, `Width = 8`, `PTR_WIDTH = 3`, pointer range `[0,8)`, two sync stages, `Clock.writer`/`Clock.reader` interleaving. First lemma (names and statements frozen in `contract.json`):

```lean
theorem primFifoAsync_bin2gray_roundtrip (d : Fin 8) :
  primFifoAsync_gray2bin (primFifoAsync_bin2gray d) = d

theorem primFifoAsync_gray_hamming_le_one (d : Fin 8) :
  (primFifoAsync_bin2gray (d + 1) ^^^ primFifoAsync_bin2gray d).popcount = 1

theorem primFifoAsync_resolve_holds_old_or_new
    (g_old g_new mask : BitVec 3) (h : hamming g_old g_new ≤ 1) :
    resolve g_old g_new mask = g_old ∨ resolve g_old g_new mask = g_new
```

`resolve g_old g_new mask := (g_old &&& ~~~mask) ||| (g_new &&& mask)`; `hamming a b := (a ^^^ b).popcount`. The conversion functions are the closed forms of the netlist's `dec2gray`/`gray2dec` at `PTR_WIDTH=3`, linked to the frozen `SilicaMine.Protocol.CdcFifo.gray`/`grayDecode` by a `decide` lemma over 8 inputs (F1 demotion). `Fin 8` successor is modulo 8, matching the RTL wrap.

---

## 7. Non-claims and gate checklist

- No analog voltage convergence, MTBF, metastability probability, or physical two-flop timing; `resolve` is an explicit premise (Cummings digital abstraction), not a physical theorem.
- Not byte-identical upstream; only the two-item-shim adapted netlist and its pinned JSON are claimed. No synthesis, timing closure, X/Z semantics or SystemVerilog conformance.
- No ASIClib or pono code used/vendored; no claim that model checkers ignore CDC (ASIClib declares independent clocks) or liveness (Pono 2.0 supports it).
- No new mathematics: Gray arithmetic and abstract two-clock FIFO safety are already mined and reused additively; no edits to frozen files.
- No `native_decide`, custom axiom, `sorry`/`admit`, weakened premise; axioms must stay in `[propext, Classical.choice, Quot.sound]`.
- Paper 7 (`arXiv:2612.05355v1`) receives a v1.1-style text update only; **no new arXiv version or Zenodo release without explicit user approval**.

- [x] `mine_map.py check` → `SIMILAR_EXISTS`, not `ALREADY_MINED`/`IN_PROGRESS`.
- [x] Source files located at the pinned commit; Yosys 0.71 elaboration with documented shim; 59 cells, full reproducible JSON SHA recorded.
- [x] Prior art URL/API verified; classification `REFORMALIZATION + narrow NEW (integration artifact)`; ASIClib/Pono caveats recorded.
- [x] F1 partially fired (arithmetic demoted, semantic premise retained), F2 guard retained, F3 hard reject.
- [x] First lemma frozen with exact parameters; `contract.json` + `blueprint.md` created; one ledger row appended; Stage 3 to author skeleton, modules, JSON check-in and audit artifacts only after G1/G2.
