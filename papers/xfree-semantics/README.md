# Paper 8 --- Two-State from Four-State

Self-contained IEEEtran conference paper (target: CPP / CAV) on the scoped
four-state to two-state refinement of the one-bit skid-buffer RTL model, with
an X-optimism necessity witness, a width-generalised stateful detector, and
cell-level X-shadows with write-before-read recovery on pinned Yosys netlist
images.

**alphaXiv preprints:**

- [From Verilog to Protocols](https://www.alphaxiv.org/abs/2612.machine-checked-rtl-cycle-costs) — RTL links (Paper 7).
- [Four-State RTL Scoped Refinement and X-Optimism](https://www.alphaxiv.org/abs/2612.four-state-rtl-scoped-refinement-x-optimism) — four-state/X semantics (this paper, Paper 8).
- [Lean Hardware Verification Adversarial Audit](https://www.alphaxiv.org/abs/2612.lean-hardware-verification-adversarial-audit) — methodology and audit (Paper 4).

## Summary

RTL simulation is four-state (`0`/`1`/`X`/`Z`); RTL proofs are usually
two-state.  The paper closes the gap between the two for a single block:

- the LRM one-bit value tables with X-masking (`0 & X = 0`, `1 | X = 1`,
  `1 & X = X`, `0 | X = X`) and the expression-level `?:` merge
  (`mux4 X 1 1 = 1`, `mux4 X 1 0 = X`);
- the abstraction `alpha : FourState -> Option Bool` and a masking-aware
  `Option Bool` two-state semantics;
- the unconditional expression homomorphism `alpha_eval4`,
  `alpha (eval4 e rho) = eval2 e (alpha . rho)`;
- the scoped `XFree` / `xfreeInput` predicate over sampled controls,
  `valid = 1` registers, and the observed output, with the one-step lemma
  `rtlSkid_xfree_step` and the trace theorem `rtlSkid_xfree_trace`;
- the necessity witness `rtlSkid_xfree_necessary`: with `inData = X` under
  `inValid = 1`, the four-state observation at `t = 1` is `none`, while the
  two collapses `X -> 0` and `X -> 1` emit `some false` and `some true`;
- a stateful detector that carries `X` across cycles, marks a
  reset-uninitialized boundary, and conservatively reports a control-mux
  verdict, plus a point-wise lift to a positive word width `W` with a
  component-indexed hold and an aggregate taint count bounded by `W`
  (`xHold_step_width`, `xSticky_until_clear_width`,
  `xTaintCountW_le_width`);
- four additive cell-level X-shadow/recovery modules over checked-in Yosys
  netlist images (classification: REFORMALIZATION / artifact-library
  extension):
  - `YosysNetlistXShadow` (issue #70): the two 32-cell Yosys 0.33
    `skid_buffer` images (`skid_dw1.json`, SHA-256
    `71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d`;
    `skid_w2.json`, SHA-256
    `7d871c15c276c08f297b3f8705c4a948a6fee5fd020bfe1094994d86c568829a`).
    In the checked-in JSON netlists the 1-bit `main_valid_q` is
    `$procdff$58` in both images; `$procdff$59` is the 1-bit `skid_valid_q`,
    and `$procdff$60`/`$procdff$61` are the data registers
    `main_data_q`/`skid_data_q` (1 bit wide at W=1, 2 bits wide at W=2).
    An X held in the named DW1 main-valid `$adff` cell (`$procdff$58`)
    persists across one deasserted-reset shadow step with conservative
    `.top` verdict (`netlistXShadow_adff_hold`); at W=2 a control mux select X
    with differing branches taints both data lanes (`xTaintCountW = 2`,
    `xControlFanoutW_w2`), while a single data-bit X taints one lane (`= 1`,
    `xControlFanoutW_w2_data_single`).  The W=2 record field
    `netlistPinW2.mainValidCell` names `$procdff$58` (W=2 `main_valid_q`);
    erratum #137 (Option A1) corrected it from `$procdff$60` (the 2-bit
    `main_data_q[1:0]`) and synced the associated contract, vacuity and
    cross-check metadata, without changing theorem names, statements or
    proofs.  The DW1 headline uses `$procdff$58`, and the W=2 fan-out
    theorems are abstract over the W=2 shadow state/input.
  - `PrimFifoXShadow` (issue #115): the 49-cell Yosys 0.71 `prim_fifo_sync`
    image (Depth=2, Width=8; `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`,
    SHA-256 `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`).
    Its three active-low `$adff` cells reset to ARST values `00`/`00`/`1`
    while the 16-bit reset-less `$dff` storage cell `$procdff$143` preserves X
    (`primFifoXShadow_reset_keeps_storage_x`); the full deasserted step has
    unknown-`under_rst` taint, no-push hold and push lane-0 write leaves, an
    explicit all-X unknown-reset branch, and known-state compatibility with
    `Gen.PrimFifoD2.step`.
  - `PrimFifoXBridge` (issue #146): write-before-read recovery and X-aware
    bridge on the same 49-cell `prim_fifo_sync` image (`Depth=2, Width=8`,
    `OutputZeroIfEmpty=1`, `Secure=0`; JSON SHA-256
    `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`).
    Starting from an arbitrary shadow state `s0` (all storage `.x` allowed),
    under the clean protocol (cycle-0 reset `.zero` and all reset ports
    `.zero`/`.one`), every output at `t >= 1` is known and its decode agrees
    with `Gen.PrimFifoD2.out (primFifoXShadowToGState ...)`.
    `OutputZeroIfEmpty=1` masks empty/reset uninitialized storage `.x` to
    known `.zero`; the write-before-read invariant keeps occupied lanes known
    while unoccupied initially-`.x` lanes may stay `.x` (no full-state
    knownness).  An unknown reset `.x` at cycle 0 gives observer value 1 at
    cycle 1 (`primFifoXBridge_unknown_reset_obs_failure`).  No new pin, shim,
    parser, emitter or JSON rerun is added: it reuses the documented #46 shim
    with `clr_i=0`, and mid-stream reset projection remains the #46 caveat.
  - `PrimArbiterPpcXShadow` (issue #116): the 18-cell Yosys 0.71 adapted
    OpenTitan `prim_arbiter_ppc` image (N=4, EnDataPort=0;
    `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json`,
    SHA-256 `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`).
    Its sole 4-bit mask `$adff` `$procdff$71` clears on asserted reset to the
    pinned ARST value `0000`, takes an explicit conservative all-X branch for
    `.x`/`.z` reset, has exact accept/backpressure/idle branch formulas and a
    backpressure counterexample (`mask=[0,X,0,0]`, `req=[1,0,0,0]`,
    `ready=.zero` -> all-one next mask), has grant fan-out companions, and
    known-state compatibility with `Gen.PrimArbiterPpcN4.step`, `maskNext` and
    `out`.

## Counts and audit

The module `SilicaMine.Spec.XFreeRefinement` owns **9 public theorems among 37
declarations**; `SilicaMine.Spec.XOptimismCheck` owns **23 among 49**,
`SilicaMine.Spec.StatefulXDetector` owns **10 among 16**, and
`SilicaMine.Spec.StatefulXDetectorWidth` owns **10 among 15**.
`SilicaMine.Spec.YosysNetlistXShadow` owns **5 public theorems, 5 helper lemmas
and 22 declarations**; `SilicaMine.Spec.PrimFifoXShadow` owns **10 public
theorems, 38 helper lemmas and 70 declarations**;
`SilicaMine.Spec.PrimArbiterPpcXShadow` owns **14 public theorems, 22 helper
lemmas and 67 declarations**; `SilicaMine.Spec.PrimFifoXBridge` owns **6
public theorems, 51 helper lemmas and 73 declarations** (14 definitions and 2
structures).  This paper owns **8 modules, 87 public theorems (203
theorem/lemma entries) and 349 declarations**; the corpus is **1365 theorems
(1160 `theorem` and 205 `lemma`) among 2220 declarations over 105 modules and
92 registry targets**.

`lake build` and `scripts/verify.sh` exit 0, with no `sorry`, no `admit`, and
no custom axiom.  The axiom audit prints `[propext]` for `alpha_eval4`,
`rtlSkidAbs4_init`, and `rtlSkid_xfree_step`, and `[propext, Quot.sound]` for
`rtlSkid_xfree_trace` and `rtlSkid_xfree_necessary`.  No proof uses
`bv_decide`, `native_decide`, or an external solver.  The axiom prints for the
seven issue #67 width theorems are listed in `scripts/check_axioms.lean`; its
G4 audit compiles a vacuity witness, kills 3/3 mutants, and passes the
standard-library cross-check (37 checks).

The G4 audit compiles the vacuity witness (1.19 s) and kills 5/5 mutants:

| Mutant | Author | Result |
| --- | --- | --- |
| `mutant_alpha_x_false` | implementer | killed (1.09 s) |
| `mutant_abs4_ignores_data` | implementer | killed (1.17 s) |
| `mutant_init4_valid_x` | implementer | killed (1.08 s) |
| `indep_alpha_no_z` | reviewer | killed (1.15 s) |
| `indep_xfree_inputs_only` | reviewer | killed (1.17 s) |

There is no cross-check script: the content is a semantics relation, not a
numeric computation.

The four pinned-netlist modules have separate G4 audits (latest logged G4
records; vacuity wall time, killed mutants with reviewer-authored independent
mutants in parentheses, and exact-arithmetic cross-check assertions):

| Module | JSON image | Public theorems | Vacuity | Mutants | Cross-check |
| --- | --- | ---: | ---: | ---: | ---: |
| `YosysNetlistXShadow` | `skid_dw1.json` / `skid_w2.json` | 5 | 2.91 s | 4/4 (1/1) | 63 checks |
| `PrimFifoXShadow` | `prim_fifo_d2_w8.json` | 10 | 2.66 s | 6/6 (2/2) | 64 checks |
| `PrimFifoXBridge` | `prim_fifo_d2_w8.json` | 6 | 3.58 s | 8/8 (2/2) | 74 checks |
| `PrimArbiterPpcXShadow` | `prim_arbiter_ppc_n4_edp0.json` | 14 | 163.18 s | 6/6 (1/1) | 55 checks |
| **Total** | **4 pinned modules** | **35** | **--** | **24/24 (6/6)** | **256 checks** |

All four vacuity files compile concrete instances (named-cell X hold, W=2
control-vs-data fan-out, W=0 refusal pin; reset-preserved storage X, known and
unknown reset; all-X storage with a known push, empty/reset
`OutputZeroIfEmpty` masking while storage stays X, an unoccupied lane staying
X beside a known valid lane, and the unknown-reset observer at t=1; mask reset
clear, backpressure counterexample, grant fan-out).  All 24 mutants are killed,
and the four Python-standard-library cross-checks
(`scripts/crosscheck/{yosys-netlist-xshadow,prim-fifo-d2-xshadow,prim-fifo-xbridge,prim-arbiter-ppc-xshadow}.py`)
verify pinned JSON SHA-256 and cell census, re-implement the exact four-state
tables and shadow transitions, run sabotage variants, and check exhaustive
known-state compatibility (including the 262,144-assignment combinational cone
for the arbiter mask).  Evidence paths are
`research/tasks/{yosys-netlist-xshadow,prim-fifo-d2-xshadow,prim-fifo-xbridge,prim-arbiter-ppc-xshadow}/`
(contract, blueprint, G0 note, vacuity witness and mutants) and
`research/logs/proof_log.jsonl`.  All audited axioms are inside
`[propext, Classical.choice, Quot.sound]`; erratum #137 corrected only the
pinned metadata and cross-check, with theorem names, statements and proofs
unchanged.

## Section-to-module table

| Section | Module | Public theorems | Helper lemmas | Declarations |
| --- | --- | ---: | ---: | ---: |
| II (semantics) | `Spec/XFreeRefinement.lean` | 9 | 0 | 37 |
| II (checker) | `Spec/XOptimismCheck.lean` | 23 | 0 | 49 |
| II (stateful detector) | `Spec/StatefulXDetector.lean` | 10 | 0 | 16 |
| II (width lift) | `Spec/StatefulXDetectorWidth.lean` | 10 | 0 | 15 |
| Pinned netlist (skid) | `Spec/YosysNetlistXShadow.lean` | 5 | 5 | 22 |
| Pinned netlist (FIFO) | `Spec/PrimFifoXShadow.lean` | 10 | 38 | 70 |
| Pinned netlist (FIFO recovery) | `Spec/PrimFifoXBridge.lean` | 6 | 51 | 73 |
| Pinned netlist (arbiter) | `Spec/PrimArbiterPpcXShadow.lean` | 14 | 22 | 67 |
| **Total** | **8 modules** | **87** | **116** | **349** |

The modules import the frozen `Spec/RtlSkid.lean` and
`Protocol/SkidBuffer.lean`; those modules belong to paper 3 and are not counted
here.

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py xfree-semantics
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed per-module theorem counts
(9 + 23 + 10 + 10 + 5 + 10 + 14 + 6 = 87) match the index.

## Build

TeX Live is not installed in the artifact environment, so the PDF is built in
CI or on a workstation with a full TeX distribution.

```bash
cd papers/xfree-semantics
make                # latexmk: pdflatex + bibtex + reruns
make quick          # one pdflatex pass (syntax check)
make clean          # remove auxiliary files
make distclean      # remove auxiliary files and main.pdf
```

The paper needs only standard packages: `IEEEtran`, `amsmath`, `amssymb`,
`amsthm`, `graphicx`, `booktabs`, `array`, `url`, `xcolor`, `listings`.  No
shell escape, TikZ, or external figure is required.

## Scope / non-claims

- The model is a shallow one-bit subset of one block, not an
  IEEE-conformant Verilog semantics.
- `Z` means only "undriven"; there is no tri-state resolution, parser,
  vector word, memory, or part-select.
- No synthesis, timing, glitch, or metastability claim.
- The table sends `and4 Z 1` to `Z` where the LRM would give `X`; the case is
  recorded and no theorem depends on it.
- The equivalence between `xfreeInput` and `to2` being defined is not proved.
- The witness shows that the two natural total collapses disagree; it is not a
  universal impossibility theorem.
- The value tables and `alpha_eval4` are finite table checks, not mathematical
  novelty.
- The width extension is point-wise plus an aggregate count: no full Verilog X
  semantics (`Z` strength, tri-state resolution, gate or transport delays), no
  synthesis or timing claim, and no Yosys/pono dependency.
- The pinned-netlist modules are fixed-instance cell-level four-state shadows
  (and write-before-read recovery) of four checked-in Yosys 0.33/0.71 JSON
  images over three designs (two 32-cell `skid_buffer` images, one 49-cell
  `prim_fifo_sync` image shared by the shadow and recovery modules, and one
  18-cell `prim_arbiter_ppc` image): no new pin, no Yosys re-run, no parser or
  emitter, no full Verilog X/Z/multiple-driver/delay/event semantics, no
  synthesis/timing/X-optimism-removal claim, no physical fault or security
  claim, no symbolic width/N claim and no mathematical novelty beyond the
  artifact-library extension (`REFORMALIZATION`).  The recovery module reuses
  the documented #46 shim with `clr_i=0`; its projection covers only the
  reset-deasserted trajectory after cycle-0 reset (mid-stream reset with an
  active write is the #46 caveat, outside scope).  Axilicon (`2612.18767`) is
  two-state/free-input prior art for fixed netlist instances, not a persistent
  four-state cell-level shadow; the pinned-netlist results are distinct.
- The 52-theorem baseline of this paper (four modules: 9 + 23 + 10 + 10) is
  unchanged and alphaXiv v1 stays as published.  The archived `artifact-v1.7`
  snapshot (DOI `10.5281/zenodo.25613983`) covers the previous local update
  (seven modules and 81 public theorems, including the width detector and three
  pinned-netlist X-shadow modules); the `PrimFifoXBridge` recovery module
  (#146) is subsequent local development not covered by that snapshot.  No new
  arXiv or alphaXiv version is made without explicit user approval.
- Counts and timings are read from `research/memory/lemma_index.json` and
  `research/logs/proof_log.jsonl`; the full build was not re-run in the
  environment where the manuscript was prepared.
