# Paper 7 --- From Verilog to Protocols

Self-contained IEEEtran conference paper (target: FMCAD tool track /
DATE-ICCAD artifact) on machine-checked RTL links, pointer arithmetic and exact
cycle costs.

**alphaXiv preprints:**

- [From Verilog to Protocols](https://www.alphaxiv.org/abs/2612.machine-checked-rtl-cycle-costs) — RTL links (this paper, Paper 7).
- [Four-State RTL Scoped Refinement and X-Optimism](https://www.alphaxiv.org/abs/2612.four-state-rtl-scoped-refinement-x-optimism) — four-state/X semantics (Paper 8).
- [Lean Hardware Verification Adversarial Audit](https://www.alphaxiv.org/abs/2612.lean-hardware-verification-adversarial-audit) — methodology and audit (Paper 4).

## Summary

A protocol theorem is only as good as its link to the RTL.  This paper builds
the links for six reference blocks and attaches a cycle cost:

- the reusable Mealy-with-invariant template `Rtl` (`run`, `obs`, `inv`, the
  temporal induction `Rtl.inv_holds`), with a reachability invariant that the
  FIFO needs and the skid buffer does not;
- the skid-buffer link: `rtlSkid_one_step`, `rtlSkid_trace`, and the transferred
  invariant, output, stability, data-integrity and occupancy theorems;
- the synchronous-FIFO link: the comparison wrap `ptr == DEPTH-1` versus
  `% 2^PTR_W`, the width lemmas `rtlFifo_ptrW_spec` / `rtlFifo_countW_spec`,
  the four-clause invariant, `rtlFifo_one_step` and `rtlFifo_trace`;
- the generated Yosys model at `DATA_W = 1`: 32 cells, the combinational and
  register cell set, refusal modes, `--check`,
  `yosysSkid_step/reset/init/out/run/trace`, axioms `[propext, Quot.sound]`;
- the width-symbolic lift: a checked-in family of six Yosys netlists
  (`DATA_W in {1,2,3,5,8,32}`), a fitted and refusable width law (constant `c`
  or `k*DATA_W`, whole-word data connections, no payload arithmetic,
  `DATA_W = 0` refused), one emitted template at `{W : Nat}`, and
  `yosysSkidParam_step/reset/init/out/run/trace` for every `W`;
- the same lift for `sync_fifo` at fixed `DEPTH = 2`: `$dff` memory words folded
  into one array field under a checked write pattern, a 2-bit counter,
  multi-bit control, an exhaustive `x` default, and
  `yosysFifoParam_step/reset/init/out/run/trace` for every `W` with **no
  invariant hypothesis** on the step (`Spec/YosysFifoParamLink.lean`);
- an external permissive block: OpenTitan's `prim_fifo_sync` at `Depth = 2`,
  `Width = 8` (`Spec/YosysPrimFifo.lean`), pinned at commit
  `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (Apache-2.0), adapted by a
  checked-in six-item shim (a `vbits`-only package stub, flat storage,
  `clr_i = 0`, `Secure = 0`, `NeverClears = 0`), elaborated by Yosys
  0.71+164 into a 49-cell image with SHA-256 `7be1fd1f...`, and linked to
  `Protocol.SyncFifo` at `N = 1` by a 48-case invariant-relative table with
  symbolic memory;
- a Secure=1 secure-counter extension of that OpenTitan FIFO
  (`Spec/PrimFifoSecure.lean`): an adapted 140-cell Yosys 0.71+164 JSON image
  (SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`,
  `Depth = 2`, `Width = 8`, `Pass = 0`, `OutputZeroIfEmpty = 1`, `Secure = 1`,
  `NeverClears = 0`) with seven `$adff` cells (primary/secondary 2-bit counters
  for each pointer, two error registers, `under_rst`) and one 16-bit reset-less
  `$dff` storage; added upstream `prim_count.sv` / `prim_count_pkg.sv` /
  `prim_generic_flop.sv` plus representation-only shims (`prim_count_pkg`
  enum-to-localparam map, `prim_flop` rename, `prim_count` header/parameter/
  packed-array flattening, reused `vbits` stub); hand model `SecureFifoState`,
  `secureFifoErr`, `secureFifoSumInv`, `secureFifoReachableInv`,
  `secureNextCount`, `secureFifoStep` (`clr_i = 0`), `secureFifoToGState`;
  pin binding `primFifoSecure_pin_binding`, error-free preservation
  `secureFifo_err_zero_of_reachable`, one-step projection
  `secureFifo_one_step_projection`, and headline `secureFifo_secure_bridge`
  (4 public theorems, 5 helper lemmas, 7 defs, 2 structures = 18 declarations);
- a sampled-depth harness for the FIFO (`Spec/FifoDepthSchema.lean`,
  `Spec/FifoDepthLink.lean`): a hand theorem for `DEPTH = 2^k` and `decide`
  tables at `DEPTH in {2,3,4}`, with `DEPTH = 3` invariant-relative and
  `DEPTH = 8` out of `decide` reach;
- the same route for `rr_arbiter` at `N_REQ = 4` (`Spec/YosysArbiter.lean`):
  six bit-level cells (`$mod`, `$shift`, `$shiftx`, `$neg`, `$or`,
  `$logic_and`), a kernel-checked in-range lemma for the shift amount, an
  explicit two-state totalisation of the out-of-range `x` fill, a 1,024-case
  table and `genArb_step`;
- a generic `forall N` kernel API (`Spec/PpcArbiterGeneric.lean`): the frozen
  `ppcMaskTop_step` invariant, the disjunctive `ppcRank_step`, bounded response
  and the abstract liveness transfer, with observable-level N=4/N=8 bridges;
- the quantitative layer: `axi_write_cost_eq` (cost `1 + skew`), the sharp WCET
  2, `axi_write_costRefines`, `axi_write_no_const_latency`, and the `CostRefines`
  relation.

## Counts and audit

The thirty-four modules own **273 theorems among 541 declarations**:

| Module | Theorems | Declarations |
| --- | ---: | ---: |
| `SilicaMine.Spec.Rtl` | 3 | 6 |
| `SilicaMine.Spec.RtlSkid` | 15 | 25 |
| `SilicaMine.Spec.RtlSyncFifo` | 37 | 53 |
| `SilicaMine.Spec.RtlArbiter` | 19 | 30 |
| `SilicaMine.Spec.RtlCost` | 25 | 29 |
| `SilicaMine.Core.CostRefinement` | 2 | 3 |
| `SilicaMine.Spec.YosysSkid` | 14 | 20 |
| `SilicaMine.Spec.YosysSkidParamLink` | 14 | 20 |
| `SilicaMine.Spec.YosysFifoParamLink` | 15 | 20 |
| `SilicaMine.Spec.YosysPrimFifo` | 20 | 26 |
| `SilicaMine.Spec.YosysArbiter` | 13 | 21 |
| `SilicaMine.Spec.YosysPrimArbiterPpc` | 7 | 13 |
| `SilicaMine.Core.ModelReduce` | 0 | 4 |
| `SilicaMine.Spec.Gen.PrimArbiterPpcN4Edp1Dw8` | 0 | 10 |
| `SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0` | 0 | 10 |
| `SilicaMine.Spec.YosysPrimArbiterPpcEdp1Link` | 7 | 13 |
| `SilicaMine.Spec.YosysPrimArbiterPpcN8Base` | 2 | 8 |
| `SilicaMine.Spec.YosysPrimArbiterPpcN8Helpers` | 2 | 3 |
| `SilicaMine.Spec.YosysPrimArbiterPpcN8MaskLink` | 1 | 1 |
| `SilicaMine.Spec.YosysPrimArbiterPpcN8GntLink` | 1 | 1 |
| `SilicaMine.Spec.YosysPrimArbiterPpcN8IdxGntLink` | 1 | 1 |
| `SilicaMine.Spec.YosysPrimArbiterPpcN8BackpressureLink` | 1 | 1 |
| `SilicaMine.Spec.YosysPrimArbiterPpcLarge` | 0 | 0 |
| `SilicaMine.Spec.ArbiterLiveness` | 7 | 13 |
| `SilicaMine.Spec.ArbiterLivenessLarge` | 12 | 19 |
| `SilicaMine.Spec.ArbiterLivenessAbstract` | 3 | 3 |
| `SilicaMine.Spec.PpcArbiterGeneric` | 4 | 76 |
| `SilicaMine.Spec.FifoDepthLink` | 18 | 22 |
| `SilicaMine.Spec.FifoDepthSchema` | 11 | 22 |
| `SilicaMine.Spec.PrimFifoObservables` | 3 | 5 |
| `SilicaMine.Spec.Gen.PrimFifoAsyncD4W8` | 0 | 11 |
| `SilicaMine.Spec.PrimFifoAsyncModel` | 2 | 23 |
| `SilicaMine.Spec.CdcFifoAsync` | 10 | 11 |
| `SilicaMine.Spec.PrimFifoSecure` | 4 | 18 |
| **Total (34 modules)** | **273** | **541** |

The corpus is 1365 theorems among 2220 declarations over 105 modules
(the extra modules include generated `Spec/Gen/` images, which own no paper
slice; the paper's own 273/541 counts the 34 registry modules).

`lake build` and `scripts/verify.sh` exit 0, with no `sorry`, no `admit`, and no
custom axiom; the axiom audit stays within
`[propext, Classical.choice, Quot.sound]`.  The G4 audit covers 15 tasks and
kills 72/72 mutants (23 reviewer-authored):

| Task | Vacuity | Mutants | Reviewer-authored | Cross-check |
| --- | --- | ---: | ---: | --- |
| `rtl-skid-link` | 1.91 s | 3/3 | 0 | --- |
| `sync-fifo-rtl` | 2.43 s | 5/5 | 2 | 344333 checks |
| `rtl-arbiter` | 2.14 s | 5/5 | 2 | 3576 checks |
| `yosys-translator` | 1.53 s | 5/5 | 2 | 543 checks |
| `yosys-param` | 1.79 s | 5/5 | 2 | 9823 checks |
| `yosys-fifo-param` | 12.66 s | 5/5 | 2 | 967 checks |
| `fifo-depth-harness` | 2.45 s | 6/6 | 2 | 52997 checks |
| `rtl-cost` | 385.3 s | 5/5 | 2 | 733 checks |
| `opentitan-fifo` | 96.7 s | 5/5 | 2 | 3884 checks |
| `curiosity-blindspot` | 103.8 s | 4/4 | 1 | 55 checks |
| `prim-arbiter-curiosity` | 129.1 s | 5/5 | 2 | 740 checks |
| `cdc-fifo-async` | 10.4 s | 4/4 | 1 | 605 checks |
| `model-reduce-bench` | 152.8 s | 3/3 | 0 | 62736 checks |
| `arbiter-liveness` | 65.9 s | 4/4 | 1 | 37562 checks |
| `prim-fifo-secure` | 3.13 s | 8/8 | 2 | 92 checks |

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py rtl-link
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed theorem and module counts
(273 theorems, 34 modules) match the index.

## Build

TeX Live is not installed in the artifact environment, so the PDF is built in
CI or on a workstation with a full TeX distribution.

```bash
cd papers/rtl-link
make                # latexmk: pdflatex + bibtex + reruns
make quick          # one pdflatex pass (syntax check)
make clean          # remove auxiliary files
make distclean      # remove auxiliary files and main.pdf
```

The paper needs only standard packages: `IEEEtran`, `amsmath`, `amssymb`,
`amsthm`, `graphicx`, `booktabs`, `array`, `url`, `xcolor`, `listings`.  No
shell escape, TikZ, or external figure is required.

## Scope / non-claims

- Three of the eleven base links rest on a manual SystemVerilog-to-Lean
  transcription; co-simulation and the Python cross-checks are evidence, not
  proof.  The external OpenTitan Secure=0 link is about the *adapted* netlist
  (checked-in patch plus `vbits` shim), not a byte-identical upstream compile,
  and `Pass = 1`, `Secure = 1` in that 49-cell link, `NeverClears = 1`,
  `clr_i = 1`, symbolic depth or width, the first `under_rst` cycle and the raw
  `full_o`/`depth_o`/`err_o` outputs are out of scope.
- The Secure=1 extension is about one *adapted* 140-cell image
  (`Depth = 2`, `Width = 8`, `Pass = 0`, `OutputZeroIfEmpty = 1`, `Secure = 1`,
  `NeverClears = 0`), not a byte-identical upstream compile; Yosys 0.71+164, its
  JSON serialisation and the documented representation-only shims
  (`prim_count_pkg`, `prim_flop`, `prim_count`, reused `prim_util_pkg`) are
  trusted base audited by the independent exact-netlist crosscheck
  `scripts/crosscheck/prim-fifo-secure.py` (92 checks, including 140-cell
  census/register pins, shim scope, evaluator-vs-hand-model/`Gen.PrimFifoD2`,
  500+ step invariant, sabotage variants).  Its hand model is a Lean
  transcription whose fidelity is checked by that crosscheck, not a kernel
  proof of Verilog semantics.  `clr_i = 0` is fixed, the projection is scoped
  to the reset-deasserted trajectory after a cycle-0 reset, and the mid-stream
  reset storage-write caveat is outside scope.  No physical fault-injection
  completeness or security guarantee is claimed (`err_o = 0` is fault-free
  redundant-counter consistency); no general Secure=1 behavior, full
  Verilog/SystemVerilog semantics, X/four-state extension, synthesis/timing,
  mathematical novelty, or new publication/metadata is claimed.
- The generated links trust Yosys 0.33 (and, for the external block, Yosys
  0.71+164), the JSON serialisation, the name map and the emitter's refusal
  rules.  The width-symbolic lift is proved for every
  `W : Nat`, but the width law is fitted on six checked-in instances and the
  uniformity of Yosys' elaboration outside that family is a hypothesis, not a
  theorem; `DATA_W = 0` is refused and outside the fidelity claim.
- Every link is a shallow one-clock, two-state model with reset deasserted; no
  X/Z, delays, hierarchy, multiple clocks or reset sequence.
- No synthesis, placement, timing closure, glitch or metastability claim.
- The FIFO width lemmas are arithmetic bounds, not a `$clog2` semantics.
- The write cost is proved about the Lean transition system; the impossibility
  is scoped to the pointwise B-valid observation and the cycle-local
  specification.
- Counts and timings are read from `research/memory/lemma_index.json` and
  `research/logs/proof_log.jsonl`; the full build was not re-run in the
  environment where the manuscript was prepared.
- AssertALL (arXiv:2612.32439, DVCon U.S. 2027) is prior art for LLM-written
  Lean specification/model/refinement proofs, generated per-clock SVA suites
  checked by a commercial model checker, a Lean bridge theorem composing those
  model-checking obligations into a block-level guarantee, and
  mutation/formal-core sign-off metrics. It does not link the RTL itself into
  Lean (it trusts a signal map, a validated generator on 6,000 vectors, a model
  checker and assumed inputs), and it has no reusable parametric protocol
  library, width-symbolic lift, pinned external RTL shims, cycle cost/WCET,
  four-state X observation or mutation-to-new-kernel-theorem loop. Those remain
  the boundaries of this paper; see Related Work and Limitations in main.tex.
