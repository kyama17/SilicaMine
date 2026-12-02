# Paper 7 --- From Verilog to Protocols

Self-contained IEEEtran conference paper (target: FMCAD tool track /
DATE-ICCAD artifact) on machine-checked RTL links, pointer arithmetic and exact
cycle costs.

## Summary

A protocol theorem is only as good as its link to the RTL.  This paper builds
the link for three blocks and attaches a cycle cost:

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
- a sampled-depth harness for the FIFO (`Spec/FifoDepthSchema.lean`,
  `Spec/FifoDepthLink.lean`): a hand theorem for `DEPTH = 2^k` and `decide`
  tables at `DEPTH in {2,3,4}`, with `DEPTH = 3` invariant-relative and
  `DEPTH = 8` out of `decide` reach;
- the same route for `rr_arbiter` at `N_REQ = 4` (`Spec/YosysArbiter.lean`):
  six bit-level cells (`$mod`, `$shift`, `$shiftx`, `$neg`, `$or`,
  `$logic_and`), a kernel-checked in-range lemma for the shift amount, an
  explicit two-state totalisation of the out-of-range `x` fill, a 1,024-case
  table and `genArb_step`;
- the quantitative layer: `axi_write_cost_eq` (cost `1 + skew`), the sharp WCET
  2, `axi_write_costRefines`, `axi_write_no_const_latency`, and the `CostRefines`
  relation.

## Counts and audit

The twelve modules own **186 theorems among 271 declarations**:

| Module | Theorems | Declarations |
| --- | ---: | ---: |
| `SilicaMine.Spec.Rtl` | 3 | 6 |
| `SilicaMine.Spec.RtlSkid` | 15 | 25 |
| `SilicaMine.Spec.RtlSyncFifo` | 37 | 53 |
| `SilicaMine.Spec.RtlArbiter` | 19 | 30 |
| `SilicaMine.Spec.YosysSkid` | 14 | 20 |
| `SilicaMine.Spec.YosysSkidParamLink` | 14 | 20 |
| `SilicaMine.Spec.YosysFifoParamLink` | 15 | 20 |
| `SilicaMine.Spec.YosysArbiter` | 13 | 21 |
| `SilicaMine.Spec.FifoDepthSchema` | 11 | 22 |
| `SilicaMine.Spec.FifoDepthLink` | 18 | 22 |
| `SilicaMine.Core.CostRefinement` | 2 | 3 |
| `SilicaMine.Spec.RtlCost` | 25 | 29 |
| **Total (12 modules)** | **186** | **271** |

The corpus is 746 theorems among 1216 declarations over 58 modules.

`lake build` and `scripts/verify.sh` exit 0, with no `sorry`, no `admit`, and no
custom axiom; the axiom audit stays within
`[propext, Classical.choice, Quot.sound]`.  The G4 audit covers 8 tasks and
kills 37/37 mutants:

| Task | Vacuity | Mutants | Reviewer-authored | Cross-check |
| --- | --- | ---: | ---: | --- |
| `rtl-skid-link` | 1.91 s | 3/3 | 0 | --- |
| `sync-fifo-rtl` | 2.43 s | 5/5 | 2 | 344333 checks |
| `rtl-arbiter` | 2.14 s | 3/3 | 0 | 3576 checks |
| `yosys-translator` | 1.53 s | 5/5 | 2 | 543 checks |
| `yosys-param` | 1.79 s | 5/5 | 2 | 9823 checks |
| `yosys-fifo-param` | 12.66 s | 5/5 | 2 | 967 checks |
| `fifo-depth-harness` | 2.45 s | 6/6 | 2 | 52997 checks |
| `rtl-cost` | 385.3 s | 5/5 | 2 | 733 checks |

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py rtl-link
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed theorem and module counts
(186 theorems, 12 modules) match the index.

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

- Two of the three links rest on a manual SystemVerilog-to-Lean transcription;
  co-simulation and the Python cross-checks are evidence, not proof.
- The generated links trust Yosys 0.33, the JSON serialisation, the name map
  and the emitter's refusal rules.  The width-symbolic lift is proved for every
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
