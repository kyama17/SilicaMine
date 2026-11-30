# SilicaMine papers (four manuscripts, a meta paper, two shorts, and one planned)

The unified manuscript under [`../paper/`](../paper/) is kept as an archive of
the pre-split draft.  The submission candidates live here, one directory per
paper, each with its own `main.tex`, `references.bib`, `Makefile`, and
`README.md`.

| # | Directory | Target venue | Core claim | Theorems |
| :-: | --- | --- | --- | :-: |
| 1 | [`mxfp8-accelerator/`](mxfp8-accelerator/) | DAC / ICCAD | Quantitative error theory for low-precision accelerator datapaths: INT4/INT8, FP8 E4M3, MXFP8 block scales, E8M0 policy cost, systolic chain, saturating accumulator, saturated reduction trees, stochastic rounding | 142 |
| 2 | [`approx-refinement/`](approx-refinement/) | CPP / FMCAD / ITP | A compositional error-indexed refinement calculus over sequential circuits, a latency-indexed extension for registered pipelines, a deadline-indexed anytime extension with a certified early exit, a deadline-indexed stochastic-rounding mean-error contract, plus the `bv_decide`/induction verification bridge for parameterized arithmetic, the sharp $\ell^\infty\to\ell^1$ sensitivity of softmax with an MXFP8 interface, and the W-bit truncated-divider feasible region | 154 |
| 3 | [`protocol-library/`](protocol-library/) | FMCAD / CAV (tool) | A Lean 4 library of arbitrary-width, unbounded-cycle handshake and bus protocols (valid/ready, skid buffer, FIFO, two-clock CDC FIFO, ONFI 6.0 timing contract, round-robin arbiter, AXI4-Lite, TileLink-UL) plus the RTL refinement links, including a kernel-checked link from a generated Yosys-JSON model | 276 |
| 4 | [`agent-audit/`](agent-audit/) | CAV / NeurIPS D&B | SilicaMine v2: role separation, gates G0--G5, lemma memory, and adversarial audit (vacuity + mutation adequacy) for LLM-assisted Lean 4 hardware verification | --- |
| 5 | [`mx-scale-gap/`](mx-scale-gap/) | DAC / ICCAD (short) | The E8M0 step bound is not an error bound: a verified unbounded step-vs-error family, a 240k-block evaluation, and design guidance for MX scale selection | 10 (reused) |
| 6 | [`sat-tree/`](sat-tree/) | DAC / ICCAD (short) | Saturate once: a verified optimality theorem for a single final clamp over distributed saturation in reduction trees, a strict counterexample, and an 80k-evaluation of tree shapes | 9 (reused) |
| 8 | [`xfree-semantics/`](xfree-semantics/) | CPP / CAV | A scoped four-state to two-state refinement for a one-bit skid buffer: LRM X-masking, an unconditional expression homomorphism, a trace theorem under an X-free predicate, and an X-optimism necessity witness | 9 |

**Papers 5 and 6 are companion shorts.** They reuse `Approx/MXScale.lean` +
`Approx/MXScaleGap.lean` and `Approx/SatTree.lean` respectively; the registry
assigns those modules to paper 1, so the companions own no separate target
slice and their 10 + 9 theorems are already counted in paper 1's 133.

The theorem counts partition the whole corpus: `142 + 154 + 276 + 9 = 581`, the
number of theorems in [`research/memory/lemma_index.json`](../research/memory/lemma_index.json)
(951 declarations over 43 Lean modules).  Paper 4 is the meta-paper and owns
no module of its own; it reports on the same artifact.

## Roadmap: paper 7

One split is decided but not yet materialised.  Until it exists, the modules
below stay with paper 3 so that the counts keep partitioning the corpus.

| # | Planned directory | Slice | Trigger |
| :-: | --- | --- | --- |
| 7 | `rtl-link/` | `Spec.Rtl`, `Spec.RtlSkid`, `Spec.RtlSyncFifo`, `Spec.YosysSkid`, `Spec.RtlCost`, `Core.CostRefinement`, `Spec.OnfiTiming`: the Verilog→Lean link, the reachability-invariant template, the generated Yosys-JSON model, pointer/width arithmetic, the exact AXI4-Lite write cost, and the transcription TCB | M3.5 (`SV → Yosys JSON → Lean`, issue #23) landed as `Spec.YosysSkid` and stays with paper 3 until this split; V1-a (hierarchy) or an RTL section over five pages also triggers it |

Paper 8 (`xfree-semantics/`) was created when #14 merged; its module, target,
`EXPECTED` entry, manuscript, and dashboard entry moved in one commit.

Venues: paper 7 is a tool/artifact paper (FMCAD tool track, DATE/ICCAD
artifact); paper 8 is a semantics paper (CPP/CAV).  Keeping them apart avoids
asking one reviewer to accept a TCB story and a metatheory result at once.

**Fold-in or new paper?**  Decide per result, and record the decision here:

1. Fold in when the result answers the same question as an existing paper and
   shares its audience (e.g. the softmax sensitivity is an application of the
   refinement calculus, so it belongs to paper 2).
2. Split when either the audience differs (tool/artifact vs metatheory), or the
   result carries its own headline claim that would be buried as a section.
3. Re-evaluate at G5: if one paper exceeds roughly 1.5× the theorem count of
   the others, or a section passes five pages, prefer a split.
4. A split moves the module, its registry target, the `EXPECTED` entry in
   `papers/check_papers.py`, this table, and the manuscript in **one** commit,
   and re-runs `mine_map.py render`.

## Build

Each paper is self-contained and uses only standard TeX Live packages
(`IEEEtran`, `amsmath`, `booktabs`, `tikz`, `listings`).

> **Page budget.** The sources are full drafts (roughly 7--10 pages in the
> IEEE two-column layout, depending on the venue class).  Compress to the
> target limit after choosing a venue: move proofs and long tables to an
> appendix or artifact supplement, and keep the limitations section.


```bash
cd papers/mxfp8-accelerator
make                      # latexmk: pdflatex + bibtex + reruns
# or
latexmk -pdf main.tex
```

`make quick` runs one `pdflatex` pass for a syntax check; `make clean`
removes auxiliary files.  No shell escape is needed.

## Consistency check

Before committing a paper, run the shared checker from the repository root:

```bash
python3 papers/check_papers.py                 # all papers
python3 papers/check_papers.py protocol-library
```

It verifies, per paper:

1. every `\cite` key exists in that paper's `references.bib`;
2. every `\ref` / `\eqref` has a `\label`;
3. `\begin` / `\end` environments are balanced;
4. every `\lean{...}` identifier exists in `research/memory/lemma_index.json`;
5. the source is ASCII-only (pdfLaTeX portability);
6. no `TODO` / `FIXME` / `PLACEHOLDER` markers remain;
7. for every paper with a fixed slice, the stated theorem count and module count
   match that partition.

Exit code `0` means no errors.  Notes about uncited bibliography entries or
labels that are not referenced locally do not fail the check.

## CI

[`.github/workflows/paper.yml`](../.github/workflows/paper.yml) builds all
seven PDFs in a matrix on every push that touches `papers/`, runs the
consistency checker first, and uploads seven independent artifacts:
`paper-mxfp8-accelerator`, `paper-approx-refinement`,
`paper-protocol-library`, `paper-agent-audit`, `paper-mx-scale-gap`,
`paper-sat-tree`, `paper-xfree-semantics`.  The archived unified draft is
built in a separate, non-blocking job.

On pushes to `main` (and manual runs), a final job collects the seven PDFs and
publishes them as assets of a **rolling GitHub Release**:

> **Latest PDFs:** <https://github.com/kyama17/SilicaMine/releases/tag/papers-latest>

The tag `papers-latest` is a stable pointer; each build recreates the
release (and moves the tag) with the seven PDFs from the current commit, so old
or renamed assets do not linger.  Pull-request runs still build
and upload artifacts, but skip the release step because fork tokens cannot
write releases.

## Dashboard coverage

The GitHub Pages dashboard ([`../docs/index.html`](../docs/index.html)) shows
which targets each paper owns.  The mapping lives in `mine_registry.json`:
the top-level `papers` list holds the paper id, title, venue, and path, and
every target names its owning paper in a `paper` field.  `scripts/mine_map.py
render` derives the per-paper target/theorem/module counts from the target
stats, so the dashboard cannot drift from the lemma index.  The same check is
enforced by `papers/check_papers.py` (section `registry paper coverage`).

## Ground rules for edits

- **Names and numbers come from the artifact.**  Theorem identifiers are read
  from `research/memory/lemma_index.json`; audit numbers from
  `research/logs/proof_log.jsonl`; benchmark numbers from
  `docs/benchmark_scaling.md`; target status from `mine_registry.json`.
- **No invented citations.**  Each `references.bib` is a subset of the
  verified project bibliography; new entries must be copied from
  `paper/references.bib`, where every entry was checked against a live API.
- **Honest scope.**  Every paper states that the RTL correspondence is a
  manual table, that FP8 is a finite surrogate, and that the datapath is a
  real-valued abstraction.  Do not delete those limitations.
- **ASCII-only source and two-column math.**  Break displays with
  `align*`/`aligned` at roughly 50 characters; no single-line display that
  overflows a column.


## License

The manuscripts and their figures in this directory are licensed under
[CC BY 4.0](LICENSE).  The code and artifacts in this repository are licensed
under the [MIT license](../LICENSE).
