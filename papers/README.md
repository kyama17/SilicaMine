# SilicaMine papers (four focused manuscripts + two DAC/ICCAD shorts)

The unified manuscript under [`../paper/`](../paper/) is kept as an archive of
the pre-split draft.  The submission candidates live here, one directory per
paper, each with its own `main.tex`, `references.bib`, `Makefile`, and
`README.md`.

| # | Directory | Target venue | Core claim | Theorems |
| :-: | --- | --- | --- | :-: |
| 1 | [`mxfp8-accelerator/`](mxfp8-accelerator/) | DAC / ICCAD | Quantitative error theory for low-precision accelerator datapaths: INT4/INT8, FP8 E4M3, MXFP8 block scales, E8M0 policy cost, systolic chain, saturating accumulator, saturated reduction trees, stochastic rounding | 133 |
| 2 | [`approx-refinement/`](approx-refinement/) | CPP / FMCAD / ITP | A compositional error-indexed refinement calculus over sequential circuits, a latency-indexed extension for registered pipelines, a deadline-indexed anytime extension with a certified early exit, a deadline-indexed stochastic-rounding mean-error contract, plus the `bv_decide`/induction verification bridge for parameterized arithmetic, the sharp $\ell^\infty\to\ell^1$ sensitivity of softmax with an MXFP8 interface, and the W-bit truncated-divider feasible region | 154 |
| 3 | [`protocol-library/`](protocol-library/) | FMCAD / CAV (tool) | A Lean 4 library of arbitrary-width, unbounded-cycle handshake and bus protocols (valid/ready, skid buffer, FIFO, two-clock CDC FIFO, ONFI 6.0 timing contract, round-robin arbiter, AXI4-Lite, TileLink-UL, RTL refinement link) | 167 |
| 4 | [`agent-audit/`](agent-audit/) | CAV / NeurIPS D&B | SilicaMine v2: role separation, gates G0--G5, lemma memory, and adversarial audit (vacuity + mutation adequacy) for LLM-assisted Lean 4 hardware verification | --- |
| 5 | [`mx-scale-gap/`](mx-scale-gap/) | DAC / ICCAD (short) | The E8M0 step bound is not an error bound: a verified unbounded step-vs-error family, a 240k-block evaluation, and design guidance for MX scale selection | 10 (reused) |
| 6 | [`sat-tree/`](sat-tree/) | DAC / ICCAD (short) | Saturate once: a verified optimality theorem for a single final clamp over distributed saturation in reduction trees, a strict counterexample, and an 80k-evaluation of tree shapes | 9 (reused) |

**Papers 5 and 6 are companion shorts.** They reuse `Approx/MXScale.lean` +
`Approx/MXScaleGap.lean` and `Approx/SatTree.lean` respectively; the registry
assigns those modules to paper 1, so the companions own no separate target
slice and their 10 + 9 theorems are already counted in paper 1's 133.

The theorem counts partition the whole corpus: `133 + 154 + 167 = 454`, the
number of theorems in [`research/memory/lemma_index.json`](../research/memory/lemma_index.json)
(757 declarations over 34 Lean modules).  Paper 4 is the meta-paper and owns
no module of its own; it reports on the same artifact.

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
python3 papers/check_papers.py                 # all four papers
python3 papers/check_papers.py protocol-library
```

It verifies, per paper:

1. every `\cite` key exists in that paper's `references.bib`;
2. every `\ref` / `\eqref` has a `\label`;
3. `\begin` / `\end` environments are balanced;
4. every `\lean{...}` identifier exists in `research/memory/lemma_index.json`;
5. the source is ASCII-only (pdfLaTeX portability);
6. no `TODO` / `FIXME` / `PLACEHOLDER` markers remain;
7. for papers 1--3, the stated theorem count and module count match the
   fixed partition listed above.

Exit code `0` means no errors.  Notes about uncited bibliography entries or
labels that are not referenced locally do not fail the check.

## CI

[`.github/workflows/paper.yml`](../.github/workflows/paper.yml) builds all
four PDFs in a matrix on every push that touches `papers/`, runs the
consistency checker first, and uploads four independent artifacts:
`paper-mxfp8-accelerator`, `paper-approx-refinement`,
`paper-protocol-library`, `paper-agent-audit`.  The archived unified draft is
built in a separate, non-blocking job.

On pushes to `main` (and manual runs), a final job collects the four PDFs and
publishes them as assets of a **rolling GitHub Release**:

> **Latest PDFs:** <https://github.com/kyama17/SilicaMine/releases/tag/papers-latest>

The tag `papers-latest` is a stable pointer; each build recreates the
release (and moves the tag) with the four PDFs from the current commit, so old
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
