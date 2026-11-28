# Saturate Once: Verified Optimality of a Single Final Clamp over Distributed Saturation in Reduction Trees

Paper in the SilicaMine split-paper series.  Target venue: DAC / ICCAD
(short paper).  Hardware/CAD framing first; the Lean development is the method.

## Abstract

Narrow accumulators avoid wrap by saturating, and a reduction tree must decide
where the saturation happens: at every internal adder, or once after the exact
sum.  The engineering folklore answer is "once, at the end", but the choice has
no formal statement behind it, and it is not a consequence of associativity
because saturating addition is not associative.  We give a value-level model of
a binary reduction tree of saturating additions and prove, in Lean 4, that a
single final clamp is optimal among all clamp placements: for every non-leaf
tree and every exact sum, the final-clamp error is no larger than the error of
the saturating tree.  The distributed error is bounded by an additive penalty
that sums one overflow term per clamped node, and an all-ones tree attains that
bound with equality.  The optimality inequality is strict for an explicit
three-leaf witness whose exact sum lies inside the bound, so distributed
saturation is not equivalent to saturating once.  A companion evaluation of
80,000 (block, bound) cases with 128 leaves compares a chain, a balanced binary
tree, and a 4-ary wide adder at four accumulator sizes and four input
distributions.  At half the reference partial-sum peak the pooled median ratio
of distributed to final-clamp error is 1.26 for the chain against 1.01 for the
balanced tree, and the 4-ary tree matches or improves on the balanced error with
43 clamps instead of 127.  The results are kernel-checked and audited by vacuity
witnesses and three semantic mutants.

## Section-to-module map

| Paper section | Topic | Lean module(s) | Representative theorems |
| --- | --- | --- | --- |
| Background | saturating addition, non-associativity, tree shapes | `SilicaMine.Approx.SaturatingAccum` | `satClamp_bounded`, `satClamp_eq_self`, `satClamp_overflow_penalty` |
| Formal model | `SatTree`, evaluations, penalty | `SilicaMine.Approx.SatTree` | `evalSat_mem`, `abs_clamp_le_abs_of_mem`, `satTree_error_le_penalty` |
| Optimality | final clamp, strict witness, tightness | `SilicaMine.Approx.SatTree` | `final_clamp_optimal`, `distributed_strictly_worse`, `penalty_tight_fullTree` |
| Evaluation | 80,000-case placement study | `eval/sat_tree/` | asserts both theorems on every case |
| Audit | vacuity and mutants | `research/tasks/sat-tree/` | G4: vacuity 3.08 s, 3/3 killed |

The module contributes nine theorems among fifteen indexed declarations:
`SatTree` (inductive), `IsNode`, `evalSat`, `evalExact`, `penalty`, `fullTree`,
and the nine results `abs_clamp_le_abs_of_mem`, `evalSat_mem`,
`satTree_error_le_penalty`, `final_clamp_optimal`, `distributed_strictly_worse`,
`evalExact_fullTree`, `evalSat_fullTree_one`, `penalty_fullTree_one`, and
`penalty_tight_fullTree`.  The whole artifact has 558 declarations (317
theorems, 201 definitions, 31 structures, 2 abbreviations, 2 inductive types)
over 26 modules and 27 registry targets; the counts are reported for
reproducibility, not as a measure of the contribution.

## Consistency check

Run from the repository root:

```sh
cd /home/yamamoto/SilicaMine
python3 papers/check_papers.py sat-tree
```

The check verifies that every `\cite` key exists in this directory's
`references.bib`, every `\ref`/`\eqref` has a label, every environment is
balanced, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, the source is ASCII-only, and no
placeholder markers remain.  Expected output:

```text
== sat-tree: PASS
   note: sat-tree: label never referenced locally: ...
PASS: citations, references, environments, Lean names, and counts are consistent.
```

The `note:` lines are informational (labels that are not cross-referenced
inside this paper); they are not errors.  The gate is that no `error:` line is
printed and the process exits with status 0.

## Building the PDF

TeX Live (or MacTeX/Overleaf) with `IEEEtran.cls`, `IEEEtran.bst`,
`booktabs`, `listings`, and `amsthm` is required.  No shell escape is needed.
From this directory:

```sh
cd papers/sat-tree
make
```

`make` runs `latexmk -pdf`, which performs pdflatex, bibtex, and the required
reruns.  A single syntax pass without bibliography is `make quick`.  `make
clean` removes auxiliary files but keeps `main.pdf`; `make distclean` removes
both.

## Scope and non-claims

- The model is **real-valued**.  It captures saturation and addition order, not
  gate delays, carry chains, clock domains, or bit-level overflow flags.  No
  theorem here is a statement about a netlist.
- The bound `M` is **the same at every node**.  A design whose intermediate
  registers are narrower uses a per-level bound; the optimality theorem does
  not apply unchanged, and the penalty decomposition is the relevant result.
- Leaves are raw addends and **may lie outside `[-M, M]`**; only a non-leaf root
  is guaranteed to land in range.
- Optimality is with respect to the **exact sum**, not with respect to a
  wrapped result or an overflow flag.
- The strict witness is an **existence statement at one bound**, not a
  distributional claim, and the evaluation is a synthetic reference model, not
  RTL or silicon.
- The 4-ary shape is not literally an instance of the binary Lean tree; the
  evaluation checks the inequality directly on every block rather than deriving
  it from the binary theorem.
- The Gate G4 audit is a **smoke test**: three semantic mutants on one small
  module, all killed.  It is not a statistical mutation score.

## Related paper

The chain-level saturating accumulator, its exact overflow accounting, and the
stochastic-rounding results are developed in
`papers/mxfp8-accelerator/`.  The present paper reuses the clamp primitives
`satClamp`, `satClamp_bounded`, `satClamp_eq_self`, and
`satClamp_overflow_penalty` from `SilicaMine.Approx.SaturatingAccum`.

## Files

| File | Purpose |
| --- | --- |
| `main.tex` | IEEEtran conference paper source (ASCII, pdfLaTeX) |
| `references.bib` | four verified project entries plus four verified topical entries |
| `Makefile` | `make`, `make quick`, `make clean`, `make distclean`, `make view` |
| `README.md` | This file |
