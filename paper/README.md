# SilicaMine paper (archived unified draft)

> **Status:** this is the pre-split unified manuscript, kept as an archive.
> The submission candidates live in [`../papers/`](../papers/), split by
> theme (accelerator error theory, refinement calculus, protocol library,
> agent audit).  The counts in this draft (225 theorems, 22 targets) predate
> the final integration; the four focused papers carry the current numbers
> (285 theorems, 23 targets).

`main.tex` is an `IEEEtran` two-column conference paper:

> **SilicaMine: Compositional Approximate Refinement and Block-Scale Error
> Verification for Parameterized AI-Accelerator Hardware in Lean 4**

Companion files: `references.bib` (29 verified entries), `Makefile`.
No figure, style, or class files are needed beyond a standard TeX Live
installation: the pipeline diagram is inline TikZ.

---

## 1. Build

### latexmk (recommended)

```bash
cd paper
latexmk -pdf main.tex        # or: make
```

`latexmk` runs `pdflatex`, `bibtex`, and enough reruns to resolve all
cross-references. Output: `main.pdf`.

### Plain pdflatex

```bash
cd paper
pdflatex -interaction=nonstopmode main.tex
bibtex main
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

The second `pdflatex` pass is not optional: it resolves the `\cite` and
`\ref` numbers and the page breaks in the two-column layout.

### Makefile targets

| Command | Effect |
| --- | --- |
| `make` / `make pdf` | full build with `latexmk` |
| `make quick` | one `pdflatex` pass (syntax check only; citations show as `?`) |
| `make clean` | remove `.aux`, `.bbl`, `.blg`, `.log`, `.fls`, ... |
| `make distclean` | also remove `main.pdf` |
| `make view` | open `main.pdf` |

Override the engine if your site ships a wrapper, e.g.
`make LATEXMK=lualatexmk`.

### Overleaf

1. Upload `main.tex` and `references.bib` (same folder).
2. Menu → **Compiler**: pdfLaTeX. Menu → **TeX Live version**: 2023 or newer.
3. `main.tex` is already the root document; `IEEEtran.cls` and
   `IEEEtran.bst` ship with Overleaf's TeX Live, so no extra files are needed.
4. If your project compiles with `latexmk` by default, leave it on: the
   `.bib` is picked up automatically via `\bibliography{references}`.

The paper uses only: `IEEEtran`, `fontenc`, `inputenc`, `amsmath`,
`amssymb`, `amsthm`, `graphicx`, `booktabs`, `multirow`, `array`, `url`,
`xcolor`, `tikz`, `listings`. Nothing requires `--shell-escape`.

---

## 2. What is where

| Section | Content | Grounded in |
| --- | --- | --- |
| I | motivation, four contributions, explicit scope | `AGENTS.md`, artifact layout |
| II + Table I | structured comparison | `docs/survey_itp_hardware.md`, `docs/survey_llm_fv_and_approx.md` |
| III | `ApproxRefines`, parallel/serial/accumulator/feedback rules | `SilicaMine/Core/ApproxRefinement.lean` |
| IV | E8M0 semantics, block bounds, outlier coupling, systolic array | `SilicaMine/Approx/MXFP8.lean`, `SystolicArray.lean`, `MXFP8Systolic.lean` |
| V + Fig. 1 | roles, gates G0–G5, lemma memory, vacuity/mutation | `AGENTS.md`, `scripts/audit_runner.py` |
| VI + Tables II–V | 22 targets / 225 theorems, benchmark, G4 audit | `research/memory/lemma_index.json`, `docs/benchmark_scaling.md`, `research/logs/proof_log.jsonl` |
| VII | RTL prose, FP8 surrogate, `bv_decide` trust, scope | `docs/survey_itp_hardware.md` §4.3, `SilicaMine/Spec/BVDecideBridge.lean` |
| VIII | conclusion | — |

Every theorem name, count, and timing in the paper was read from those files;
nothing is estimated. In particular:

* 225 theorems and 173 definitions/structures/abbreviations out of 398 indexed
  declarations; 19 Lean modules; the per-target counts in Table II sum to 225.
* 20 of 22 registry targets have artifacts; `arith_multiplier` and
  `proto_tilelink_ul` are registry-only and are marked as such.
* Benchmark numbers are the measured values in `docs/benchmark_scaling.md`
  (Lean 4.36.0, 4 logical CPUs, 3 repeats, minimum reported, 300 s timeout,
  measured at commit `d88c93f`).
* Audit numbers are the three entries in `research/logs/proof_log.jsonl`
  (vacuity 3.88/4.06/2.83 s; mutants 1/1, 2/2, 2/2; 5 of 5 killed).

### Listing conventions

The two `lstlisting` blocks are **ASCII transliterations** of the Lean source
(`Real` for `ℝ`, `eps` for `ε`, `alpha` for `α`), because `listings` under
pdfLaTeX does not handle those Unicode symbols portably. The second listing
elides binders and hypotheses (marked `...`), as stated in its caption. In the
running text, `\lean{...}` is used only for identifiers that actually occur in
`research/memory/lemma_index.json`.

---

## 3. Consistency check

Before submission the draft was checked for (a) every `\cite` key existing in
`references.bib`, (b) every `\ref`/`\eqref` having a `\label`, (c) balanced
`\begin`/`\end` environments, (d) every `\lean{...}` identifier existing in
`research/memory/lemma_index.json`, and (e) the 22 artifact rows summing to the
indexed theorem count. Re-run it from `paper/` with:

```bash
cd paper
python3 - <<'PY'
import json, re, sys
from pathlib import Path

tex = Path("main.tex").read_text(encoding="utf-8")
bib = Path("references.bib").read_text(encoding="utf-8")
idx = json.load(open("../research/memory/lemma_index.json", encoding="utf-8"))
names = {e["name"] for e in idx["entries"]}
theorems = {e["name"] for e in idx["entries"] if e["kind"] == "theorem"}

errors = []

# (a) citations
bibkeys = set(re.findall(r"@\w+\{([^,]+),", bib))
cites = {k.strip() for m in re.findall(r"\\cite\{([^}]*)\}", tex)
         for k in m.split(",")}
for k in sorted(cites - bibkeys):
    errors.append(f"cite without bib entry: {k}")
for k in sorted(bibkeys - cites):
    print(f"note: uncited bib entry: {k}")

# (b) cross-references
labels = set(re.findall(r"\\label\{([^}]*)\}", tex))
refs = {m.strip() for m in re.findall(r"\\(?:ref|eqref)\{([^}]*)\}", tex)}
for r in sorted(refs - labels):
    errors.append(f"ref without label: {r}")

# (c) environment balance
stack = []
for m in re.finditer(r"\\(begin|end)\{([^}]*)\}", tex):
    kind, name = m.groups()
    line = tex[: m.start()].count("\n") + 1
    if kind == "begin":
        stack.append((name, line))
    elif not stack or stack[-1][0] != name:
        errors.append(f"unbalanced \\end{{{name}}} at line {line}")
    else:
        stack.pop()
for name, line in stack:
    errors.append(f"unclosed \\begin{{{name}}} at line {line}")

# (d) Lean identifiers
lean = [c.replace("\\_", "_") for c in re.findall(r"\\lean\{([^}]*)\}", tex)]
for c in sorted(set(lean)):
    if c not in names:
        errors.append(f"\\lean name not in lemma_index.json: {c}")
used_thms = sorted(set(lean) & theorems)

# (e) artifact table rows must sum to the indexed theorem count
rows = re.findall(r"^\\texttt\{([a-z0-9\\_]+)\}\s*&[^&]*&\s*(\d+)\s*&",
                  tex, re.M)
assert len(rows) == 22, len(rows)
assert sum(int(n) for _, n in rows) == idx["theorem_count"], "row sum mismatch"

print(f"bib entries: {len(bibkeys)}, cited: {len(cites)}")
print(f"labels: {len(labels)}, refs: {len(refs)}")
print(f"\\lean occurrences: {len(lean)}, distinct: {len(set(lean))}, "
      f"theorem identifiers: {len(used_thms)}")
if errors:
    print("\nFAILED:")
    print("\n".join(" - " + e for e in errors))
    sys.exit(1)
print("\nPASS: citations, references, environments, and Lean names are consistent.")
PY
```

Expected tail of the output:

```
bib entries: 29, cited: 29
labels: ..., refs: ...
\lean occurrences: 45, distinct: 42, theorem identifiers: 38

PASS: citations, references, environments, and Lean names are consistent.
```

(The exact label/ref counts change whenever the text changes; the consistency
verdict does not.)

---

## 4. Submission notes

* `\bibliographystyle{IEEEtran}` is used, matching the conference class.
  For a venue that requires numbered `\cite`, nothing needs to change.
* The author block is intentionally anonymous (`SilicaMine Project`) and points
  at the public artifact URL. Replace it with the camera-ready author list.
* Table I is a qualitative comparison whose symbols follow the accompanying
  surveys; it deliberately avoids vendor capability claims.
* Section VII is written as a threats-to-validity section rather than a
  marketing limitations paragraph. Do not delete it: several claims in the
  abstract (FP8 surrogate, manual RTL table, `bv_decide` trust axiom) depend
  on it for accuracy.
* The paper has no external figures or included PDFs, so it is
  self-contained for arXiv and for OpenReview supplementary upload.
