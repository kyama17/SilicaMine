# arXiv v1: paper 7 and the Zenodo artifact

Goal: **arXiv preprint + a citable Zenodo artifact**, not a conference
submission.  Page budget and venue formatting are deliberately out of scope.

## 1. Final text checks (done before packaging)

For `papers/rtl-link/main.tex`:

- Abstract and Introduction name **four reference blocks and nine links**
  (three hand transcriptions, five generated images of our own RTL, one
  external OpenTitan block), **206 theorems / 297 declarations / 13 modules**
  and an audit of **44 mutants, 16 reviewer-authored**.
- Author line is a personal name (Kensuke Yamamoto), with *SilicaMine
  Project* and the artifact URL in the affiliation block, so it matches arXiv
  metadata.  Change it here if you want a different name or affiliation.
- Licence: code MIT (`LICENSE`), manuscripts CC BY 4.0 (`papers/LICENSE`).
  The Artifact Availability section states both and cites
  `silicamine2026artifact`.

## 2. Build the source bundle

Two equivalent routes:

```bash
# (a) locally, if TeX Live is installed
make -C papers/rtl-link
python3 scripts/arxiv_package.py rtl-link

# (b) in CI, no local TeX needed
#     GitHub → Actions → "arXiv source bundle" → Run workflow (paper = rtl-link)
#     then download the arxiv-rtl-link-src artifact
```

The script refuses to run without `main.bbl`: **arXiv does not run BibTeX**, so
the bibliography must be built before upload.  The resulting tarball contains
`main.tex`, `references.bib`, `main.bbl` and any local `.sty`/figure files, with
flat names relative to the tarball root.  Upload that tarball to arXiv.

## 3. Versioned artifact

The Zenodo DOI is minted from a **published GitHub release**, so a rolling or
automatic release would mint a DOI on every rebuild.  The `artifact-v1.2` tag
is cut manually after the paper text is final; `CITATION.cff`, the README badge,
`artifact/manifest.json` and the paper's Artifact Availability section are
updated with the new version DOI in the same commit.  The concept DOI stays
stable across versions.

## 4. What is intentionally not done

- No page compression, no venue-specific abstract rewrite, no anonymisation.
- No new Lean work: the proofs, contracts and audit are frozen at the release
  commit recorded in `artifact/manifest.json`.
