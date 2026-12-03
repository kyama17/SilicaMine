#!/usr/bin/env python3
"""Package a paper's LaTeX sources for arXiv.

arXiv needs a self-contained archive: `main.tex`, `references.bib`, and the
**built** `main.bbl` (arXiv does not run BibTeX), plus any local styles or
figures.  This script collects exactly those files and writes a tarball next to
the paper.  It refuses to produce a bundle without `main.bbl`, because silently
uploading an unbuilt bibliography is a common arXiv compile failure.

Usage:
    python3 scripts/arxiv_package.py rtl-link
    python3 scripts/arxiv_package.py rtl-link --out /tmp/opencode

If TeX is not installed locally, run the `arXiv source bundle` GitHub workflow
(the `arxiv.yml` file) instead: it builds the paper in CI and uploads the same
tarball as an artifact.
"""

from __future__ import annotations

import argparse
import re
import sys
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PAPERS = ROOT / "papers"


def sources(paper: Path) -> list[Path]:
    files: set[Path] = set()
    for name in ("main.tex", "references.bib", "main.bbl"):
        p = paper / name
        if p.exists():
            files.add(p)
    # Local inputs: \input/\include and bibliography styles/figures that the
    # main file actually names.  IEEEtran is provided by arXiv's TeX Live.
    tex = (paper / "main.tex").read_text(encoding="utf-8")
    for name in re.findall(r"\\(?:input|include)\{([^}]+)\}", tex):
        for cand in (paper / name, paper / f"{name}.tex"):
            if cand.exists():
                files.add(cand)
    for name in re.findall(r"\\bibliographystyle\{([^}]+)\}", tex):
        sty = paper / f"{name}.bst"
        if sty.exists():
            files.add(sty)
    for p in paper.iterdir():
        # main.pdf is the build output, not a source; an extra PDF in an arXiv
        # source bundle is at best noise and at worst rejected as a figure.
        if p.name == "main.pdf" or p.name.startswith("arxiv-"):
            continue
        if p.suffix.lower() in {".sty", ".cls", ".png", ".pdf", ".eps"}:
            files.add(p)
    return sorted(files, key=lambda p: p.name)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("paper", help="directory name under papers/, e.g. rtl-link")
    ap.add_argument("--out", help="output directory (default: papers/<paper>)")
    args = ap.parse_args(argv)

    paper = PAPERS / args.paper
    tex = paper / "main.tex"
    if not tex.exists():
        print(f"no such paper: {paper}", file=sys.stderr)
        return 1
    bbl = paper / "main.bbl"
    if not bbl.exists():
        print(f"missing {bbl}: run `make -C {paper}` or the arXiv source bundle "
              f"workflow first (arXiv does not run BibTeX)", file=sys.stderr)
        return 1

    files = sources(paper)
    out = Path(args.out) if args.out else paper
    out.mkdir(parents=True, exist_ok=True)
    archive = out / f"arxiv-{args.paper}-src.tar.gz"
    with tarfile.open(archive, "w:gz") as tar:
        for f in files:
            tar.add(f, arcname=f.name)
    print(f"wrote {archive.relative_to(ROOT) if archive.is_relative_to(ROOT) else archive}")
    for f in files:
        print(f"  {f.name:30} {f.stat().st_size:>8} bytes")
    print(f"{len(files)} file(s); upload this tarball to arXiv")
    return 0


if __name__ == "__main__":
    sys.exit(main())
