#!/usr/bin/env python3
"""Consistency checks for the split SilicaMine papers.

Usage:
    python3 papers/check_papers.py            # check every paper directory
    python3 papers/check_papers.py mxfp8-accelerator protocol-library

Checks per paper:
  (a) every \\cite key exists in that paper's references.bib;
  (b) every \\ref / \\eqref has a matching \\label;
  (c) \\begin / \\end environments are balanced;
  (d) every \\lean{...} identifier exists in research/memory/lemma_index.json;
  (e) the source is ASCII-only (pdfLaTeX + inputenc portability);
  (f) no leftover TODO / FIXME / placeholder markers;
  (g) the per-paper theorem count claimed in EXPECTED, when set, matches the
      index (sum over the paper's modules).

Exit code 0 iff no errors (warnings are printed but do not fail).
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "research" / "memory" / "lemma_index.json"
REGISTRY = ROOT / "mine_registry.json"

# Modules owned by each paper and the theorem count those modules contribute.
EXPECTED: dict[str, dict[str, int]] = {
    "mxfp8-accelerator": {
        "SilicaMine.Approx.UniformQuant": 10,
        "SilicaMine.Approx.FP8": 9,
        "SilicaMine.Approx.FP8Bridge": 32,
        "SilicaMine.Approx.MXFP8": 10,
        "SilicaMine.Approx.ApproxMul": 5,
        "SilicaMine.Approx.SystolicArray": 25,
        "SilicaMine.Approx.MXFP8Systolic": 19,
        "SilicaMine.Approx.SaturatingAccum": 36,
        "SilicaMine.Approx.MXScale": 6,
        "SilicaMine.Approx.MXScaleGap": 4,
        "SilicaMine.Approx.SatTree": 9,
        "SilicaMine.Approx.SparseMask": 9,
    },
    "approx-refinement": {
        "SilicaMine.Core.Circuit": 3,
        "SilicaMine.Core.ApproxRefinement": 26,
        "SilicaMine.Core.LatencyRefinement": 8,
        "SilicaMine.Approx.AnytimeRefinement": 10,
        "SilicaMine.Approx.StochasticDeadline": 10,
        "SilicaMine.Core.BitVecExt": 8,
        "SilicaMine.Core.Tactics": 3,
        "SilicaMine.Arithmetic.FullAdder": 4,
        "SilicaMine.Arithmetic.RippleCarryAdder": 5,
        "SilicaMine.Arithmetic.PrefixAdder": 11,
        "SilicaMine.Arithmetic.Multiplier": 8,
        "SilicaMine.Arithmetic.MulRefinement": 5,
        "SilicaMine.Spec.BVDecideBridge": 20,
        "SilicaMine.Spec.ClosureSoundness": 10,
        "SilicaMine.Approx.SoftmaxSensitivity": 25,
        "SilicaMine.Approx.DeadlinePolicy": 19,
        "SilicaMine.Approx.WidthDivider": 8,
    },
    "protocol-library": {
        "SilicaMine.Protocol.ValidReady": 1,
        "SilicaMine.Protocol.SkidBuffer": 11,
        "SilicaMine.Protocol.SyncFifo": 12,
        "SilicaMine.Protocol.RoundRobinArbiter": 21,
        "SilicaMine.Protocol.Axi4Lite": 22,
        "SilicaMine.Protocol.TileLinkUL": 24,
        "SilicaMine.Protocol.CdcFifo": 39,
        "SilicaMine.Protocol.CdcLatency": 28,
        "SilicaMine.Protocol.I2cArbitration": 23,
        "SilicaMine.Protocol.AsyncHandshake": 18,
        "SilicaMine.Protocol.Axi4LiteCrossbar": 12,
        "SilicaMine.Protocol.Axi4LiteCrossbarLiveness": 16,
        "SilicaMine.Spec.OnfiTiming": 22,
    },
    "rtl-link": {
        "SilicaMine.Spec.Rtl": 3,
        "SilicaMine.Spec.RtlSkid": 15,
        "SilicaMine.Spec.RtlSyncFifo": 37,
        "SilicaMine.Spec.RtlArbiter": 19,
        "SilicaMine.Spec.RtlCost": 25,
        "SilicaMine.Core.CostRefinement": 2,
        "SilicaMine.Spec.YosysSkid": 14,
        "SilicaMine.Spec.YosysSkidParamLink": 14,
        "SilicaMine.Spec.YosysFifoParamLink": 15,
        "SilicaMine.Spec.YosysPrimFifo": 20,
        "SilicaMine.Spec.YosysArbiter": 13,
        "SilicaMine.Spec.YosysPrimArbiterPpc": 7,
        "SilicaMine.Core.ModelReduce": 0,
        "SilicaMine.Spec.Gen.PrimArbiterPpcN4Edp1Dw8": 0,
        "SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0": 0,
        "SilicaMine.Spec.YosysPrimArbiterPpcEdp1Link": 7,
        "SilicaMine.Spec.YosysPrimArbiterPpcN8Base": 2,
        "SilicaMine.Spec.YosysPrimArbiterPpcN8Helpers": 2,
        "SilicaMine.Spec.YosysPrimArbiterPpcN8MaskLink": 1,
        "SilicaMine.Spec.YosysPrimArbiterPpcN8GntLink": 1,
        "SilicaMine.Spec.YosysPrimArbiterPpcN8IdxGntLink": 1,
        "SilicaMine.Spec.YosysPrimArbiterPpcN8BackpressureLink": 1,
        "SilicaMine.Spec.YosysPrimArbiterPpcLarge": 0,
        "SilicaMine.Spec.ArbiterLiveness": 7,
        "SilicaMine.Spec.ArbiterLivenessLarge": 12,
        "SilicaMine.Spec.ArbiterLivenessAbstract": 3,
        "SilicaMine.Spec.PpcArbiterGeneric": 4,
        "SilicaMine.Spec.FifoDepthLink": 18,
        "SilicaMine.Spec.FifoDepthSchema": 11,
        "SilicaMine.Spec.PrimFifoObservables": 3,
        "SilicaMine.Spec.Gen.PrimFifoAsyncD4W8": 0,
        "SilicaMine.Spec.PrimFifoAsyncModel": 2,
        "SilicaMine.Spec.CdcFifoAsync": 10,
        "SilicaMine.Spec.PrimFifoSecure": 4,
    },
    "xfree-semantics": {
        "SilicaMine.Spec.XFreeRefinement": 9,
        "SilicaMine.Spec.XOptimismCheck": 23,
        "SilicaMine.Spec.StatefulXDetector": 10,
        "SilicaMine.Spec.StatefulXDetectorWidth": 10,
        "SilicaMine.Spec.YosysNetlistXShadow": 5,
        "SilicaMine.Spec.PrimFifoXShadow": 10,
        "SilicaMine.Spec.PrimArbiterPpcXShadow": 14,
        "SilicaMine.Spec.PrimFifoXBridge": 6,
    },
    "silicon-boundary-x": {
        "SilicaMine.Spec.XStickyLatency": 9,
        "SilicaMine.Spec.XResetSticky": 7,
        "SilicaMine.Spec.XSramCollision": 7,
        "SilicaMine.Spec.XSramUninit": 9,
        "SilicaMine.Spec.XPowerRetention": 15,
        "SilicaMine.Spec.XBusArbiter": 9,
        "SilicaMine.Spec.XDftScan": 12,
        "SilicaMine.Spec.XClockGate": 15,
        "SilicaMine.Spec.XResetSync": 33,
        "SilicaMine.Spec.ScopedLatencyRefines": 29,
        "SilicaMine.Spec.ScopedSramExclusive": 24,
        "SilicaMine.Spec.ScopedPowerRetained": 25,
    },
}


def check_paper(paper: Path, names: set[str], thm_by_module: dict[str, int]) -> tuple[list[str], list[str]]:
    errors: list[str] = []
    notes: list[str] = []

    tex_path = paper / "main.tex"
    bib_path = paper / "references.bib"
    if not tex_path.exists():
        return [f"{paper.name}: missing main.tex"], notes
    if not bib_path.exists():
        return [f"{paper.name}: missing references.bib"], notes
    tex = tex_path.read_text(encoding="utf-8")
    bib = bib_path.read_text(encoding="utf-8")

    # (e) ASCII-only source
    for lineno, line in enumerate(tex.splitlines(), 1):
        for ch in line:
            if ord(ch) > 127:
                errors.append(f"{paper.name}: non-ASCII {ch!r} at main.tex:{lineno}")
                break

    # (a) citations
    bibkeys = set(re.findall(r"@\w+\{([^,]+),", bib))
    cites = {k.strip() for m in re.findall(r"\\cite\{([^}]*)\}", tex) for k in m.split(",") if k.strip()}
    for k in sorted(cites - bibkeys):
        errors.append(f"{paper.name}: \\cite without bib entry: {k}")
    for k in sorted(bibkeys - cites):
        notes.append(f"{paper.name}: uncited bib entry: {k}")
    if not cites:
        errors.append(f"{paper.name}: no citations at all")

    # (b) cross references
    labels = set(re.findall(r"\\label\{([^}]*)\}", tex))
    refs = {m.strip() for m in re.findall(r"\\(?:ref|eqref)\{([^}]*)\}", tex)}
    for r in sorted(refs - labels):
        errors.append(f"{paper.name}: \\ref without \\label: {r}")
    for lab in sorted(labels):
        line_start = tex.rfind("\n", 0, tex.find(f"\\label{{{lab}}}")) + 1
        line_end = tex.find("\n", tex.find(f"\\label{{{lab}}}"))
        if any(ref == lab for ref in refs):
            continue
        # A label may be referenced from another paper; only flag unreferenced
        # labels in this paper as a note.
        notes.append(f"{paper.name}: label never referenced locally: {lab}")

    # (c) environment balance
    stack: list[tuple[str, int]] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]*)\}", tex):
        kind, name = m.groups()
        line = tex[: m.start()].count("\n") + 1
        if kind == "begin":
            stack.append((name, line))
        elif not stack or stack[-1][0] != name:
            errors.append(f"{paper.name}: unbalanced \\end{{{name}}} at main.tex:{line}")
        else:
            stack.pop()
    for name, line in stack:
        errors.append(f"{paper.name}: unclosed \\begin{{{name}}} at main.tex:{line}")

    # (d) Lean identifiers
    for raw in re.findall(r"\\lean\{([^}]*)\}", tex):
        if re.search(r"(?<!\\)_", raw):
            errors.append(f"{paper.name}: unescaped '_' in \\lean{{{raw}}}")
    lean = [c.replace("\\_", "_").strip() for c in re.findall(r"\\lean\{([^}]*)\}", tex)]
    for c in sorted(set(lean)):
        if c not in names:
            errors.append(f"{paper.name}: \\lean name not in lemma_index.json: {c}")
    if not lean:
        errors.append(f"{paper.name}: no \\lean identifiers")

    # (f) placeholders
    for pat in ("TODO", "FIXME", "XXX", "PLACEHOLDER"):
        if pat in tex:
            errors.append(f"{paper.name}: placeholder marker {pat} in main.tex")

    # (g) module theorem counts
    expected = EXPECTED.get(paper.name)
    if expected:
        for mod, want in expected.items():
            got = thm_by_module.get(mod, 0)
            if got != want:
                errors.append(f"{paper.name}: module {mod} has {got} theorems, expected {want}")
        errors.extend(check_claimed_counts(paper.name, tex, expected))

    return errors, notes


def check_claimed_counts(paper: str, tex: str, expected: dict[str, int]) -> list[str]:
    """If the paper states 'N theorems' near 'M modules', verify N."""
    errors: list[str] = []
    total = sum(expected.values())
    modules = len(expected)
    claims = [int(n) for n in re.findall(r"(\d+)\s+theorems", tex)]
    if total not in claims:
        errors.append(
            f"{paper}: no sentence claims '{total} theorems' (found claims: {sorted(set(claims))})"
        )
    if modules != 1:
        modclaims = [int(n) for n in re.findall(r"(\d+)\s+modules", tex)]
        if modules not in modclaims:
            errors.append(
                f"{paper}: no sentence claims '{modules} modules' (found claims: {sorted(set(modclaims))})"
            )
    return errors


def check_registry_papers(thm_by_module: dict[str, int]) -> list[str]:
    """Validate the registry's target -> paper assignment against EXPECTED.

    This keeps the dashboard's paper coverage from drifting away from the
    papers' own per-module counts.
    """
    errors: list[str] = []
    reg = json.loads(REGISTRY.read_text(encoding="utf-8"))
    papers = {p["id"]: p for p in reg.get("papers", [])}
    if not papers:
        return ["registry has no top-level 'papers' list"]

    for pid, p in papers.items():
        path = p.get("path", "")
        if not path or not (ROOT / path / "main.tex").exists():
            errors.append(f"registry paper '{pid}' has no {path}/main.tex")

    sums: dict[str, int] = {pid: 0 for pid in papers}
    for t in reg.get("targets", []):
        pid = t.get("paper")
        if pid is None:
            errors.append(f"registry target '{t.get('id')}' has no 'paper' assignment")
            continue
        if pid not in papers:
            errors.append(f"registry target '{t.get('id')}' names unknown paper '{pid}'")
            continue
        module = t.get("module", "")
        if module.startswith("SilicaMine."):
            sums[pid] += thm_by_module.get(module, 0)

    for pid, expected in EXPECTED.items():
        want = sum(expected.values())
        got = sums.get(pid, 0)
        if got != want:
            errors.append(
                f"paper '{pid}': registry targets sum to {got} theorems, expected {want}"
            )
    return errors


def main() -> int:
    idx = json.loads(INDEX.read_text(encoding="utf-8"))
    names = {e["name"] for e in idx["entries"]}
    thm_by_module: dict[str, int] = {}
    for e in idx["entries"]:
        if e["kind"] == "theorem":
            thm_by_module[e["module"]] = thm_by_module.get(e["module"], 0) + 1

    base = Path(__file__).resolve().parent
    if len(sys.argv) > 1:
        papers = [base / a for a in sys.argv[1:]]
    else:
        papers = sorted(p for p in base.iterdir() if p.is_dir() and (p / "main.tex").exists())

    all_errors: list[str] = []
    for paper in papers:
        errors, notes = check_paper(paper, names, thm_by_module)
        all_errors.extend(errors)
        print(f"== {paper.name}: {'FAIL' if errors else 'PASS'}")
        for n in notes:
            print(f"   note: {n}")
        for e in errors:
            print(f"   error: {e}")

    registry_errors = check_registry_papers(thm_by_module)
    all_errors.extend(registry_errors)
    print(f"== registry paper coverage: {'FAIL' if registry_errors else 'PASS'}")
    for e in registry_errors:
        print(f"   error: {e}")

    if all_errors:
        print(f"\nFAILED with {len(all_errors)} error(s).")
        return 1
    print("\nPASS: citations, references, environments, Lean names, and counts are consistent.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
