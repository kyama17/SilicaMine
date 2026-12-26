#!/usr/bin/env python3
"""Write `artifact/manifest.json`: the commit, counts and hashes of the artifact.

Run at release time (or after a merge) so an evaluator can check that the tree
they cloned is the one the papers describe:

    python3 scripts/artifact_manifest.py
    python3 scripts/artifact_manifest.py --check   # fail if the file is stale
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "artifact" / "manifest.json"
DOI = "10.5281/zenodo.25613983"  # artifact-v1.7 (concept: 10.5281/zenodo.24736256)
ARCHIVED_RELEASE = {
    "tag": "artifact-v1.7",
    "doi": DOI,
    "commit": "45a837a66477368e0f96d76ab58d696e0d6142c6",
    "counts": {
        "theorems": 1283,
        "declarations": 2109,
        "modules": 102,
        "targets": 91,
        "tasks": 74,
    },
}


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def build() -> dict:
    idx = json.loads((ROOT / "research/memory/lemma_index.json").read_text())
    reg = json.loads((ROOT / "mine_registry.json").read_text())
    man = json.loads((ROOT / "lake-manifest.json").read_text())
    deps = {}
    for p in man.get("packages", []):
        name = p.get("name")
        if name in ("mathlib", "floatlib"):
            deps[name] = p.get("rev")
    return {
        "doi": DOI,
        "release_status": (
            "local-development-snapshot-after-artifact-v1.7"
        ),
        "doi_scope": (
            "10.5281/zenodo.25613983 identifies the archived artifact-v1.7 "
            "snapshot (1283/2109/102/91); counts/hashes below are a later "
            "local-development snapshot not archived under that DOI"
        ),
        "archived_release": ARCHIVED_RELEASE,
        "commit": git("rev-parse", "HEAD"),
        "described": git("describe", "--tags", "--always"),
        "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
        "dependencies": deps,
        "counts": {
            "theorems": idx["theorem_count"],
            "declarations": idx["total_entries"],
            "modules": len(idx["file_hashes"]),
            "targets": len(reg["targets"]),
            "papers": [p["id"] for p in reg["papers"]],
            "tasks": len([d for d in (ROOT / "research/tasks").iterdir() if d.is_dir()]),
        },
        "hashes": {
            "research/memory/lemma_index.json": sha256(ROOT / "research/memory/lemma_index.json"),
            "research/memory/claims.jsonl": sha256(ROOT / "research/memory/claims.jsonl"),
            "mine_registry.json": sha256(ROOT / "mine_registry.json"),
            "lake-manifest.json": sha256(ROOT / "lake-manifest.json"),
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="fail if the file is stale")
    args = ap.parse_args(argv)

    manifest = build()
    text = json.dumps(manifest, indent=2, ensure_ascii=False) + "\n"

    if args.check:
        if not OUT.exists():
            print(f"missing {OUT.relative_to(ROOT)}")
            return 1
        got = json.loads(OUT.read_text(encoding="utf-8"))
        # The recorded HEAD commit/description may name the tree from which
        # this manifest was generated (usually the parent of the manifest
        # commit itself); everything else must match the current tree.
        def content(d: dict) -> dict:
            return {k: v for k, v in d.items()
                    if k not in ("commit", "described")}
        if content(got) != content(manifest):
            print(f"{OUT.relative_to(ROOT)} is stale; run scripts/artifact_manifest.py")
            return 1
        print(f"artifact manifest is current ({manifest['commit'][:7]})")
        return 0

    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(text, encoding="utf-8")
    print(f"wrote {OUT.relative_to(ROOT)} at {manifest['commit'][:7]}: "
          f"{manifest['counts']['theorems']} theorems / "
          f"{manifest['counts']['declarations']} declarations / "
          f"{manifest['counts']['modules']} modules")
    return 0


if __name__ == "__main__":
    sys.exit(main())
