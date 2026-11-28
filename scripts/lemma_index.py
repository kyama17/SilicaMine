#!/usr/bin/env python3
"""Build and search SilicaMine's kernel-verified lemma memory (research/memory/lemma_index.json)."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT_DIR = Path(__file__).resolve().parent.parent
INDEX_PATH = ROOT_DIR / "research" / "memory" / "lemma_index.json"

DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|partial\s+)*"
    r"(theorem|lemma|def|structure|inductive|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)


def tokenize(text: str) -> set[str]:
    return {t for t in re.split(r"[^a-z0-9]+", text.lower()) if len(t) >= 2}


def build_index() -> dict[str, Any]:
    entries: list[dict[str, Any]] = []
    file_hashes: dict[str, str] = {}
    sm_dir = ROOT_DIR / "SilicaMine"

    for path in sorted(sm_dir.rglob("*.lean")):
        rel = str(path.relative_to(ROOT_DIR))
        raw = path.read_text(encoding="utf-8", errors="replace")
        file_hashes[rel] = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
        module = rel.removesuffix(".lean").replace("/", ".")
        lines = raw.splitlines()
        for idx, line in enumerate(lines, start=1):
            m = DECL_RE.match(line)
            if not m:
                continue
            kind, name = m.group(1), m.group(2)
            # Capture up to 3 lines of signature for context
            sig_lines = [lines[idx - 1].strip()]
            for extra in range(1, 3):
                if idx - 1 + extra < len(lines):
                    nxt = lines[idx - 1 + extra].strip()
                    if not nxt or nxt.startswith("--") or DECL_RE.match(lines[idx - 1 + extra]):
                        break
                    sig_lines.append(nxt)
                    if ":=" in nxt:
                        break
            entries.append(
                {
                    "kind": kind,
                    "name": name,
                    "module": module,
                    "file": rel,
                    "line": idx,
                    "signature": " ".join(sig_lines)[:260],
                }
            )

    payload = {
        "generated_at": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
        "total_entries": len(entries),
        "theorem_count": sum(1 for e in entries if e["kind"] in ("theorem", "lemma")),
        "def_count": sum(1 for e in entries if e["kind"] not in ("theorem", "lemma")),
        "file_hashes": file_hashes,
        "entries": entries,
    }
    INDEX_PATH.parent.mkdir(parents=True, exist_ok=True)
    INDEX_PATH.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return payload


def cmd_build(_args: argparse.Namespace) -> int:
    payload = build_index()
    print(
        f"Indexed {payload['total_entries']} declarations "
        f"({payload['theorem_count']} theorems, {payload['def_count']} defs) -> {INDEX_PATH}"
    )
    return 0


def cmd_search(args: argparse.Namespace) -> int:
    if not INDEX_PATH.exists():
        build_index()
    data = json.loads(INDEX_PATH.read_text(encoding="utf-8"))
    q = args.query.strip().lower()
    q_toks = tokenize(q)
    scored: list[tuple[int, dict[str, Any]]] = []
    for e in data["entries"]:
        if args.theorems_only and e["kind"] not in ("theorem", "lemma"):
            continue
        hay = f"{e['name']} {e['module']} {e['signature']}".lower()
        score = 0
        if q in e["name"].lower():
            score += 10
        if q in hay:
            score += 4
        score += 2 * len(q_toks & tokenize(hay))
        if score > 0:
            scored.append((score, e))
    scored.sort(key=lambda x: (-x[0], x[1]["file"], x[1]["line"]))
    top = [e for _, e in scored[: args.limit]]
    if args.json:
        print(json.dumps(top, indent=2, ensure_ascii=False))
        return 0
    if not top:
        print(f"No matching lemmas for '{args.query}'.")
        return 0
    for e in top:
        print(f"[{e['kind']}] {e['module']}.{e['name']} ({e['file']}:{e['line']})")
        print(f"  {e['signature']}")
    return 0


def main() -> int:
    p = argparse.ArgumentParser(description="SilicaMine reusable lemma memory index")
    sub = p.add_subparsers(dest="cmd", required=True)
    p_b = sub.add_parser("build", help="Rebuild research/memory/lemma_index.json")
    p_b.set_defaults(func=cmd_build)

    p_s = sub.add_parser("search", help="Search verified lemmas/defs for prompt injection")
    p_s.add_argument("query")
    p_s.add_argument("--limit", type=int, default=12)
    p_s.add_argument("--theorems-only", action="store_true")
    p_s.add_argument("--json", action="store_true")
    p_s.set_defaults(func=cmd_search)

    args = p.parse_args()
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
