#!/usr/bin/env python3
"""Stage 2/3 of the loop: functional-difference and spec-survival filters.

A mutant is interesting only when

1. it differs from the pinned original netlist on some concrete trace
   (`neq`), and
2. it still satisfies *every* observable theorem of the current Lean spec on
   reachable states (`survives`).

"Spec" here is the Python mirror of the frozen `toRtl`, `primFifoInv`,
`rtlFifoStep 1` and `FifoOutput` (the same mirror the G4 cross-check uses).
A mutation that only changes raw `full_o`/`depth_o`/`err_o` is a real blind
spot, but a *documented* one; it is tagged `known=True` so the scorer can
separate it from a newly exposed one.  The loop's output is a candidate, not
the theorem: only the Lean kernel accepts the new theorem.
"""

from __future__ import annotations

import itertools
import json
from pathlib import Path
from typing import Any

from netlist_eval import (DEPTH, Netlist, abstract_out, abstract_step, decode,
                          reachable)

EXPOSED = ("wready", "rvalid", "rdata")
RAW = ("full", "depth", "err")
STATE_KEYS = ("head", "tail", "count", "mem")


def abstract_match(decoded: dict[str, Any], exp: dict[str, Any]) -> bool:
    """Compare only the abstract state; `decode` also carries `underRst`."""
    return all(decoded[k] == exp[k] for k in STATE_KEYS)


def out_match(out: dict[str, int], exp: dict[str, int | None]) -> bool:
    return all(out[k] == (0 if exp[k] is None else exp[k]) for k in EXPOSED)


def under_ok(nxt: tuple[int, int, int, int], rst: int) -> bool:
    """Mirror of the generated step: a deasserted reset always clears underRst.

    Frozen `primFifo_reset` / `primFifo_warmup` and the generated step make
    this an observable theorem, so a mutant that keeps underRst high after a
    non-reset edge is killed even though `FifoOutput` itself omits the flag.
    """
    return rst == 0 or nxt[2] == 0


def cases() -> list[dict[str, Any]]:
    """The finite, deterministic control space of the 2-bit FIFO image."""
    out: list[dict[str, Any]] = []
    states = itertools.product(range(4), range(4), (0, 1), (0x0000, 0x2211, 0xA55A))
    inputs = ((1, 0), (1, 1))  # rst_n fixed below; padded for clarity
    for w, r, under, storage in states:
        for rst_n, (wv, rr), wd in itertools.product(
                (1, 0), itertools.product((0, 1), repeat=2), (0x00, 0x5A, 0xFF)):
            out.append({"state": (w, r, under, storage), "rst": rst_n,
                        "wvalid": wv, "rready": rr, "wdata": wd})
    del inputs
    return out


def _step(net: Netlist, c: dict[str, Any]):
    return net.step(c["state"], c["rst"], c["wvalid"], c["wdata"], c["rready"])


def _trace_key(c: dict[str, Any]) -> str:
    w, r, u, s = c["state"]
    return (f"w={w},r={r},under={u},storage=0x{s:04x},rst={c['rst']},"
            f"wvalid={c['wvalid']},rready={c['rready']},wdata=0x{c['wdata']:02x}")


def evaluate(source: Path, manifest: list[dict[str, Any]]) -> dict[str, Any]:
    """Return a report with one record per mutant and baseline cross-checks."""
    baseline = Netlist.load(source)
    cs = cases()
    baseline_ok = True
    for c in cs:
        if not reachable(c["state"]) or c["rst"] != 1:
            continue
        d = decode(c["state"])
        out, nxt = _step(baseline, c)
        exp_out, exp_next = abstract_out(d), abstract_step(d, c["wvalid"], c["wdata"], c["rready"])
        if (not out_match(out, exp_out) or not abstract_match(decode(nxt), exp_next)
                or not under_ok(nxt, c["rst"])):
            baseline_ok = False
            break

    records: list[dict[str, Any]] = []
    for m in manifest:
        try:
            mutant = Netlist.load(Path(m["file"]))
        except (ValueError, KeyError, StopIteration) as exc:
            records.append({**m, "valid": False, "reason": f"unevaluable: {exc}"})
            continue
        neq = reach_neq = killed = 0
        channels: set[str] = set()
        witness: str | None = None
        reach_witness: str | None = None
        for c in cs:
            try:
                want_out, want_nxt = _step(baseline, c)
                got_out, got_nxt = _step(mutant, c)
            except (ValueError, KeyError) as exc:
                records.append({**m, "valid": False, "reason": f"eval failed: {exc}"})
                break
            changed = [k for k in ("wready", "rvalid", "rdata", "full", "depth", "err")
                       if got_out[k] != want_out[k]]
            changed += [f"next_{k}" for k, a, b in zip(
                ("wptr", "rptr", "under", "mem"), want_nxt, got_nxt) if a != b]
            if changed:
                neq += 1
                channels.update(changed)
                if witness is None:
                    witness = _trace_key(c)
            if reachable(c["state"]) and c["rst"] == 1:
                d = decode(c["state"])
                exp_out = abstract_out(d)
                exp_next = abstract_step(d, c["wvalid"], c["wdata"], c["rready"])
                mismatch = (not out_match(got_out, exp_out)
                            or not abstract_match(decode(got_nxt), exp_next)
                            or not under_ok(got_nxt, c["rst"]))
                if changed:
                    reach_neq += 1
                    if reach_witness is None:
                        reach_witness = _trace_key(c)
                if mismatch:
                    killed += 1
        else:
            blindspot = bool(neq) and killed == 0 and reach_neq > 0
            known = bool(blindspot) and channels <= set(RAW)
            records.append({**m, "valid": True, "cases": len(cs),
                            "neq": neq, "reachable_neq": reach_neq,
                            "spec_mismatches": killed,
                            "survives": bool(neq) and killed == 0,
                            "blindspot": blindspot, "known": known,
                            "channels": sorted(channels),
                            "witness": witness, "reachable_witness": reach_witness})
    return {"source": str(source), "sha256_source": m_sha(source),
            "baseline_satisfies_spec": baseline_ok, "cases_per_mutant": len(cs),
            "records": records}


def m_sha(path: Path) -> str:
    import hashlib
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    import argparse
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", required=True, type=Path)
    ap.add_argument("--manifest", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    a = ap.parse_args()
    report = evaluate(a.source, json.loads(a.manifest.read_text()))
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(json.dumps(report, indent=2) + "\n")
    print(f"baseline_ok={report['baseline_satisfies_spec']} "
          f"survivors={sum(r.get('survives', False) for r in report['records'])} "
          f"blindspots={sum(r.get('blindspot', False) for r in report['records'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
