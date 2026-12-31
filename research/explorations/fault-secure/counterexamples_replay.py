#!/usr/bin/env python3
"""Replay selected fault-campaign examples cycle by cycle (scratch only)."""
from __future__ import annotations

import argparse
import copy
import importlib.util
import json
import os
import sys
from pathlib import Path


def find_repo(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    here = Path(__file__).resolve().parent
    for cand in [here, *here.parents]:
        if (cand / "scripts/crosscheck/prim-fifo-secure.py").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing "
        "scripts/crosscheck/prim-fifo-secure.py; pass --repo or set SILICAMINE_REPO")


def load_cc(repo: Path):
    spec = importlib.util.spec_from_file_location(
        "prim_fifo_secure_cc", repo / "scripts/crosscheck/prim-fifo-secure.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--results", type=Path, required=True)
    ap.add_argument("--out-dir", type=Path, default=None)
    ap.add_argument("--repo", type=Path, default=None)
    args = ap.parse_args()
    repo = find_repo(args.repo)
    res = json.loads(args.results.read_text(encoding="utf-8"))
    out_dir = args.out_dir or args.results.parent
    cc = load_cc(repo)
    net = cc.Netlist(repo / cc.JSON_PATH)
    R = cc.REGISTER_PINS
    IDX = {r[0]: i for i, r in enumerate(R)}
    WIDTH = {r[0]: r[3] for r in R}
    NAME = {r[0]: r[1] for r in R}
    ARST = {r[0]: r[4] for r in R}

    def observe(n, st, wv, wd, rr, rst_n=1):
        env = n._eval_env(st, rst_n, wv, wd, rr, 0)
        return n._read_outputs(env)

    def clean_reset(n, init_storage):
        _, st = n.step((0, 0, 0, 0, 0, 0, 0, init_storage), 0, 0, 0, 0, 0)
        return st

    def set_bit(st, field, bit, val):
        lst = list(st)
        i = IDX[field]
        if val:
            lst[i] |= 1 << bit
        else:
            lst[i] &= ~(1 << bit)
        return tuple(lst)

    def flip_bit(st, field, bit):
        lst = list(st)
        lst[IDX[field]] ^= 1 << bit
        return tuple(lst)

    def state_words(st):
        return {f: (f"{st[IDX[f]]:0{WIDTH[f]}b}" if WIDTH[f] > 1 else str(st[IDX[f]]))
                for f, *_ in R}

    def replay(ex):
        inputs = [tuple(x) for x in ex["trace_inputs"]]
        init_storage = ex["init_storage"]
        kind, field, bit, value = ex["kind"], ex["field"], ex["bit"], ex["value"]
        t0 = ex["inject_cycle"]
        L = len(inputs)

        # golden trajectory
        stg = clean_reset(net, init_storage)
        gstates, gouts = [], []
        for wv, wd, rr in inputs:
            out, stg = net.step(stg, 1, wv, wd, rr, 0)
            gouts.append(out)
            gstates.append(stg)

        # faulty trajectory
        rows = []
        if kind == "arst_bitflip":
            fn = copy.deepcopy(net)
            fn.cells[NAME[field]]["parameters"]["ARST_VALUE"] = (
                ARST[field] ^ (1 << bit))
            st_reset = clean_reset(fn, init_storage)
            st = st_reset
            for i, (wv, wd, rr) in enumerate(inputs):
                out, st = fn.step(st, 1, wv, wd, rr, 0)
                rows.append((i, out, st))
            reset_out = observe(fn, st_reset, 0, 0, 0)
            reset_out_g = observe(net, clean_reset(net, init_storage), 0, 0, 0)
        elif kind == "spurious_reset":
            st = clean_reset(net, init_storage)
            for i, (wv, wd, rr) in enumerate(inputs):
                rst_n = 0 if i == t0 else 1
                out, st = net.step(st, rst_n, wv, wd, rr, 0)
                rows.append((i, out, st))
            reset_out = reset_out_g = None
        else:
            st = clean_reset(net, init_storage)
            for i, (wv, wd, rr) in enumerate(inputs):
                if i < t0:
                    out, st = net.step(st, 1, wv, wd, rr, 0)
                elif kind == "flip":
                    if i == t0:
                        _, nxt = net.step(st, 1, wv, wd, rr, 0)
                        nxt = flip_bit(nxt, field, bit)
                        st = nxt
                        out = observe(net, st, wv, wd, rr)
                    else:
                        out, st = net.step(st, 1, wv, wd, rr, 0)
                elif kind in ("stuck0", "stuck1"):
                    if i == t0:
                        st = set_bit(st, field, bit, 1 if kind == "stuck1" else 0)
                    out, nxt = net.step(st, 1, wv, wd, rr, 0)
                    st = set_bit(nxt, field, bit, 1 if kind == "stuck1" else 0)
                    out = observe(net, st, wv, wd, rr)
                else:
                    raise SystemExit(f"unknown kind {kind}")
                rows.append((i, out, st))
            reset_out = reset_out_g = None

        cycles = []
        for i, (wv, wd, rr) in enumerate(inputs):
            _, out, st = rows[i]
            g = gouts[i]
            mism = sorted(k for k in out if out[k] != g[k])
            cycles.append({
                "cycle": i,
                "input": {"wvalid": wv, "wdata": wd, "rready": rr},
                "golden_state": state_words(gstates[i]),
                "golden_out": g,
                "faulty_state": state_words(st),
                "faulty_out": out,
                "mismatch_ports": mism,
                "invariant_ok": cc.invariant_ok(st),
            })
        # Independently recompute detected/first_cycle/first_signals from the
        # replayed trajectory and compare with the stored example metadata.
        reset_mismatch = (kind == "arst_bitflip" and reset_out != reset_out_g)
        recomputed_first = None
        recomputed_signals = None
        if reset_mismatch:
            recomputed_first = -1
            recomputed_signals = sorted(
                k for k in reset_out if reset_out[k] != reset_out_g[k])
        else:
            for cyc in cycles:
                if cyc["mismatch_ports"]:
                    recomputed_first = cyc["cycle"]
                    recomputed_signals = cyc["mismatch_ports"]
                    break
        expected_first = ex.get("first_cycle")
        expected_signals = ex.get("first_signals")
        if expected_signals is not None:
            expected_signals = sorted(expected_signals)
        matches_example = (recomputed_first == expected_first and
                           recomputed_signals == expected_signals)
        return {
            "kind": kind, "field": field, "bit": bit, "value": value,
            "trace": ex["trace"], "inject_cycle": t0,
            "init_storage": init_storage,
            "detected": recomputed_first is not None,
            "first_cycle": recomputed_first,
            "first_signals": recomputed_signals,
            "example_first_cycle": expected_first,
            "example_first_signals": expected_signals,
            "replay_matches_example": matches_example,
            "state_diff": ex.get("state_diff"),
            "invariant_violated": ex.get("invariant_violated"),
            "reset_out_faulty": reset_out,
            "reset_out_golden": reset_out_g,
            "cycles": cycles,
        }

    all_examples = res.get("examples", []) + res.get("undetected_examples", [])
    wanted = [
        ("flip", "wptrPri", 0, None, True),
        ("flip", "wptrSec", 0, None, True),
        ("flip", "storage", 5, None, None),
        ("stuck0", "wErr", 0, 0, False),
        ("stuck1", "underRst", 0, 1, True),
        ("arst_bitflip", "wptrPri", 0, 1, True),
        ("spurious_reset", "rst_ni", 0, 0, True),
    ]
    out = []
    used = set()
    for kind, field, bit, value, want_det in wanted:
        cands = [e for e in all_examples
                 if e.get("kind") == kind and e.get("field") == field
                 and e.get("bit") == bit and e.get("value") == value]
        if want_det is not None:
            cands2 = [e for e in cands
                      if (e.get("first_cycle") is not None) == want_det]
            if cands2:
                cands = cands2
        if not cands:
            continue
        # Prefer a short trace with a visible mismatch or explicit undetected.
        cands.sort(key=lambda e: (not (e.get("first_cycle") is not None) if want_det else e.get("first_cycle") is not None, len(e["trace_inputs"])))
        ex = cands[0]
        key = (kind, field, bit, value, ex["trace"], ex["inject_cycle"])
        if key in used:
            continue
        used.add(key)
        out.append(replay(ex))

    (out_dir / "counterexamples.json").write_text(
        json.dumps(out, indent=2) + "\n", encoding="utf-8")

    # Compact markdown.
    lines = ["# Counterexample replays", ""]
    for c in out:
        lines.append(f"## {c['kind']} {c['field']}[{c['bit']}] value={c['value']} "
                     f"(trace `{c['trace']}`, inject cycle {c['inject_cycle']})")
        lines.append("")
        lines.append(f"- detected={c.get('first_cycle') is not None}, "
                     f"first_cycle={c.get('first_cycle')}, "
                     f"first_signals={c.get('first_signals')}, "
                     f"replay_matches_example={c.get('replay_matches_example')}, "
                     f"err_invariant_violated={c.get('invariant_violated')}")
        lines.append("")
        lines.append("| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |")
        lines.append("|---|---|---|---|---|---|---|---|")
        # Show window: injection - 1 through first detection + 2 (or end),
        # capped at 10 rows.
        t0 = c["inject_cycle"]
        fc = c["first_cycle"]
        end = (fc + 2 if fc is not None else len(c["cycles"]) - 1)
        start = max(0, t0 - 1) if t0 >= 0 else 0
        idxs = list(range(start, min(len(c["cycles"]), end + 1)))
        if len(idxs) > 10:
            idxs = idxs[:6] + idxs[-4:]
        prev = None
        for i in idxs:
            if prev is not None and i != prev + 1:
                lines.append("| … | | | | | | | |")
            prev = i
            cyc = c["cycles"][i]
            inp = cyc["input"]
            gs = cyc["golden_state"]
            fs = cyc["faulty_state"]
            def fmt(s):
                return f"{s['wptrPri']}|{s['wptrSec']}|{s['rptrPri']}|{s['rptrSec']}|{s['wErr']}|{s['rErr']}|{s['underRst']}|0x{s['storage']:X}" if isinstance(s['storage'], str) else s
            st_short = lambda s: f"{s['wptrPri']}{s['wptrSec']}/{s['rptrPri']}{s['rptrSec']}{s['wErr']}{s['rErr']}{s['underRst']}/{s['storage']}"
            def fo(o):
                return f"{o['wready']},{o['rvalid']},{o['rdata']:02X},{o['full']},{o['depth']},{o['err']}"
            lines.append(
                f"| {cyc['cycle']} | ({inp['wvalid']},{inp['wdata']:02X},{inp['rready']}) | "
                f"`{st_short(gs)}` | `{fo(cyc['golden_out'])}` | "
                f"`{st_short(fs)}` | `{fo(cyc['faulty_out'])}` | "
                f"{','.join(cyc['mismatch_ports'])} | {cyc['invariant_ok']} |")
        lines.append("")
    (out_dir / "counterexamples.md").write_text("\n".join(lines), encoding="utf-8")
    bad = [c for c in out if not c["replay_matches_example"]]
    if bad:
        for c in bad:
            print(
                "ERROR replay mismatch: "
                f"{c['kind']} {c['field']}[{c['bit']}] trace={c['trace']} "
                f"inject={c['inject_cycle']} recomputed_first={c['first_cycle']} "
                f"example_first={c['example_first_cycle']} "
                f"recomputed_signals={c['first_signals']} "
                f"example_signals={c['example_first_signals']}",
                file=sys.stderr)
        return 1
    print(f"wrote {len(out)} counterexamples to {out_dir} (all replay checks matched)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
