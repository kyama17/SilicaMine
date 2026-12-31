#!/usr/bin/env python3
"""Scratch fault-injection campaign for pinned prim_fifo_sync Secure=1 JSON.

Reuses the exact 140-cell 2-state evaluator from
scripts/crosscheck/prim-fifo-secure.py (stdlib only) and never edits the repo.
All results are written next to this script unless --out-dir is given.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import importlib.util
import json
import os
import platform
import random
import statistics
import sys
import time
from collections import Counter, defaultdict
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


def load_crosscheck(repo: Path):
    path = repo / "scripts/crosscheck/prim-fifo-secure.py"
    spec = importlib.util.spec_from_file_location("prim_fifo_secure_cc", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    repo = find_repo(args.repo)
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    cc = load_crosscheck(repo)
    json_path = repo / cc.JSON_PATH
    net = cc.Netlist(json_path)  # verifies pinned JSON SHA-256

    REG_FIELDS = [r[0] for r in cc.REGISTER_PINS]
    FIELD_IDX = {f: i for i, f in enumerate(REG_FIELDS)}
    FIELD_WIDTH = {r[0]: r[3] for r in cc.REGISTER_PINS}
    FIELD_TYPE = {r[0]: r[2] for r in cc.REGISTER_PINS}
    FIELD_ARST = {r[0]: r[4] for r in cc.REGISTER_PINS}
    FIELD_NAMES = {r[0]: r[1] for r in cc.REGISTER_PINS}
    FUNC_PORTS = ("wready", "rvalid", "rdata", "full", "depth")

    def field_category(field: str) -> str:
        if field.startswith("wptr") or field.startswith("rptr"):
            return field
        if field in ("wErr", "rErr"):
            return "error_flags"
        if field == "underRst":
            return "underRst"
        return "storage"

    def get_bit(state, field, bit):
        return (state[FIELD_IDX[field]] >> bit) & 1

    def set_bit(state, field, bit, value=0):
        lst = list(state)
        idx = FIELD_IDX[field]
        if value:
            lst[idx] |= (1 << bit)
        else:
            lst[idx] &= ~(1 << bit)
        return tuple(lst)

    def flip_bit(state, field, bit):
        lst = list(state)
        lst[FIELD_IDX[field]] ^= (1 << bit)
        return tuple(lst)

    def bits_list():
        out = []
        for f in REG_FIELDS:
            for b in range(FIELD_WIDTH[f]):
                out.append((f, b))
        return out

    def bit_label(field, bit):
        return f"{field}[{bit}]"

    def observe(net_obj, state, wvalid, wdata, rready, rst_n=1, clr=0):
        env = net_obj._eval_env(state, rst_n, wvalid, wdata, rready, clr)
        return net_obj._read_outputs(env)

    def apply_reset(net_obj, state, init_storage):
        # Clean reset cycle: rst=0, wvalid=0; storage is reset-less and held.
        _, nxt = net_obj.step((state[0], state[1], state[2], state[3],
                               state[4], state[5], state[6], init_storage),
                              0, 0, 0, 0)
        return nxt

    def golden_trace(net_obj, init_storage, inputs):
        """Returns (initial reset state, before_states, outputs, after_states)."""
        pre = (0, 0, 0, 0, 0, 0, 0, init_storage)
        st0 = apply_reset(net_obj, pre, init_storage)
        before, outputs, after = [], [], []
        st = st0
        for wvalid, wdata, rready in inputs:
            before.append(st)
            out, nxt = net_obj.step(st, 1, wvalid, wdata, rready, 0)
            outputs.append(out)
            after.append(nxt)
            st = nxt
        return st0, before, outputs, after

    def make_traces(quick: bool):
        traces = []

        def add(name, init_storage, cycles):
            if quick and name.startswith("directed_"):
                cycles = cycles[:8]
            traces.append({
                "name": name,
                "init_storage": init_storage,
                "inputs": [(int(wv), int(wd) & 0xFF, int(rr)) for wv, wd, rr in cycles],
            })

        # Directed 1: fill to full, backpressure, drain, then wrap once more.
        seq = []
        for i in range(4):
            seq.append((1, 0x10 + i, 0))
        for i in range(4):
            seq.append((1, 0x20 + i, 0))  # blocked while full (depth=2 -> 2 full)
        for i in range(6):
            seq.append((0, 0, 1))
        for i in range(8):
            seq.append((1, 0x30 + i, 1))
        add("directed_fill_full_drain", 0x0000, (seq * 2)[:24])

        # Directed 2: continuous simultaneous push/pop, all lanes and wraps.
        seq = []
        for i in range(24):
            seq.append((1, 0x80 + i, 1))
        add("directed_stream_both", 0xA55A, seq)

        # Directed 3: mostly empty with read attempts, sparse writes, stalls.
        seq = []
        for i in range(24):
            seq.append((1 if i % 7 == 0 else 0, 0x40 + i, 1 if i % 3 else 0))
        add("directed_sparse_underflow", 0xFFFF, seq)

        # Directed 4: alternating push-only then pop-only bursts, wrapping.
        seq = []
        for k in range(12):
            if k % 2 == 0:
                seq += [(1, 0x50 + k * 2, 0), (1, 0x51 + k * 2, 0)]
            else:
                seq += [(0, 0, 1), (0, 0, 1)]
        add("directed_bursts", 0x5AA5, seq[:24])

        # Deterministic random traces over reachable inputs.
        rng = random.Random(0x148)
        # Note: quick changes only smoke-run trace counts; full run always
        # consumes the same RNG stream from the start (deterministic seed).
        n_rand = 2 if quick else 24
        cycles_per_rand = 6 if quick else 16
        patterns = [0x0000, 0xFFFF, 0xA55A, 0x5AA5, 0x3C00, 0x00C3]
        for ti in range(n_rand):
            init_storage = (patterns[ti % len(patterns)] if ti < len(patterns)
                            else rng.randrange(1 << 16))
            p_w = rng.choice([0.35, 0.5, 0.65, 0.8])
            p_r = rng.choice([0.35, 0.5, 0.65, 0.8])
            seq = []
            for _ in range(cycles_per_rand):
                wv = 1 if rng.random() < p_w else 0
                rr = 1 if rng.random() < p_r else 0
                wd = rng.randrange(256)
                seq.append((wv, wd, rr))
            add(f"random_{ti:02d}_pw{p_w:.2f}_pr{p_r:.2f}", init_storage, seq)
        return traces

    traces = make_traces(args.quick)
    golden = {}
    # Fault-free separation checks and golden trajectories.
    ff_steps = 0
    ff_reset_fail = 0
    ff_model_fail = 0
    ff_invariant_fail = 0
    ff_err_fail = 0
    for tr in traces:
        st0, before, outputs, after = golden_trace(net, tr["init_storage"], tr["inputs"])
        # Clean reset state must match the hand model and be invariant-safe.
        want_reset = cc.secure_step((0, 0, 0, 0, 0, 0, 0, tr["init_storage"]),
                                    False, False, 0, False)
        if st0 != want_reset or st0[7] != tr["init_storage"]:
            ff_reset_fail += 1
        for i, (wv, wd, rr) in enumerate(tr["inputs"]):
            st = before[i]
            if not cc.invariant_ok(st):
                ff_invariant_fail += 1
            if outputs[i]["err"] != 0:
                ff_err_fail += 1
            # Fault-free netlist vs independent hand model / Gen projection.
            want = cc.secure_step(st, True, bool(wv), wd, bool(rr))
            g2 = cc.gen_step(cc.project_g(st), True, bool(wv), wd, bool(rr))
            if after[i] != want or cc.project_g(after[i]) != g2:
                ff_model_fail += 1
            if not cc.invariant_ok(after[i]):
                ff_invariant_fail += 1
            if cc.net_out_to_fifo(outputs[i]) != cc.gen_out(g2):
                ff_model_fail += 1
            ff_steps += 1
        golden[tr["name"]] = (st0, before, outputs, after)

    # Select injection cycles per trace.
    def injection_cycles(trace, kind, idx):
        L = len(trace["inputs"])
        if kind == "flip":
            return list(range(L))
        if kind.startswith("stuck"):
            if trace["name"].startswith("directed_"):
                return list(range(L))
            # Every 2nd cycle for random traces to bound runtime.
            return list(range(0, L, 2))
        return list(range(L))

    agg = defaultdict(lambda: {
        "runs": 0, "detected": 0, "err_flagged": 0,
        "functional_mismatch": 0, "silent_corruption": 0,
        "err_only": 0, "both_err_and_functional": 0,
        "state_diff": 0, "invariant_violated": 0,
        "silent_state_only": 0,
        "first_cycles": [], "horizons": [],
        "trace_detected": set(), "trace_runs": set(),
    })
    aggregate_summary = {
        "flip": Counter(), "stuck0": Counter(), "stuck1": Counter(),
        "arst_bitflip": Counter(), "spurious_reset": Counter(),
    }
    examples = []
    example_seen = set()
    undetected_examples = {}

    def run_flip_or_stuck(kind, field, bit, trace, t0):
        name = trace["name"]
        inputs = trace["inputs"]
        st0, before, gouts, gafter = golden[name]
        L = len(inputs)
        if kind == "flip":
            # Start from golden at cycle t0; inject flip on post-edge state.
            # Continue through the whole remaining horizon so err_flag /
            # invariant metrics are not truncated at first observation.
            st = before[t0]
            wv, wd, rr = inputs[t0]
            g_out = gouts[t0]
            _, nxt = net.step(st, 1, wv, wd, rr, 0)
            nxt = flip_bit(nxt, field, bit)
            f_out = observe(net, nxt, wv, wd, rr)
            first_det = t0 if f_out != g_out else None
            first_sig = sorted(k for k in f_out if f_out[k] != g_out[k]) if first_det is not None else []
            state_diff = nxt != gafter[t0]
            inv_bad = not cc.invariant_ok(nxt)
            err_flag = f_out["err"] != g_out["err"]
            func_mismatch = any(f_out[k] != g_out[k] for k in FUNC_PORTS)
            st = nxt
            for t in range(t0 + 1, L):
                wv, wd, rr = inputs[t]
                f_out, st = net.step(st, 1, wv, wd, rr, 0)
                g_out = gouts[t]
                if st != gafter[t]:
                    state_diff = True
                if not cc.invariant_ok(st):
                    inv_bad = True
                if f_out["err"] != g_out["err"]:
                    err_flag = True
                if any(f_out[k] != g_out[k] for k in FUNC_PORTS):
                    func_mismatch = True
                if first_det is None and f_out != g_out:
                    first_det = t
                    first_sig = sorted(k for k in f_out if f_out[k] != g_out[k])
            return {
                "detected": first_det is not None, "first_cycle": first_det,
                "first_signals": first_sig, "err_flag": err_flag,
                "func_mismatch": func_mismatch,
                "state_diff": state_diff, "inv_bad": inv_bad,
            }

        # Stuck-at value v from cycle t0 onward.
        v = 1 if kind == "stuck1" else 0
        st = set_bit(before[t0], field, bit, v)
        state_diff = st != before[t0]
        inv_bad = not cc.invariant_ok(st)
        detected = False
        first_det = None
        first_sig = []
        err_flag = False
        func_mismatch = False
        for t in range(t0, L):
            wv, wd, rr = inputs[t]
            # Run the gate-level step from the current forced state, then
            # re-impose the Q stuck-at value on the next state and observe.
            out, nxt = net.step(st, 1, wv, wd, rr, 0)
            nxt = set_bit(nxt, field, bit, v)
            f_out = observe(net, nxt, wv, wd, rr)
            g_out = gouts[t]
            if nxt != gafter[t]:
                state_diff = True
            if not cc.invariant_ok(nxt):
                inv_bad = True
            if f_out["err"] != g_out["err"]:
                err_flag = True
            if any(f_out[k] != g_out[k] for k in FUNC_PORTS):
                func_mismatch = True
            if not detected and f_out != g_out:
                detected = True
                first_det = t
                first_sig = sorted(k for k in f_out if f_out[k] != g_out[k])
            st = nxt
        return {
            "detected": detected, "first_cycle": first_det,
            "first_signals": first_sig, "err_flag": err_flag,
            "func_mismatch": func_mismatch,
            "state_diff": state_diff, "inv_bad": inv_bad,
        }

    def record_example(kind, field, bit, value, trace, t0, res, label=None):
        key = (kind, field, bit, value, trace["name"], t0)
        if res["detected"]:
            # Keep a bounded set of representative detected examples.
            ekey = ("det", kind, field, bit, value)
            if ekey in example_seen or len(examples) >= 120:
                return
            example_seen.add(ekey)
            examples.append({
                "kind": kind, "field": field, "bit": bit, "value": value,
                "trace": trace["name"], "inject_cycle": t0,
                "first_cycle": res["first_cycle"],
                "first_signals": res["first_signals"],
                "err_flag": res["err_flag"],
                "state_diff": res["state_diff"],
                "invariant_violated": res["inv_bad"],
                "trace_inputs": trace["inputs"],
                "golden_state_at_inject": list(golden[trace["name"]][1][t0]),
                "golden_outputs": golden[trace["name"]][2],
                "init_storage": trace["init_storage"],
            })
        else:
            # Keep at most one undetected example per (kind,field,bit,value)
            # and record count context separately.
            ekey = ("undet", kind, field, bit, value)
            if ekey not in undetected_examples:
                undetected_examples[ekey] = {
                    "kind": kind, "field": field, "bit": bit, "value": value,
                    "trace": trace["name"], "inject_cycle": t0,
                    "state_diff": res["state_diff"],
                    "invariant_violated": res["inv_bad"],
                    "err_flag": res["err_flag"],
                    "trace_inputs": trace["inputs"],
                    "golden_state_at_inject": list(golden[trace["name"]][1][t0]),
                    "golden_outputs": golden[trace["name"]][2],
                    "init_storage": trace["init_storage"],
                }

    def tally(kind, key, res, trace, t0, latency_cycle):
        a = agg[key]
        a["runs"] += 1
        a["horizons"].append(len(trace["inputs"]) if t0 < 0 else len(trace["inputs"]) - t0)
        if res["detected"]:
            a["detected"] += 1
            a["first_cycles"].append(latency_cycle)
            aggregate_summary[kind]["detected"] += 1
        if res["err_flag"]:
            a["err_flagged"] += 1
            aggregate_summary[kind]["err_flagged"] += 1
        fm = bool(res.get("func_mismatch", False))
        ef = bool(res["err_flag"])
        if fm:
            a["functional_mismatch"] += 1
            aggregate_summary[kind]["functional_mismatch"] += 1
        if fm and not ef:
            a["silent_corruption"] += 1
            aggregate_summary[kind]["silent_corruption"] += 1
        if ef and not fm:
            a["err_only"] += 1
            aggregate_summary[kind]["err_only"] += 1
        if ef and fm:
            a["both_err_and_functional"] += 1
            aggregate_summary[kind]["both_err_and_functional"] += 1
        if res["state_diff"]:
            a["state_diff"] += 1
            aggregate_summary[kind]["state_diff"] += 1
        if res["inv_bad"]:
            a["invariant_violated"] += 1
            aggregate_summary[kind]["invariant_violated"] += 1
        if (not res["detected"]) and (res["state_diff"] or res["inv_bad"]):
            a["silent_state_only"] += 1
        if res["detected"]:
            a["trace_detected"].add(trace["name"])
        a["trace_runs"].add(trace["name"])

    t_start = time.time()
    total_runs = 0
    for kind in ("flip", "stuck0", "stuck1"):
        for tr in traces:
            for t0 in injection_cycles(tr, kind, 0):
                for field, bit in bits_list():
                    res = run_flip_or_stuck(kind, field, bit, tr, t0)
                    total_runs += 1
                    value = (1 if kind == "stuck1" else 0) if kind != "flip" else None
                    key = (kind, field, bit, value)
                    tally(kind, key, res, tr, t0, (res["first_cycle"] - t0) if res["detected"] else None)
                    record_example(kind, field, bit, value, tr, t0, res)

    # Reset-value faults: invert one ARST_VALUE bit of each reset register.
    # (Storage has no ARST; 11 reset-value bits across 7 registers.)
    arst_runs = 0
    for field, bit in bits_list():
        if FIELD_ARST[field] is None:
            continue
        aw = FIELD_WIDTH[field]
        old_arst = FIELD_ARST[field]
        new_arst = old_arst ^ (1 << bit)
        fn = copy.deepcopy(net)
        fn.cells[FIELD_NAMES[field]]["parameters"]["ARST_VALUE"] = new_arst
        # Value = faulty ARST bit (inverse of the original reset bit).
        agg_key = ("arst_bitflip", field, bit, (new_arst >> bit) & 1)
        for tr in traces:
            st0, before, gouts, gafter = golden[tr["name"]]
            # Reset under the faulted ARST value, then same normal inputs.
            pre = (0, 0, 0, 0, 0, 0, 0, tr["init_storage"])
            _, st = fn.step(pre, 0, 0, 0, 0, 0)
            # Observe reset output vs golden reset output.
            reset_out_g = observe(net, st0, 0, 0, 0)
            reset_out_f = observe(fn, st, 0, 0, 0)
            detected = reset_out_f != reset_out_g
            first_det = -1 if detected else None
            first_sig = sorted(k for k in reset_out_f if reset_out_f[k] != reset_out_g[k]) if detected else []
            err_flag = reset_out_f["err"] != reset_out_g["err"]
            func_mismatch = any(reset_out_f[k] != reset_out_g[k] for k in FUNC_PORTS)
            state_diff = st != st0
            inv_bad = not cc.invariant_ok(st)
            st_cur = st
            for t, (wv, wd, rr) in enumerate(tr["inputs"]):
                out, nxt = fn.step(st_cur, 1, wv, wd, rr, 0)
                g_out = gouts[t]
                if nxt != gafter[t]:
                    state_diff = True
                if not cc.invariant_ok(nxt):
                    inv_bad = True
                if out["err"] != g_out["err"]:
                    err_flag = True
                if any(out[k] != g_out[k] for k in FUNC_PORTS):
                    func_mismatch = True
                if not detected and out != g_out:
                    detected = True
                    first_det = t
                    first_sig = sorted(k for k in out if out[k] != g_out[k])
                st_cur = nxt
            arst_runs += 1
            total_runs += 1
            res = {"detected": detected, "first_cycle": first_det,
                   "first_signals": first_sig, "err_flag": err_flag,
                   "func_mismatch": func_mismatch,
                   "state_diff": state_diff, "inv_bad": inv_bad}
            tally("arst_bitflip", agg_key, res, tr, -1, (first_det + 1) if detected else None)
            record_example("arst_bitflip", field, bit, (new_arst >> bit) & 1, tr, -1, res)

    # Spurious reset pulse: force rst_ni=0 for one cycle on pristine netlist.
    for tr in traces:
        st0, before, gouts, gafter = golden[tr["name"]]
        L = len(tr["inputs"])
        for t0 in range(L):
            st = before[t0]
            wv, wd, rr = tr["inputs"][t0]
            f_out, st = net.step(st, 0, wv, wd, rr, 0)
            g_out = gouts[t0]
            detected = f_out != g_out
            first_det = t0 if detected else None
            first_sig = sorted(k for k in f_out if f_out[k] != g_out[k]) if detected else []
            err_flag = f_out["err"] != g_out["err"]
            func_mismatch = any(f_out[k] != g_out[k] for k in FUNC_PORTS)
            state_diff = st != gafter[t0]
            inv_bad = not cc.invariant_ok(st)
            for t in range(t0 + 1, L):
                wv2, wd2, rr2 = tr["inputs"][t]
                f_out, st = net.step(st, 1, wv2, wd2, rr2, 0)
                g2 = gouts[t]
                if st != gafter[t]:
                    state_diff = True
                if not cc.invariant_ok(st):
                    inv_bad = True
                if f_out["err"] != g2["err"]:
                    err_flag = True
                if any(f_out[k] != g2[k] for k in FUNC_PORTS):
                    func_mismatch = True
                if not detected and f_out != g2:
                    detected = True
                    first_det = t
                    first_sig = sorted(k for k in f_out if f_out[k] != g2[k])
            total_runs += 1
            res = {"detected": detected, "first_cycle": first_det,
                   "first_signals": first_sig, "err_flag": err_flag,
                   "func_mismatch": func_mismatch,
                   "state_diff": state_diff, "inv_bad": inv_bad}
            tally("spurious_reset", ("spurious_reset", "rst_ni", 0, 0), res, tr, t0, (first_det - t0) if detected else None)
            record_example("spurious_reset", "rst_ni", 0, 0, tr, t0, res)

    elapsed = time.time() - t_start

    # Build per-fault rows.
    rows = []
    for (kind, field, bit, value), a in sorted(
            agg.items(), key=lambda kv: (str(kv[0][0]), str(kv[0][1]),
                                        kv[0][2], str(kv[0][3]))):
        runs = a["runs"]
        rows.append({
            "fault_class": kind,
            "field": field,
            "bit": bit,
            "label": bit_label(field, bit) if field != "rst_ni" else "rst_ni",
            "category": field_category(field) if field != "rst_ni" else "reset_control",
            "value": value,
            "runs": runs,
            "detected": a["detected"],
            "detection_rate": round(a["detected"] / runs, 6) if runs else 0.0,
            "err_flagged": a["err_flagged"],
            "err_flag_rate": round(a["err_flagged"] / runs, 6) if runs else 0.0,
            "functional_mismatch": a["functional_mismatch"],
            "functional_mismatch_rate": round(a["functional_mismatch"] / runs, 6) if runs else 0.0,
            "silent_corruption": a["silent_corruption"],
            "silent_corruption_rate": round(a["silent_corruption"] / runs, 6) if runs else 0.0,
            "err_only": a["err_only"],
            "both_err_and_functional": a["both_err_and_functional"],
            "state_diff": a["state_diff"],
            "invariant_violated": a["invariant_violated"],
            "silent_state_only": a["silent_state_only"],
            "median_first_latency": (statistics.median(a["first_cycles"])
                                     if a["first_cycles"] else None),
            "max_first_latency": (max(a["first_cycles"])
                                  if a["first_cycles"] else None),
            "traces_with_detection": len(a["trace_detected"]),
            "traces_tested": len(a["trace_runs"]),
        })

    # Summary by fault class and by category.
    by_class = {}
    for kind in ("flip", "stuck0", "stuck1", "arst_bitflip", "spurious_reset"):
        rows_k = [r for r in rows if r["fault_class"] == kind]
        runs = sum(r["runs"] for r in rows_k)
        det = sum(r["detected"] for r in rows_k)
        err = sum(r["err_flagged"] for r in rows_k)
        fm = sum(r["functional_mismatch"] for r in rows_k)
        sc = sum(r["silent_corruption"] for r in rows_k)
        eo = sum(r["err_only"] for r in rows_k)
        bf = sum(r["both_err_and_functional"] for r in rows_k)
        sd = sum(r["state_diff"] for r in rows_k)
        iv = sum(r["invariant_violated"] for r in rows_k)
        by_class[kind] = {
            "faults": len(rows_k), "runs": runs, "detected": det,
            "detection_rate": round(det / runs, 6) if runs else 0.0,
            "err_flagged": err,
            "err_flag_rate": round(err / runs, 6) if runs else 0.0,
            "functional_mismatch": fm,
            "silent_corruption": sc,
            "silent_corruption_rate": round(sc / runs, 6) if runs else 0.0,
            "err_only": eo,
            "both_err_and_functional": bf,
            "undetected": runs - det,
            "state_diff": sd, "invariant_violated": iv,
            "faults_with_zero_detection": sum(1 for r in rows_k if r["detected"] == 0),
            "faults_with_partial_detection": sum(1 for r in rows_k
                                                 if 0 < r["detected"] < r["runs"]),
        }

    by_category = {}
    for cat in ("wptrPri", "wptrSec", "rptrPri", "rptrSec",
                "error_flags", "underRst", "storage", "reset_control"):
        for kind in ("flip", "stuck0", "stuck1", "arst_bitflip", "spurious_reset"):
            rows_k = [r for r in rows if r["fault_class"] == kind and r["category"] == cat]
            if not rows_k:
                continue
            runs = sum(r["runs"] for r in rows_k)
            det = sum(r["detected"] for r in rows_k)
            by_category.setdefault(cat, {})[kind] = {
                "bits": len(rows_k), "runs": runs, "detected": det,
                "detection_rate": round(det / runs, 6) if runs else 0.0,
                "err_flagged": sum(r["err_flagged"] for r in rows_k),
                "functional_mismatch": sum(r["functional_mismatch"] for r in rows_k),
                "silent_corruption": sum(r["silent_corruption"] for r in rows_k),
                "invariant_violated": sum(r["invariant_violated"] for r in rows_k),
            }

    # Undetected summaries by fault class/field/bit/value.
    undetected_summary = []
    for (kind, field, bit, value), a in sorted(
            agg.items(), key=lambda kv: (str(kv[0][0]), str(kv[0][1]),
                                        kv[0][2], str(kv[0][3]))):
        if a["runs"] - a["detected"] > 0:
            undetected_summary.append({
                "fault_class": kind, "field": field, "bit": bit,
                "label": bit_label(field, bit) if field != "rst_ni" else "rst_ni",
                "value": value,
                "undetected_runs": a["runs"] - a["detected"],
                "runs": a["runs"],
                "undetected_fraction": round((a["runs"] - a["detected"]) / a["runs"], 6),
                "silent_state_only": a["silent_state_only"],
            })
    undetected_summary.sort(key=lambda x: (-x["undetected_fraction"], x["label"]))

    def row_of(kind, field, bit, value=None):
        for r in rows:
            if (r["fault_class"], r["field"], r["bit"]) == (kind, field, bit):
                if value is None or r["value"] == value:
                    return r
        return None

    # Controls / acceptance-oriented assertions.
    primary_row = row_of("flip", "wptrPri", 0)
    secondary_row = row_of("flip", "wptrSec", 0)
    err_stuck0_row = row_of("stuck0", "wErr", 0, 0)
    expected_matrix = [("flip", 27), ("stuck0", 27), ("stuck1", 27),
                       ("arst_bitflip", 11), ("spurious_reset", 1)]
    class_counts = {k: sum(1 for r in rows if r["fault_class"] == k)
                    for k, _ in expected_matrix}
    ff_pass = (ff_reset_fail == 0 and ff_model_fail == 0 and
               ff_invariant_fail == 0 and ff_err_fail == 0)
    controls = {
        "negative_fault_free_zero_detections": {
            "pass": bool(ff_pass),
            "detail": {"normal_steps_checked": ff_steps,
                       "reset_state_mismatches": ff_reset_fail,
                       "hand_model_gen_mismatches": ff_model_fail,
                       "invariant_violations": ff_invariant_fail,
                       "err_o_nonzero": ff_err_fail},
        },
        "positive_known_primary_flip_detected": {
            "pass": bool(primary_row and primary_row["detected"] > 0),
            "detail": {"fault": "flip wptrPri[0]",
                       "detected": primary_row["detected"] if primary_row else 0,
                       "runs": primary_row["runs"] if primary_row else 0,
                       "rate": primary_row["detection_rate"] if primary_row else 0.0},
        },
        "known_secondary_flip_detected_in_some_traces": {
            "pass": bool(secondary_row and secondary_row["detected"] > 0),
            "detail": {"fault": "flip wptrSec[0]",
                       "detected": secondary_row["detected"] if secondary_row else 0,
                       "runs": secondary_row["runs"] if secondary_row else 0},
        },
        "known_error_flag_stuck0_undetected_negative_control": {
            "pass": bool(err_stuck0_row and err_stuck0_row["detected"] == 0),
            "detail": {"fault": "stuck0 wErr[0]",
                       "detected": err_stuck0_row["detected"] if err_stuck0_row else None,
                       "runs": err_stuck0_row["runs"] if err_stuck0_row else None},
        },
        "complete_fault_matrix": {
            "pass": bool(len(rows) == 93 and all(
                class_counts[k] == n for k, n in expected_matrix)),
            "detail": {"rows": len(rows), "class_counts": class_counts,
                       "expected": {k: n for k, n in expected_matrix}},
        },
    }
    failures = [name for name, c in controls.items() if not c["pass"]]
    if total_runs <= 0:
        failures.append("no_fault_runs")

    script_path = Path(__file__).resolve()
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    json_path_abs = repo / cc.JSON_PATH
    crosscheck_path = repo / "scripts/crosscheck/prim-fifo-secure.py"

    fault_models = [
        "flip: single-bit transient upset on a register Q bit at the post-edge state of injection cycle t0 (persists until normal next-state overwrite); injections at every normal cycle",
        "stuck0/stuck1: single register Q bit permanently forced to 0/1 from cycle t0 onward (forced in the state before the t0 edge and after every subsequent edge; an ARST reset cannot clear it); injections at every directed-trace cycle and every 2nd random-trace cycle",
        "arst_bitflip: one bit of an $adff register ARST_VALUE inverted permanently (reset-value fault); applied during the initial clean reset (rst_ni=0) and observed through the same reset-deasserted normal trace",
        "spurious_reset: force rst_ni=0 for one edge at normal cycle t0 on the pristine netlist while that cycle's inputs are held (mid-stream reset caveat); aggregated separately from register-bit faults",
    ]
    detection_definitions = {
        "projection_trajectory": "clean reset with arbitrary reset-less initial storage, then reset-deasserted normal cycles with clr_i=0; mid-stream reset is only the separate spurious_reset class",
        "observation_convention": "synchronous pre-edge input -> edge updates state -> outputs observed from updated state with held input, matching scripts/crosscheck/prim-fifo-secure.py::Netlist.step",
        "observable_detected": "any of the 6 output ports (wready,rvalid,rdata,full,depth,err) differs from the fault-free golden trajectory at any cycle within the remaining trace horizon (including injection cycle; ARST faults also compare the reset-cycle output)",
        "err_o_flag": "output port err (err_o) differs from golden at any cycle; golden err_o is always 0 on fault-free trajectories",
        "functional_output_mismatch": "any of the 5 functional output ports (wready,rvalid,rdata,full,depth) differs from golden at any cycle",
        "silent_corruption": "functional_output_mismatch is true while err_o_flag is false over the entire remaining horizon (err remained 0 despite wrong functional output)",
        "err_only": "err_o_flag is true while functional_output_mismatch is false",
        "both_err_and_functional": "both err_o_flag and functional_output_mismatch are true (independent flags, can both be counted)",
        "undetected": "observable_detected is false over the remaining horizon; state_diff/invariant_violated diagnostics may still be true",
        "state_diff": "internal 8-register state tuple differs from golden at any cycle after injection",
        "invariant_violated": "crosscheck invariant (wpri+wsec==3 and rpri+rsec==3 and wErr==0 and rErr==0) fails at any cycle",
    }
    config = {
        "probe_id": "fault-secure",
        "seed": 0x148,
        "seed_hex": "0x148",
        "clr_i": 0,
        "quick": bool(args.quick),
        "traces_count": len(traces),
        "trace_cycles": sum(len(t["inputs"]) for t in traces),
        "injection_schedule": {
            "flip": "all cycles of all traces, all 27 register bits",
            "stuck0_stuck1": "all cycles of directed traces + every 2nd cycle (0,2,...) of random traces, all 27 register bits",
            "arst_bitflip": "once per trace at clean reset, all 11 ARST_VALUE bits of the 7 $adff registers",
            "spurious_reset": "every cycle of all traces, one forced reset cycle",
        },
        "initial_storage": "explicit per trace (reset-less $dff held through clean reset); patterns + fixed-seed random in traces",
        "traces": [
            {
                "name": t["name"],
                "init_storage": t["init_storage"],
                "cycles": len(t["inputs"]),
                "inputs_sha256": hashlib.sha256(
                    json.dumps(t["inputs"], separators=(",", ":")).encode()
                ).hexdigest(),
                "inputs": t["inputs"],
            }
            for t in traces
        ],
        "fault_models": fault_models,
        "detection_definitions": detection_definitions,
    }
    payload = {
        "meta": {
            "probe_id": "fault-secure",
            "json_path": cc.JSON_PATH,
            "json_sha256": cc.JSON_SHA256,
            "json_size": json_path_abs.stat().st_size,
            "crosscheck_path": "scripts/crosscheck/prim-fifo-secure.py",
            "crosscheck_sha256": hashlib.sha256(crosscheck_path.read_bytes()).hexdigest(),
            "crosscheck_size": crosscheck_path.stat().st_size,
            "script_path": script_path.name,
            "script_sha256": script_sha,
            "seed": 0x148,
            "seed_hex": "0x148",
            "traces": len(traces),
            "trace_cycles": sum(len(t["inputs"]) for t in traces),
            "total_fault_runs": total_runs,
            "quick": bool(args.quick),
            "tool_versions": {
                "python": platform.python_version(),
                "implementation": platform.python_implementation(),
                "platform": platform.platform(),
            },
            "fault_models": fault_models,
            "clr_setting": "clr_i=0 throughout main campaign (contract scope)",
        },
        "config": config,
        "detection_definitions": detection_definitions,
        "controls": controls,
        "failures": failures,
        "fault_free_separation": {
            "traces": len(traces),
            "normal_steps_checked": ff_steps,
            "reset_state_mismatches": ff_reset_fail,
            "hand_model_gen_mismatches": ff_model_fail,
            "invariant_violations": ff_invariant_fail,
            "err_o_nonzero": ff_err_fail,
            "pass": bool(ff_pass),
        },
        "by_class": by_class,
        "by_category": by_category,
        "rows": rows,
        "undetected_summary": undetected_summary,
        "examples": examples,
        "undetected_examples": list(undetected_examples.values()),
    }
    (out_dir / "results.json").write_text(
        json.dumps(payload, indent=2, sort_keys=False) + "\n", encoding="utf-8")
    # Flat CSV for quick inspection.
    import csv
    with (out_dir / "fault_summary.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
        w.writeheader()
        w.writerows(rows)

    print(json.dumps({
        "out_dir": str(out_dir),
        "elapsed_seconds": round(elapsed, 2),
        "traces": len(traces),
        "trace_cycles": sum(len(t["inputs"]) for t in traces),
        "total_fault_runs": total_runs,
        "fault_free": payload["fault_free_separation"],
        "controls": controls,
        "failures": failures,
        "by_class": by_class,
    }, indent=2))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
