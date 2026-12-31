#!/usr/bin/env python3
"""X/4-state differential fuzzing probe for sync_fifo and rr_arbiter (T-013 probe4).

Read-only pins rtl/sync_fifo.sv, rtl/rr_arbiter.sv and the existing crosscheck
models scripts/crosscheck/sync-fifo-rtl.py and rtl-arbiter.py.  Generates a
fixed-seed set of directed/random 2-state and X-injected traces, simulates them
with Icarus Verilog 12.0, and compares outputs against the imported crosscheck
golden models (2-state) and a documented 4-state X-aware extension.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

SEED = 0x5EED2026
FIFO_DEPTH = 4
FIFO_WIDTH = 32
ARB_N = 4
DEFAULT_TIMEOUT_S = 10

DETECTION_DEFINITIONS = {
    "observation_convention": (
        "For each cycle: inputs are applied (including 4-state x), one clock "
        "pulse is issued, and the post-edge outputs are sampled after NBA "
        "settling; the oracle state is updated by the same inputs before "
        "comparison (post-edge synchronous observation)."),
    "fifo_fields": (
        "in_ready and out_valid are compared exactly as 2-state strings; "
        "out_data is compared as an exact 4-state 32-bit string only when "
        "both expected and actual out_valid are '1'. Uninitialized/stale "
        "out_data while out_valid='0' is ignored."),
    "arbiter_fields": "grant is compared exactly as a 4-state 4-bit string.",
    "x_semantics": (
        "Verilog/Icarus semantics modeled explicitly: if(X) takes the false "
        "branch, so FIFO push = in_valid & in_ready updates mem/tail only "
        "when the 4-state AND is exactly '1'; pop = out_ready & out_valid "
        "updates head only when exactly '1'. unique case({push,pop}) matches "
        "only exact 2'b10/2'b01 for count +/-1; if either handshake is X the "
        "count holds (default), even if the other is known 1 and its "
        "mem/head/tail update fires; observed directly in Icarus and modeled. "
        "X differences were discovered during trace development and folded "
        "into this documented oracle, not hidden. "
        "FIFO memory starts uninitialized ('x') and stores 4-state data bits "
        "verbatim; an X in control does not advance pointers/write memory. "
        "Arbiter scans req bits treating X as not-1 (the if condition is "
        "false); a known 1 still wins and X never appears in grant from the "
        "scan. X is injected on data/handshake/req inputs only; reset is "
        "always kept known (0 or 1) and X on reset is out of scope."),
    "oracle_2state": (
        "Imported from the existing read-only crosscheck scripts: "
        "scripts/crosscheck/sync-fifo-rtl.py RtlFifo uses the same wrap/count "
        "update; scripts/crosscheck/rtl-arbiter.py step/scan is the registered "
        "cyclic scan. Reset handling in the oracle follows the RTL: clear "
        "pointers/count (FIFO) or ptr/grant (arbiter), preserving reset-less "
        "FIFO memory."),
    "oracle_4state_extension": (
        "A 4-state oracle implements the same transitions over 0/1/x strings; "
        "on all 2-state traces it is cross-checked against the imported "
        "crosscheck models at every cycle. It is a documented extension, not "
        "part of the original crosscheck scripts."),
    "mismatch_classification": (
        "pass = no mismatch; functional_mismatch = mismatch on a known-input "
        "2-state trace where the oracle is the existing crosscheck model; "
        "x_mismatch = mismatch on an X-injected trace vs the documented "
        "4-state semantics; tool_error/timeout/unsupported = simulator failed, "
        "timed out, or output could not be parsed; none of these are pass."),
    "x_sources": (
        "X is injected on FIFO in_data bits, FIFO in_valid/out_ready, and "
        "arbiter req bits. Reset (rst_n) is never X. FIFO memory starts "
        "uninitialized X and retains stale X until overwritten."),
    "x_propagation": (
        "X data bits are stored and returned verbatim as X in out_data when "
        "out_valid=1. X handshake controls follow the documented Icarus "
        "if/case behavior (controlled state update; no X is invented on "
        "in_ready/out_valid). Arbiter req X bits are treated as not-1 and "
        "never propagate X into registered grant. X is not ignored or "
        "silently coerced to 0 in oracle inputs or outputs."),
    "x_comparison_rules": (
        "Exact 4-state string equality (zero/non-zero/X must match exactly; "
        "X matches only X, never 0/1). FIFO out_data is compared only when "
        "out_valid=1 and is explicitly marked ignored (None) when out_valid=0; "
        "known-X (output must be X) and ignored fields are distinct."),
    "x_output_counting": (
        "x_output_cycles_any_port counts cycles where ANY output token contains "
        "x, including FIFO out_data=x while out_valid=0 (uninitialized/stale "
        "memory that is NOT compared). x_output_cycles_compared_fields counts "
        "cycles where an x appears in a field actually subject to comparison "
        "(FIFO in_ready/out_valid always, out_data only when both out_valid=1; "
        "arbiter grant). x_output_data_ignored_x_cycles counts cycles with x "
        "only in ignored out_data while out_valid=0. The two are deliberately "
        "separate so ignored data X is not misread as compared X."),
    "covered_x_definitions": (
        "covered: initial reset + X on data (single/multi/all bits), X on "
        "in_valid, X on out_ready, both handshake X, X data pushed then read, "
        "reset preserving stale memory, arbiter X on single/multiple/all req "
        "bits and x around known winners. Not covered: X/Z on rst_n, Z/tristate "
        "drives, X on clock, non-default parameters, non-default FIFO depth."),
    "sabotage_policy": (
        "An intentionally broken RTL copy must fail a directed trace, its CEX "
        "must be minimized to the first-mismatch prefix, replay-verified on a "
        "fresh Icarus run, and the golden RTL must pass the same minimized "
        "trace (positive sabotage control + negative healthy control). "
        "Non-reproducible failures are rejected, not reported as accepted CEX."),
}


def find_repo(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    here = Path(__file__).resolve().parent
    for cand in [here, *here.parents]:
        if (cand / "rtl/sync_fifo.sv").is_file() and (cand / "scripts/crosscheck/sync-fifo-rtl.py").is_file():
            return cand
    raise SystemExit("cannot locate repository root; pass --repo or set SILICAMINE_REPO")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def relpath(p: Path, repo: Path) -> str:
    try:
        return str(p.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(p.resolve())


def find_ivl_base(prefix: Path):
    candidates = []
    lib = prefix / "lib"
    if lib.is_dir():
        candidates.extend(sorted(p for p in lib.glob("*/ivl") if p.is_dir()))
        candidates.append(lib / "ivl")
    candidates.extend([prefix / "x86_64-linux-gnu" / "ivl",
                       prefix / "ivl"])
    for c in candidates:
        if (c / "ivl").is_file():
            return c
    return None


def resolve_iverilog(prefix_arg: Path | None):
    candidates = []
    if prefix_arg is not None:
        candidates.append(("explicit", prefix_arg.expanduser().resolve()))
    env_home = os.environ.get("IVERILOG_HOME")
    if env_home:
        candidates.append(("env:IVERILOG_HOME", Path(env_home).expanduser().resolve()))
    default = Path.home() / ".local" / "iverilog"
    if (default / "bin/iverilog").is_file():
        candidates.append(("user_local_default", default))
    path_exe = shutil.which("iverilog")
    if path_exe:
        candidates.append(("PATH", Path(path_exe).resolve().parent.parent))
    tried = []
    for source, prefix in candidates:
        exe = prefix / "bin/iverilog"
        vvp = prefix / "bin/vvp"
        if not (exe.is_file() and vvp.is_file()):
            tried.append({"source": source, "reason": "missing binary"})
            continue
        base = find_ivl_base(prefix)
        cp_v = subprocess.run([str(exe), "-V"], capture_output=True, text=True)
        cp_vvp = subprocess.run([str(vvp), "-V"], capture_output=True, text=True)
        v_text = cp_v.stdout + cp_v.stderr
        vvp_text = cp_vvp.stdout + cp_vvp.stderr
        ver_line = next((l.strip() for l in v_text.splitlines() if "version" in l.lower()), "")
        vvp_line = next((l.strip() for l in vvp_text.splitlines() if "version" in l.lower()), "")
        ok = ("Icarus Verilog version 12.0" in v_text and
              "Icarus Verilog runtime version 12.0" in vvp_text)
        tried.append({"source": source, "version_ok": ok,
                      "base_found": base is not None,
                      "version": ver_line, "runtime_version": vvp_line})
        if ok:
            return {
                "iverilog": exe, "vvp": vvp,
                "ivl_base": base, "source": source,
                "iverilog_version": ver_line,
                "vvp_version": vvp_line,
                "base_rel": (str(base.relative_to(prefix)) if base else None),
                "tried": tried,
            }
    raise SystemExit("no Icarus Verilog 12.0 found; tried: " + json.dumps(tried))


def load_module(path: Path, name: str):
    sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def and1(a: str, b: str) -> str:
    if a == "0" or b == "0":
        return "0"
    if a == "1" and b == "1":
        return "1"
    return "x"


class Fifo4State:
    def __init__(self):
        self.D = FIFO_DEPTH
        self.W = FIFO_WIDTH
        self.head = 0
        self.tail = 0
        self.count = 0
        self.mem = ["x" * self.W for _ in range(self.D)]

    def outputs(self):
        in_ready = "1" if self.count < self.D else "0"
        out_valid = "1" if self.count != 0 else "0"
        out_data = self.mem[self.head]
        return in_ready, out_valid, out_data

    def step(self, rst_n: str, in_valid: str, out_ready: str, in_data: str):
        if rst_n == "0":
            self.head = 0
            self.tail = 0
            self.count = 0
        elif rst_n == "1":
            in_ready, out_valid, _ = self.outputs()
            push = and1(in_valid, in_ready)
            pop = and1(out_ready, out_valid)
            push_eff = (push == "1")
            pop_eff = (pop == "1")
            if push_eff:
                self.mem[self.tail] = in_data
                self.tail = 0 if self.tail == self.D - 1 else self.tail + 1
            if pop_eff:
                self.head = 0 if self.head == self.D - 1 else self.head + 1
            # Matches Verilog/Icarus exact case semantics: only observed 2'b10
            # increments and 2'b01 decrements; if the other handshake is X,
            # the case falls to default and count holds even though a known-1
            # if-branch may still update mem/head/tail above.
            if push == "1" and pop == "0":
                self.count += 1
            elif push == "0" and pop == "1":
                self.count -= 1
        else:
            raise ValueError("X/unknown reset is out of scope")
        return self.outputs()


class Arb4State:
    def __init__(self):
        self.N = ARB_N
        self.ptr = 0
        self.grant = "0" * self.N

    def _bit(self, s: str, idx: int) -> str:
        return s[self.N - 1 - idx]

    def step(self, rst_n: str, req: str):
        if rst_n == "0":
            self.ptr = 0
            self.grant = "0" * self.N
        elif rst_n == "1":
            grant_d = ["0"] * self.N
            ptr_d = self.ptr
            found = False
            for m in range(self.N):
                idx = (self.ptr + m) % self.N
                bit = self._bit(req, idx)
                if not found and bit == "1":
                    grant_d[idx] = "1"
                    ptr_d = 0 if idx == self.N - 1 else idx + 1
                    found = True
            self.ptr = ptr_d
            self.grant = "".join(grant_d[i] for i in range(self.N - 1, -1, -1))
        else:
            raise ValueError("X/unknown reset is out of scope")
        return self.grant


class FifoKnown2Oracle:
    def __init__(self, cc_fifo):
        self.m = cc_fifo.RtlFifo(FIFO_DEPTH)

    def step(self, rst_n: str, in_valid: str, out_ready: str, in_data: str):
        if rst_n == "0":
            self.m.head = 0
            self.m.tail = 0
            self.m.count = 0
        else:
            self.m.step(int(in_valid, 2), int(in_data, 2), int(out_ready, 2))
        ready = "1" if self.m.in_ready() else "0"
        valid = "1" if self.m.out_valid() else "0"
        data = None if self.m.count == 0 else self.m.out_data()
        return ready, valid, data


class ArbKnown2Oracle:
    def __init__(self, cc_arb):
        self.cc = cc_arb
        self.state = (0, 0)

    def step(self, rst_n: str, req: str):
        if rst_n == "0":
            self.state = (0, 0)
        else:
            self.state = self.cc.step(self.state, int(req, 2))
        return self.state


def make_traces(seed: int):
    rng = random.Random(seed)
    traces = []

    def add(design, name, kind, tags, cycles):
        traces.append({
            "design": design, "name": name, "kind": kind,
            "tags": list(tags), "cycles": cycles,
        })

    z = "0" * FIFO_WIDTH
    x = "x" * FIFO_WIDTH
    def d(n):
        return f"{n:032b}"

    # ---------- FIFO directed known / reset / backpressure / full / empty ----------
    cyc = []
    cyc.append(("0", "0", "0", z))  # reset
    for i in range(FIFO_DEPTH):
        cyc.append(("1", "1", "0", d(i + 1)))  # fill to full
    cyc += [
        ("1", "1", "0", d(9)),          # blocked push while full
        ("1", "0", "0", z),             # hold backpressure full
        ("1", "1", "0", d(10)),         # still blocked full
        ("1", "0", "1", z),             # pop 1
        ("1", "1", "1", d(11)),         # simultaneous push/pop
        ("1", "1", "1", d(12)),
        ("1", "0", "1", z),
        ("1", "1", "1", d(13)),
        ("1", "0", "1", z),
        ("1", "0", "1", z),
        ("1", "0", "1", z),
        ("1", "0", "1", z),
        ("1", "0", "1", z),
        ("1", "0", "1", z),
        ("1", "1", "1", d(14)),         # push/pop on empty (no pop)
        ("1", "0", "1", z),
        ("1", "1", "0", d(15)),
        ("1", "1", "0", d(16)),
    ]
    cyc[4] = cyc[4]  # keep deterministic IDs
    add("fifo", "fifo_directed_reset_fill_full_empty", "known2",
        ["directed", "reset", "backpressure", "full", "empty"], cyc)

    cyc = [("0", "0", "0", z)]
    cyc += [("1", "1", "0", d(1)), ("1", "1", "0", d(2))]
    for i in range(12):
        cyc.append(("1", "1", "1", d(0x100 + i)))  # wrap head/tail repeatedly
    cyc += [("1", "0", "1", z) for _ in range(6)]
    add("fifo", "fifo_directed_simultaneous_wrap", "known2",
        ["directed", "simultaneous", "wraparound"], cyc)

    cyc = [("0", "0", "0", z)]
    cyc += [("1", "1", "0", d(0x11)), ("1", "1", "0", d(0x22)), ("1", "1", "0", d(0x33))]
    cyc += [("0", "1", "0", d(0x44))]       # mid-stream reset ignores input
    cyc += [("1", "0", "0", z), ("1", "1", "0", d(0x55)), ("1", "0", "1", z),
            ("1", "1", "1", d(0x66)), ("1", "0", "1", z), ("1", "0", "1", z)]
    add("fifo", "fifo_directed_mid_reset", "known2",
        ["directed", "reset", "mid_reset"], cyc)

    # ---------- FIFO directed X ----------
    xs1 = "x" + "0" * 31
    xs2 = "01x1" + "0" * 28
    cyc = [
        ("0", "0", "0", z),
        ("1", "1", "0", xs1),           # push data with one X bit
        ("1", "0", "1", z),             # read it (must have X bit)
        ("1", "1", "0", x),             # push all-X data
        ("1", "0", "1", z),             # read all-X data
        ("1", "1", "0", xs2),
        ("1", "1", "0", d(0x5A)),
        ("1", "0", "1", z),             # read xs2
        ("1", "0", "1", z),             # read known
        ("1", "1", "0", "1" * 32),
        ("1", "0", "1", z),
        ("1", "0", "1", z),             # empty
    ]
    add("fifo", "fifo_directed_x_data", "x4",
        ["directed", "x_injection", "data_x"], cyc)

    cyc = [
        ("0", "0", "0", z),
        ("1", "1", "0", d(0x1)),
        ("1", "1", "0", d(0x2)),
        ("1", "x", "0", d(0x3)),        # push with X valid: no push
        ("1", "1", "x", d(0x4)),        # pop with X ready: no pop
        ("1", "x", "x", d(0x5)),        # both X: no state change
        ("1", "0", "1", z),             # pop 0x1
        ("1", "0", "0", z),
        ("1", "1", "0", d(0x6)),        # push -> full
        ("1", "1", "0", d(0x7)),        # blocked full
        ("1", "x", "0", d(0x8)),        # X valid while full
        ("1", "0", "x", z),             # X ready while nonempty
        ("1", "0", "1", z),             # pop
        ("1", "0", "1", z),             # pop
        ("1", "0", "1", z),             # empty
        ("1", "x", "1", d(0x9)),        # X valid with ready on empty
    ]
    add("fifo", "fifo_directed_x_handshake", "x4",
        ["directed", "x_injection", "control_x"], cyc)

    # ---------- FIFO random traces ----------
    def rand_data_known():
        return "".join(rng.choice("01") for _ in range(FIFO_WIDTH))

    def rand_data_x():
        p = 0.25 if rng.random() < 0.25 else 0.04
        return "".join(("x" if rng.random() < p else rng.choice("01"))
                       for _ in range(FIFO_WIDTH))

    n_known = 6
    n_x = 8
    cycles_random = 60
    for ti in range(n_known):
        cyc = [("0", "0", "0", z)]
        for _ in range(cycles_random):
            rst = "0" if rng.random() < 0.03 else "1"
            iv = "1" if rng.random() < 0.55 else "0"
            ory = "1" if rng.random() < 0.55 else "0"
            cyc.append((rst, iv, ory, rand_data_known()))
        add("fifo", f"fifo_random_known2_{ti:02d}", "known2",
            ["random", "known2"], cyc)
    for ti in range(n_x):
        cyc = [("0", "0", "0", z)]
        for _ in range(cycles_random):
            rst = "0" if rng.random() < 0.02 else "1"
            iv = "x" if rng.random() < 0.07 else ("1" if rng.random() < 0.55 else "0")
            ory = "x" if rng.random() < 0.07 else ("1" if rng.random() < 0.55 else "0")
            cyc.append((rst, iv, ory, rand_data_x()))
        add("fifo", f"fifo_random_x4_{ti:02d}", "x4",
            ["random", "x_injection"], cyc)

    # ---------- Arbiter directed known / reset / rotation ----------
    cyc = [
        ("0", "0000"),
        ("1", "0000"), ("1", "0001"), ("1", "0011"), ("1", "0010"),
        ("1", "0010"), ("1", "0010"), ("1", "0100"), ("1", "1000"),
        ("1", "0000"), ("1", "0011"), ("1", "0011"), ("1", "0011"),
        ("1", "0101"), ("1", "1010"), ("1", "1111"), ("1", "0000"),
    ]
    add("arbiter", "arbiter_directed_rotation", "known2",
        ["directed", "reset", "rotation"], cyc)

    cyc = [
        ("0", "0000"), ("1", "0010"), ("1", "0000"), ("1", "0000"),
        ("1", "1000"), ("1", "0000"), ("1", "0001"), ("1", "0000"),
        ("1", "0100"), ("1", "0100"), ("1", "0100"), ("1", "0000"),
    ]
    add("arbiter", "arbiter_directed_single_pulses", "known2",
        ["directed", "pulse", "registered"], cyc)

    cyc = [
        ("0", "0000"), ("1", "0101"), ("1", "1000"), ("0", "1111"),
        ("1", "0010"), ("1", "0000"), ("1", "0001"),
    ]
    add("arbiter", "arbiter_directed_mid_reset", "known2",
        ["directed", "reset", "mid_reset"], cyc)

    cyc = [
        ("0", "0000"), ("1", "xxxx"), ("1", "0001"), ("1", "xxxx"),
        ("1", "0x00"), ("1", "x0x0"), ("1", "1000"), ("1", "xxxx"),
        ("1", "xx1x"), ("1", "1111"), ("1", "0000"), ("1", "1xx1"),
    ]
    add("arbiter", "arbiter_directed_x_req", "x4",
        ["directed", "x_injection", "req_x"], cyc)

    for ti in range(n_known):
        cyc = [("0", "0000")]
        for _ in range(cycles_random):
            rst = "0" if rng.random() < 0.03 else "1"
            req = format(rng.randrange(1 << ARB_N), "04b")
            cyc.append((rst, req))
        add("arbiter", f"arbiter_random_known2_{ti:02d}", "known2",
            ["random", "known2"], cyc)
    for ti in range(n_x):
        cyc = [("0", "0000")]
        for _ in range(cycles_random):
            rst = "0" if rng.random() < 0.02 else "1"
            if rng.random() < 0.15:
                req = "x" * ARB_N
            else:
                req = "".join("x" if rng.random() < 0.12 else rng.choice("01")
                              for _ in range(ARB_N))
            cyc.append((rst, req))
        add("arbiter", f"arbiter_random_x4_{ti:02d}", "x4",
            ["random", "x_injection"], cyc)

    for idx, tr in enumerate(traces):
        tr["trace_id"] = idx
        tr["cycles_count"] = len(tr["cycles"])
        tr["input_sha256"] = hashlib.sha256(
            json.dumps(tr["cycles"], separators=(",", ":")).encode()).hexdigest()
    return traces


def write_stim(path: Path, trace: dict):
    lines = []
    if trace["design"] == "fifo":
        for cyc, vals in enumerate(trace["cycles"]):
            rst, iv, ory, data = vals
            lines.append(f"0 {cyc} {rst} {iv} {ory} {data}")
    else:
        for cyc, vals in enumerate(trace["cycles"]):
            rst, req = vals
            lines.append(f"0 {cyc} {rst} {req}")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def parse_fifo_out(text: str):
    out = []
    for line in text.splitlines():
        m = re.match(r"^RES\s+(\d+)\s+(\d+)\s+(\S+)\s+(\S+)\s+(\S+)\s*$", line.strip())
        if m:
            out.append((int(m.group(2)), m.group(3).lower(),
                        m.group(4).lower(), m.group(5).lower()))
    return out


def parse_arb_out(text: str):
    out = []
    for line in text.splitlines():
        m = re.match(r"^RES\s+(\d+)\s+(\d+)\s+(\S+)\s*$", line.strip())
        if m:
            out.append((int(m.group(2)), m.group(3).lower()))
    return out


def run_vvp(vvp: Path, sim: Path, workdir: Path, trace: dict, timeout_s: int):
    write_stim(workdir / "stim.txt", trace)
    try:
        cp = subprocess.run([str(vvp), str(sim)], cwd=str(workdir),
                            capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return "timeout", [], "timeout"
    except OSError as e:
        return "tool_error", [], f"exec_error:{e}"
    if cp.returncode != 0:
        return "tool_error", [], f"nonzero_exit:{cp.returncode}"
    parsed = parse_fifo_out(cp.stdout) if trace["design"] == "fifo" else parse_arb_out(cp.stdout)
    if len(parsed) != trace["cycles_count"]:
        return "tool_error", parsed, f"parsed_lines:{len(parsed)}!={trace['cycles_count']}"
    return "ok", parsed, ""


def compile_sim(iverilog: Path, base, top: str, rtl: Path, tb: Path, out_sim: Path):
    cmd = [str(iverilog)]
    if base is not None:
        cmd += ["-B", str(base)]
    cmd += ["-g2012", "-s", top, "-o", str(out_sim), str(rtl), str(tb)]
    cp = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
    return cp.returncode, cp.stdout, cp.stderr, cmd


def compare_trace(trace: dict, parsed, cc_fifo, cc_arb, oracle_compat: dict):
    design = trace["design"]
    oracle = Fifo4State() if design == "fifo" else Arb4State()
    helper = FifoKnown2Oracle(cc_fifo) if design == "fifo" else ArbKnown2Oracle(cc_arb)
    cycles_log = []
    mismatch = None
    mismatch_count = 0
    fields_counter = Counter()
    x_input_cycles = 0
    x_any_out_cycles = 0
    x_compared_cycles = 0
    x_ignored_data_cycles = 0
    for idx, (vals, actual) in enumerate(zip(trace["cycles"], parsed)):
        if design == "fifo":
            rst, iv, ory, data = vals
            x_input_cycles += int(any("x" in s for s in (rst, iv, ory, data)))
            exp_ready, exp_valid, exp_data = oracle.step(rst, iv, ory, data)
            out_cyc, act_ready, act_valid, act_data = actual
            any_x = ("x" in act_ready or "x" in act_valid or "x" in act_data)
            compared_x = ("x" in act_ready or "x" in act_valid or
                          (exp_valid == "1" and act_valid == "1" and "x" in act_data))
            ignored_x = ("x" in act_data and
                         not (exp_valid == "1" and act_valid == "1"))
            x_any_out_cycles += int(any_x)
            x_compared_cycles += int(compared_x)
            x_ignored_data_cycles += int(ignored_x)
            mism_fields = []
            if act_ready != exp_ready:
                mism_fields.append("in_ready")
            if act_valid != exp_valid:
                mism_fields.append("out_valid")
            if exp_valid == "1" and act_valid == "1" and act_data != exp_data:
                mism_fields.append("out_data")
            # crosscheck oracle compatibility on known2 traces
            if trace["kind"] == "known2":
                cc_out = helper.step(rst, iv, ory, data)
                cc_ready, cc_valid, cc_data = cc_out
                oracle_compat["checks"] += 1
                ok_cc = (exp_ready == cc_ready and exp_valid == cc_valid and
                         (exp_valid != "1" or int(exp_data, 2) == cc_data))
                if not ok_cc:
                    oracle_compat["mismatches"] += 1
                    if len(oracle_compat["examples"]) < 5:
                        oracle_compat["examples"].append({
                            "trace": trace["name"], "cycle": idx,
                            "our_oracle": [exp_ready, exp_valid, exp_data],
                            "crosscheck": [cc_ready, cc_valid, cc_data],
                        })
            cycle_record = {
                "cycle": idx, "input": {"rst_n": rst, "in_valid": iv,
                                        "out_ready": ory, "in_data": data},
                "expected": {"in_ready": exp_ready, "out_valid": exp_valid,
                             "out_data": exp_data if exp_valid == "1" else None},
                "actual": {"in_ready": act_ready, "out_valid": act_valid,
                           "out_data": act_data if act_valid == "1" else None},
                "mismatch_fields": mism_fields,
            }
        else:
            rst, req = vals
            x_input_cycles += int(any("x" in s for s in (rst, req)))
            exp_grant = oracle.step(rst, req)
            out_cyc, act_grant = actual
            x_any_out_cycles += int("x" in act_grant)
            x_compared_cycles += int("x" in act_grant)
            mism_fields = []
            if act_grant != exp_grant:
                mism_fields.append("grant")
            if trace["kind"] == "known2":
                cc_state = helper.step(rst, req)
                cc_grant = format(cc_state[1], "04b")
                oracle_compat["checks"] += 1
                ok_cc = (exp_grant == cc_grant and
                         oracle.ptr == cc_state[0])
                if not ok_cc:
                    oracle_compat["mismatches"] += 1
                    if len(oracle_compat["examples"]) < 5:
                        oracle_compat["examples"].append({
                            "trace": trace["name"], "cycle": idx,
                            "our_oracle": [oracle.ptr, exp_grant],
                            "crosscheck": list(cc_state),
                        })
            cycle_record = {
                "cycle": idx, "input": {"rst_n": rst, "req": req},
                "expected": {"grant": exp_grant},
                "actual": {"grant": act_grant},
                "mismatch_fields": mism_fields,
            }
        if mism_fields:
            mismatch_count += 1
            for f in mism_fields:
                fields_counter[f] += 1
            if mismatch is None:
                mismatch = {"cycle": idx, "fields": mism_fields,
                            "expected": cycle_record["expected"],
                            "actual": cycle_record["actual"]}
        cycles_log.append(cycle_record)
    status = "pass" if mismatch_count == 0 else (
        "functional_mismatch" if trace["kind"] == "known2" else "x_mismatch")
    return {
        "status": status,
        "mismatch_cycles": mismatch_count,
        "mismatch_field_counts": dict(sorted(fields_counter.items())),
        "first_mismatch": mismatch,
        "x_input_cycles": x_input_cycles,
        "x_output_cycles_any_port": x_any_out_cycles,
        "x_output_cycles_compared_fields": x_compared_cycles,
        "x_output_data_ignored_x_cycles": x_ignored_data_cycles,
        "cycles_log": cycles_log,
    }


def verify_minimized_trace(design, tr, first_cycle, expected_fields, sim, vvp,
                            workdir: Path, cc_fifo, cc_arb, expect_mismatch: bool):
    min_tr = dict(tr)
    min_tr["cycles"] = tr["cycles"][:first_cycle + 1]
    min_tr["cycles_count"] = first_cycle + 1
    workdir.mkdir(parents=True, exist_ok=True)
    st, parsed, err = run_vvp(vvp, sim, workdir, min_tr, DEFAULT_TIMEOUT_S)
    if st != "ok":
        return False, min_tr, None, st, err
    compat = {"checks": 0, "mismatches": 0, "examples": []}
    r = compare_trace(min_tr, parsed, cc_fifo, cc_arb, compat)
    if expect_mismatch:
        ok = (r["status"] != "pass" and r["first_mismatch"] is not None and
              r["first_mismatch"]["cycle"] == first_cycle and
              r["first_mismatch"]["fields"] == expected_fields)
    else:
        ok = (r["status"] == "pass")
    return ok, min_tr, r, st, err


def run_x_fixed_probe(name, design, cycles, expected, sim, vvp, wd: Path):
    tr = {"trace_id": 0, "design": design, "name": name, "kind": "known2",
          "tags": ["x_semantics_fixed_probe"], "cycles": cycles,
          "cycles_count": len(cycles), "input_sha256": ""}
    wd.mkdir(parents=True, exist_ok=True)
    st, parsed, err = run_vvp(vvp, sim, wd, tr, DEFAULT_TIMEOUT_S)
    actual = []
    ok = (st == "ok" and len(parsed) == len(expected))
    if st == "ok":
        for exp, act in zip(expected, parsed):
            if design == "fifo":
                _, ar, av, ad = act
                actual.append([ar, av, ad if av == "1" else None])
                er, ev, ed = exp
                c = (ar == er and av == ev and (ev != "1" or ad == ed))
            else:
                _, ag = act
                actual.append([ag])
                c = (ag == exp[0])
            ok = ok and c
    return {
        "name": name, "design": design, "cycles": len(cycles),
        "expected": [list(x) if isinstance(x, tuple) else x for x in expected],
        "actual": actual,
        "status": st, "error": err, "pass": bool(ok),
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument("--iverilog-prefix", type=Path, default=None)
    args = ap.parse_args()
    repo = find_repo(args.repo)
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    logs_dir = out_dir / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)
    cex_dir = out_dir / "cex"
    if cex_dir.exists():
        shutil.rmtree(cex_dir)
    cex_dir.mkdir()

    failures: list[str] = []
    controls: dict[str, dict] = {}

    tools = resolve_iverilog(args.iverilog_prefix)
    iverilog = tools["iverilog"]
    vvp = tools["vvp"]
    ivl_base = tools["ivl_base"]
    controls["icarus_12_0_version"] = {
        "pass": ("12.0" in tools["iverilog_version"] and "12.0" in tools["vvp_version"]),
        "iverilog": tools["iverilog_version"],
        "vvp": tools["vvp_version"],
        "source": tools["source"],
        "ivl_base_rel": tools["base_rel"],
    }
    if not controls["icarus_12_0_version"]["pass"]:
        failures.append("control_failed:icarus_12_0_version")

    rtl_fifo = repo / "rtl/sync_fifo.sv"
    rtl_arb = repo / "rtl/rr_arbiter.sv"
    tb_fifo = repo / "research/explorations/x-diff-fuzzing/harness/tb_fifo.sv"
    tb_arb = repo / "research/explorations/x-diff-fuzzing/harness/tb_arbiter.sv"
    cc_fifo_path = repo / "scripts/crosscheck/sync-fifo-rtl.py"
    cc_arb_path = repo / "scripts/crosscheck/rtl-arbiter.py"
    inputs = []
    for rp, role in [
        ("rtl/sync_fifo.sv", "rtl"),
        ("rtl/rr_arbiter.sv", "rtl"),
        ("scripts/crosscheck/sync-fifo-rtl.py", "crosscheck_oracle"),
        ("scripts/crosscheck/rtl-arbiter.py", "crosscheck_oracle"),
        ("scripts/crosscheck/_common.py", "crosscheck_support"),
        ("research/explorations/x-diff-fuzzing/harness/tb_fifo.sv", "harness"),
        ("research/explorations/x-diff-fuzzing/harness/tb_arbiter.sv", "harness"),
    ]:
        p = repo / rp
        if not p.is_file():
            failures.append(f"missing_input:{rp}")
            inputs.append({"path": rp, "role": role, "exists": False,
                           "size": None, "sha256": None})
        else:
            inputs.append({
                "path": rp, "role": role, "exists": True,
                "size": p.stat().st_size, "sha256": sha256_file(p)})
    controls["inputs_present"] = {
        "pass": all(e["exists"] for e in inputs),
        "missing": [e["path"] for e in inputs if not e["exists"]],
    }
    if not controls["inputs_present"]["pass"]:
        failures.append("control_failed:inputs_present")

    cc_fifo = load_module(cc_fifo_path, "xfuzz_cc_fifo")
    cc_arb = load_module(cc_arb_path, "xfuzz_cc_arb")
    controls["crosscheck_oracles_imported"] = {
        "pass": hasattr(cc_fifo, "RtlFifo") and hasattr(cc_arb, "step"),
        "fifo": "RtlFifo", "arbiter": "step/scan",
    }
    if not controls["crosscheck_oracles_imported"]["pass"]:
        failures.append("control_failed:crosscheck_oracles_imported")

    traces = make_traces(SEED)

    oracle_compat = {"checks": 0, "mismatches": 0, "examples": []}
    trace_results = []
    golden_statuses = []

    with tempfile.TemporaryDirectory(prefix="xdiff-fuzz-") as td:
        work = Path(td)
        fifo_dir = work / "fifo"
        arb_dir = work / "arbiter"
        fifo_dir.mkdir()
        arb_dir.mkdir()
        sim_fifo = work / "sim_fifo"
        sim_arb = work / "sim_arb"
        rc_f, out_f, err_f, cmd_f = compile_sim(
            iverilog, ivl_base, "tb_fifo", rtl_fifo, tb_fifo, sim_fifo)
        rc_a, out_a, err_a, cmd_a = compile_sim(
            iverilog, ivl_base, "tb_arbiter", rtl_arb, tb_arb, sim_arb)
        (logs_dir / "compile_fifo.log").write_text(
            f"rc={rc_f}\n" + out_f + err_f, encoding="utf-8")
        (logs_dir / "compile_arbiter.log").write_text(
            f"rc={rc_a}\n" + out_a + err_a, encoding="utf-8")
        controls["golden_compile"] = {
            "pass": bool(rc_f == 0 and rc_a == 0),
            "fifo_exit": rc_f, "arbiter_exit": rc_a,
            "compiler_flags": "-g2012 -B <ivl-base>",
        }
        if not controls["golden_compile"]["pass"]:
            failures.append("control_failed:golden_compile")

        # Reproducible Icarus X-behavior probes with pinned expected outputs.
        z = "0" * FIFO_WIDTH
        def dd(n):
            return f"{n:032b}"
        x_semantics_fixed_tests = []
        if rc_f == 0 and rc_a == 0:
            xs1 = "0" * 31 + "x"
            x_semantics_fixed_tests.extend([
                run_x_fixed_probe(
                    "fifo_x_case_count_hold", "fifo",
                    [("0", "0", "0", z),
                     ("1", "1", "0", dd(1)),
                     ("1", "1", "x", dd(2)),
                     ("1", "0", "1", z),
                     ("1", "1", "0", dd(3)),
                     ("1", "0", "1", z)],
                    [("1", "0", None), ("1", "1", dd(1)), ("1", "1", dd(1)),
                     ("1", "0", None), ("1", "1", dd(2)), ("1", "0", None)],
                    sim_fifo, vvp, work / "probe_fifo_case"),
                run_x_fixed_probe(
                    "fifo_x_control_no_advance", "fifo",
                    [("0", "0", "0", z),
                     ("1", "x", "0", dd(1)),
                     ("1", "1", "0", dd(2)),
                     ("1", "x", "1", dd(3))],
                    [("1", "0", None), ("1", "0", None),
                     ("1", "1", dd(2)), ("1", "1", "x" * FIFO_WIDTH)],
                    sim_fifo, vvp, work / "probe_fifo_ctrl"),
                run_x_fixed_probe(
                    "fifo_x_data_propagates", "fifo",
                    [("0", "0", "0", z),
                     ("1", "1", "0", xs1),
                     ("1", "0", "1", z),
                     ("1", "1", "0", "x" * FIFO_WIDTH),
                     ("1", "0", "1", z)],
                    [("1", "0", None), ("1", "1", xs1),
                     ("1", "0", None), ("1", "1", "x" * FIFO_WIDTH),
                     ("1", "0", None)],
                    sim_fifo, vvp, work / "probe_fifo_data"),
                run_x_fixed_probe(
                    "arbiter_x_req_not_one", "arbiter",
                    [("0", "0000"), ("1", "0010"), ("1", "xxxx"),
                     ("1", "0x00"), ("1", "1000"), ("1", "xxxx")],
                    [("0000",), ("0010",), ("0000",), ("0000",),
                     ("1000",), ("0000",)],
                    sim_arb, vvp, work / "probe_arb_x"),
            ])
        controls["x_semantics_reproducible_tests"] = {
            "pass": bool(len(x_semantics_fixed_tests) == 4 and
                         all(p["pass"] for p in x_semantics_fixed_tests)),
            "tests": [{"name": p["name"], "pass": p["pass"]} for p in x_semantics_fixed_tests],
        }
        if not controls["x_semantics_reproducible_tests"]["pass"]:
            failures.append("control_failed:x_semantics_reproducible_tests")

        cex_validation = {"accepted": 0, "rejected": 0, "rejected_reasons": []}
        for tr in traces:
            if rc_f != 0 or rc_a != 0:
                trace_results.append({
                    "trace_id": tr["trace_id"], "design": tr["design"],
                    "name": tr["name"], "kind": tr["kind"], "tags": tr["tags"],
                    "cycles": tr["cycles_count"],
                    "input_sha256": tr["input_sha256"],
                    "status": "unsupported",
                    "mismatch_cycles": None, "first_mismatch": None,
                    "x_input_cycles": None, "x_output_cycles_any_port": None,
                    "x_output_cycles_compared_fields": None,
                    "x_output_data_ignored_x_cycles": None,
                    "cex": None,
                })
                continue
            sim = sim_fifo if tr["design"] == "fifo" else sim_arb
            wd = fifo_dir if tr["design"] == "fifo" else arb_dir
            status, parsed, error = run_vvp(vvp, sim, wd, tr, DEFAULT_TIMEOUT_S)
            if status != "ok":
                trace_results.append({
                    "trace_id": tr["trace_id"], "design": tr["design"],
                    "name": tr["name"], "kind": tr["kind"], "tags": tr["tags"],
                    "cycles": tr["cycles_count"],
                    "input_sha256": tr["input_sha256"],
                    "status": status,
                    "error": error,
                    "mismatch_cycles": None, "first_mismatch": None,
                    "x_input_cycles": None, "x_output_cycles_any_port": None,
                    "x_output_cycles_compared_fields": None,
                    "x_output_data_ignored_x_cycles": None,
                    "cex": None,
                })
                golden_statuses.append(status)
                continue
            res = compare_trace(tr, parsed, cc_fifo, cc_arb, oracle_compat)
            golden_statuses.append(res["status"])
            cex_rel = None
            if res["status"] != "pass":
                fc = res["first_mismatch"]["cycle"]
                fields = res["first_mismatch"]["fields"]
                replay_ok, min_tr, replay_r, st2, err2 = verify_minimized_trace(
                    tr["design"], tr, fc, fields, sim, vvp,
                    work / f"replay_golden_{tr['trace_id']}",
                    cc_fifo, cc_arb, expect_mismatch=True)
                if replay_ok and replay_r is not None:
                    cex_name = f"{tr['design']}_{tr['name']}.json"
                    cex_path = cex_dir / cex_name
                    cycles_x = replay_r["cycles_log"]
                    cex_doc = {
                        "kind": "golden_dut_mismatch",
                        "trace_id": tr["trace_id"], "design": tr["design"],
                        "variant": "golden",
                        "name": tr["name"], "kind_detail": tr["kind"],
                        "tags": tr["tags"], "status": res["status"],
                        "full_trace_cycles": tr["cycles_count"],
                        "minimized_cycles": len(cycles_x),
                        "minimization": "prefix truncated to first mismatch cycle",
                        "first_mismatch": replay_r["first_mismatch"],
                        "golden_outputs": [c["expected"] for c in cycles_x],
                        "faulty_outputs": [c["actual"] for c in cycles_x],
                        "seconds": [c["cycle"] for c in cycles_x],
                        "cycles": cycles_x,
                        "replay_verified": True,
                        "reproduce_command": "python3 research/explorations/x-diff-fuzzing/run.py",
                        "false_positive_isolation": (
                            "known2 trace: imported crosscheck oracle and 4-state oracle "
                            "agree; mismatch is DUT-vs-golden, not oracle disagreement"),
                    }
                    cex_path.write_text(
                        json.dumps(cex_doc, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8")
                    cex_rel = f"cex/{cex_name}"
                    cex_validation["accepted"] += 1
                else:
                    cex_validation["rejected"] += 1
                    cex_validation["rejected_reasons"].append(
                        f"{tr['name']}: replay failed ({st2} {err2})")
                    failures.append(f"cex_not_reproducible:{tr['name']}")
            trace_results.append({
                "trace_id": tr["trace_id"], "design": tr["design"],
                "name": tr["name"], "kind": tr["kind"], "tags": tr["tags"],
                "cycles": tr["cycles_count"],
                "input_sha256": tr["input_sha256"],
                "status": res["status"],
                "mismatch_cycles": res["mismatch_cycles"],
                "mismatch_field_counts": res["mismatch_field_counts"],
                "first_mismatch": res["first_mismatch"],
                "x_input_cycles": res["x_input_cycles"],
                "x_output_cycles_any_port": res["x_output_cycles_any_port"],
                "x_output_cycles_compared_fields": res["x_output_cycles_compared_fields"],
                "x_output_data_ignored_x_cycles": res["x_output_data_ignored_x_cycles"],
                "cex": cex_rel,
            })

        # ---------------- sabotage controls ----------------
        sabotage_results = []
        fifo_src = rtl_fifo.read_text()
        arb_src = rtl_arb.read_text()
        fifo_sab = fifo_src.replace(
            "assign in_ready  = (count_q < DEPTH);",
            "assign in_ready  = (count_q < (DEPTH - 1));")
        arb_sab = arb_src.replace(
            "grant_d[idx] = 1'b1;", "grant_d[idx] = 1'b0;")
        assert fifo_sab != fifo_src and arb_sab != arb_src
        sab_defs = [
            ("fifo", "fifo_directed_reset_fill_full_empty", fifo_sab,
             "in_ready threshold changed from count<DEPTH to count<DEPTH-1",
             "tb_fifo", sim_fifo),
            ("arbiter", "arbiter_directed_rotation", arb_sab,
             "grant_d[idx] forced 0 instead of 1", "tb_arbiter", sim_arb),
        ]
        for design, tname, src, desc, top, sim_gold in sab_defs:
            tr = next(t for t in traces if t["name"] == tname)
            sab_work = work / f"sab_{design}"
            sab_work.mkdir()
            rtl_tmp = sab_work / ("sync_fifo.sv" if design == "fifo" else "rr_arbiter.sv")
            rtl_tmp.write_text(src, encoding="utf-8")
            tb = tb_fifo if design == "fifo" else tb_arb
            sim_tmp = sab_work / f"sim_{design}_sab"
            rc_s, out_s, err_s, _ = compile_sim(
                iverilog, ivl_base, top, rtl_tmp, tb, sim_tmp)
            (logs_dir / f"compile_sabotage_{design}.log").write_text(
                f"rc={rc_s}\n" + out_s + err_s, encoding="utf-8")
            sab_res = {
                "design": design, "trace": tname, "description": desc,
                "compile_exit": rc_s,
                "detected": False, "status": "compile_error",
                "first_mismatch": None, "cex": None,
                "replay_verified": False,
                "golden_control_on_minimized_trace": None,
                "minimized_cycles": None,
                "full_trace_cycles": tr["cycles_count"],
            }
            if rc_s == 0:
                st, parsed, error = run_vvp(vvp, sim_tmp, sab_work, tr, DEFAULT_TIMEOUT_S)
                if st != "ok":
                    sab_res["status"] = st
                    sab_res["error"] = error
                else:
                    scratch_compat = {"checks": 0, "mismatches": 0, "examples": []}
                    r = compare_trace(tr, parsed, cc_fifo, cc_arb, scratch_compat)
                    sab_res["status"] = r["status"]
                    sab_res["first_mismatch"] = r["first_mismatch"]
                    sab_res["mismatch_cycles"] = r["mismatch_cycles"]
                    if r["status"] in ("functional_mismatch", "x_mismatch"):
                        fc = r["first_mismatch"]["cycle"]
                        fields = r["first_mismatch"]["fields"]
                        replay_ok, min_tr, replay_r, st2, err2 = verify_minimized_trace(
                            design, tr, fc, fields, sim_tmp, vvp,
                            work / f"replay_sab_{design}",
                            cc_fifo, cc_arb, expect_mismatch=True)
                        gold_ok, _, _, _, _ = verify_minimized_trace(
                            design, tr, fc, fields, sim_gold, vvp,
                            work / f"replay_gold_{design}_on_sab_cex",
                            cc_fifo, cc_arb, expect_mismatch=False)
                        sab_res["golden_control_on_minimized_trace"] = bool(gold_ok)
                        if replay_ok and replay_r is not None and gold_ok:
                            sab_res["detected"] = True
                            sab_res["replay_verified"] = True
                            cex_name = f"sabotage_{design}.json"
                            cex_path = cex_dir / cex_name
                            cycles_x = replay_r["cycles_log"]
                            cex_doc = {
                                "kind": "sabotage_control", "design": design,
                                "variant": f"sabotage_{design}",
                                "trace": tname, "description": desc,
                                "status": r["status"],
                                "full_trace_cycles": tr["cycles_count"],
                                "minimized_cycles": len(cycles_x),
                                "minimization": "prefix truncated to first mismatch cycle",
                                "first_mismatch": replay_r["first_mismatch"],
                                "golden_outputs": [c["expected"] for c in cycles_x],
                                "faulty_outputs": [c["actual"] for c in cycles_x],
                                "seconds": [c["cycle"] for c in cycles_x],
                                "cycles": cycles_x,
                                "replay_verified": True,
                                "golden_control_on_minimized_trace": True,
                                "false_positive_isolation": (
                                    "golden RTL passes the same minimized trace and "
                                    "imported/4-state oracles agree on known2 inputs; "
                                    "mismatch is isolated to the sabotage edit"),
                                "reproduce_command": "python3 research/explorations/x-diff-fuzzing/run.py",
                            }
                            cex_path.write_text(
                                json.dumps(cex_doc, indent=2, ensure_ascii=False) + "\n",
                                encoding="utf-8")
                            sab_res["cex"] = f"cex/{cex_name}"
                            sab_res["minimized_cycles"] = len(cycles_x)
                            cex_validation["accepted"] += 1
                        else:
                            cex_validation["rejected"] += 1
                            cex_validation["rejected_reasons"].append(
                                f"sabotage_{design}: replay_ok={replay_ok} golden_ok={gold_ok}")
                            failures.append(f"cex_not_reproducible:sabotage_{design}")
            sabotage_results.append(sab_res)

    # ---------------- summary & controls ----------------
    by_design = {}
    for design in ("fifo", "arbiter"):
        trs = [t for t in trace_results if t["design"] == design]
        by_design[design] = {
            "traces": len(trs),
            "cycles": sum(t["cycles"] for t in trs),
            "pass": sum(1 for t in trs if t["status"] == "pass"),
            "status_counts": dict(sorted(Counter(t["status"] for t in trs).items())),
            "known2_traces": sum(1 for t in trs if t["kind"] == "known2"),
            "known2_pass": sum(1 for t in trs if t["kind"] == "known2" and t["status"] == "pass"),
            "x4_traces": sum(1 for t in trs if t["kind"] == "x4"),
            "x4_pass": sum(1 for t in trs if t["kind"] == "x4" and t["status"] == "pass"),
            "x_input_cycles": sum((t.get("x_input_cycles") or 0) for t in trs),
            "x_output_cycles_any_port": sum((t.get("x_output_cycles_any_port") or 0) for t in trs),
            "x_output_cycles_compared_fields": sum((t.get("x_output_cycles_compared_fields") or 0) for t in trs),
            "x_output_data_ignored_x_cycles": sum((t.get("x_output_data_ignored_x_cycles") or 0) for t in trs),
        }
    known2_total = sum(b["known2_traces"] for b in by_design.values())
    known2_pass = sum(b["known2_pass"] for b in by_design.values())
    x4_total = sum(b["x4_traces"] for b in by_design.values())
    x4_pass = sum(b["x4_pass"] for b in by_design.values())
    total_traces = len(trace_results)
    total_pass = sum(1 for t in trace_results if t["status"] == "pass")
    stimulus_distribution = {}
    for design in ("fifo", "arbiter"):
        dtr = [t for t in traces if t["design"] == design]
        stimulus_distribution[design] = {
            "traces": len(dtr),
            "cycles": sum(t["cycles_count"] for t in dtr),
            "known2_traces": sum(1 for t in dtr if t["kind"] == "known2"),
            "x4_traces": sum(1 for t in dtr if t["kind"] == "x4"),
            "known2_cycles": sum(t["cycles_count"] for t in dtr if t["kind"] == "known2"),
            "x4_cycles": sum(t["cycles_count"] for t in dtr if t["kind"] == "x4"),
        }
    tag_counts = Counter(tag for tr in traces for tag in tr["tags"])
    summary = {
        "seed": SEED,
        "traces": total_traces,
        "cycles": sum(t["cycles"] for t in trace_results),
        "pass": total_pass,
        "status_counts": dict(sorted(Counter(t["status"] for t in trace_results).items())),
        "by_design": by_design,
        "x_input_cycles": sum((t.get("x_input_cycles") or 0) for t in trace_results),
        "x_output_cycles_any_port": sum((t.get("x_output_cycles_any_port") or 0) for t in trace_results),
        "x_output_cycles_compared_fields": sum((t.get("x_output_cycles_compared_fields") or 0) for t in trace_results),
        "x_output_data_ignored_x_cycles": sum((t.get("x_output_data_ignored_x_cycles") or 0) for t in trace_results),
        "mismatch_cycles": sum((t.get("mismatch_cycles") or 0) for t in trace_results),
        "oracle_known2_compat": {
            "checks": oracle_compat["checks"],
            "mismatches": oracle_compat["mismatches"],
            "examples": oracle_compat["examples"],
        },
        "evaluation_metrics": {
            "pass_rate": round(total_pass / total_traces, 6) if total_traces else None,
            "known2_pass_rate": round(known2_pass / known2_total, 6) if known2_total else None,
            "x4_pass_rate": round(x4_pass / x4_total, 6) if x4_total else None,
            "known2_traces": known2_total, "known2_pass": known2_pass,
            "x4_traces": x4_total, "x4_pass": x4_pass,
            "timeout_count": sum(1 for t in trace_results if t["status"] == "timeout"),
            "tool_error_count": sum(1 for t in trace_results if t["status"] == "tool_error"),
            "unsupported_count": sum(1 for t in trace_results if t["status"] == "unsupported"),
            "status_policy": "only status=='pass' counts as success; functional_mismatch/x_mismatch/tool_error/timeout/unsupported are never success",
        },
        "stimulus_distribution": {
            "by_design": stimulus_distribution,
            "tag_counts": {k: tag_counts[k] for k in sorted(tag_counts)},
            "min_cycles": min(t["cycles_count"] for t in traces) if traces else None,
            "max_cycles": max(t["cycles_count"] for t in traces) if traces else None,
        },
        "cex_validation": cex_validation,
    }
    controls["oracle_known2_compatibility"] = {
        "pass": (oracle_compat["checks"] > 0 and oracle_compat["mismatches"] == 0),
        "checks": oracle_compat["checks"],
        "mismatches": oracle_compat["mismatches"],
    }
    if not controls["oracle_known2_compatibility"]["pass"]:
        failures.append("control_failed:oracle_known2_compatibility")
    controls["golden_baseline_all_traces_pass"] = {
        "pass": all(s == "pass" for s in golden_statuses) and len(golden_statuses) == len(traces),
        "status_counts": dict(sorted(Counter(golden_statuses).items())),
    }
    if not controls["golden_baseline_all_traces_pass"]["pass"]:
        failures.append("control_failed:golden_baseline_all_traces_pass")
    controls["healthy_dut_negative_control"] = {
        "pass": controls["golden_baseline_all_traces_pass"]["pass"],
        "detail": "golden RTL passes all fixed-seed traces (no false positive)",
    }
    controls["x_injection_present"] = {
        "pass": (summary["x_input_cycles"] > 0 and
                 any(t["kind"] == "x4" for t in trace_results) and
                 all(by_design[d]["x_input_cycles"] > 0 for d in ("fifo", "arbiter"))),
        "x_input_cycles": summary["x_input_cycles"],
        "x_output_cycles_any_port": summary["x_output_cycles_any_port"],
        "x_output_cycles_compared_fields": summary["x_output_cycles_compared_fields"],
        "x_output_data_ignored_x_cycles": summary["x_output_data_ignored_x_cycles"],
    }
    if not controls["x_injection_present"]["pass"]:
        failures.append("control_failed:x_injection_present")
    sab_detected = all(s["detected"] for s in sabotage_results) and bool(sabotage_results)
    controls["sabotage_detected_with_cex"] = {
        "pass": bool(sab_detected),
        "cases": [{"design": s["design"], "detected": s["detected"],
                   "status": s["status"], "cex": s["cex"]}
                  for s in sabotage_results],
    }
    if not sab_detected:
        failures.append("control_failed:sabotage_detected_with_cex")
    controls["sabotage_dut_positive_control"] = {
        "pass": bool(sab_detected),
        "detail": "intentional sabotaged RTL detected by functional_mismatch with replay-verified CEX",
    }
    controls["cex_replay_verified"] = {
        "pass": bool(
            cex_validation["rejected"] == 0 and
            cex_validation["accepted"] == len(sabotage_results) and
            all(s["replay_verified"] and s["golden_control_on_minimized_trace"]
                for s in sabotage_results)),
        "accepted": cex_validation["accepted"],
        "rejected": cex_validation["rejected"],
        "detail": "every CEX minimized to first mismatch, replayed on fresh Icarus run, and golden RTL passes same minimized trace",
    }
    if not controls["cex_replay_verified"]["pass"]:
        failures.append("control_failed:cex_replay_verified")
    controls["timeout_skip_tool_error_not_success"] = {
        "pass": bool(
            summary["pass"] == summary["status_counts"].get("pass", 0) and
            set(summary["status_counts"].keys()) <= {
                "pass", "functional_mismatch", "x_mismatch",
                "tool_error", "timeout", "unsupported", "skip"}),
        "status_counts": summary["status_counts"],
        "pass_rule": "only status=='pass' counts as success; timeout/skip/tool_error/unsupported are non-success",
    }
    if not controls["timeout_skip_tool_error_not_success"]["pass"]:
        failures.append("control_failed:timeout_skip_tool_error_not_success")
    cex_files = sorted(p.name for p in cex_dir.glob("*.json"))
    controls["cex_files_saved"] = {
        "pass": len(cex_files) > 0 and all(
            (s["cex"] is not None) for s in sabotage_results if s["detected"]),
        "files": cex_files,
    }
    if not controls["cex_files_saved"]["pass"]:
        failures.append("control_failed:cex_files_saved")

    # ---------------- existing regression checks ----------------
    regressions = {}
    reg_defs = [
        ("crosscheck_sync_fifo", [sys.executable, str(cc_fifo_path)]),
        ("crosscheck_rtl_arbiter", [sys.executable, str(cc_arb_path)]),
        ("crosscheck_prim_fifo_secure",
         [sys.executable, str(repo / "scripts/crosscheck/prim-fifo-secure.py")]),
        ("audit_stats_check", [sys.executable, str(repo / "scripts/audit_stats.py"), "--check"]),
        ("claims_check", [sys.executable, str(repo / "scripts/claims.py"), "check"]),
    ]
    for name, cmd in reg_defs:
        cp = subprocess.run(cmd, cwd=str(repo), capture_output=True, text=True)
        (logs_dir / f"{name}.log").write_text(
            cp.stdout + ("\n[stderr]\n" + cp.stderr if cp.stderr else ""),
            encoding="utf-8")
        regressions[name] = {
            "command": " ".join(
                ("python3" if c == sys.executable else
                 (str(Path(c).relative_to(repo)) if str(c).startswith(str(repo)) else c))
                for c in cmd),
            "exit_code": cp.returncode,
            "pass": cp.returncode == 0,
            "log": f"logs/{name}.log",
        }
        controls[f"regression_{name}"] = {"pass": cp.returncode == 0,
                                          "exit_code": cp.returncode}
        if cp.returncode != 0:
            failures.append(f"control_failed:regression_{name}")
    failures = list(dict.fromkeys(failures))

    script_path = Path(__file__).resolve()
    results = {
        "meta": {
            "probe_id": "x-diff-fuzzing",
            "seed": SEED,
            "seed_hex": hex(SEED),
            "subject": "Icarus Verilog 12.0 differential fuzzing of rtl/sync_fifo.sv and rtl/rr_arbiter.sv against existing crosscheck oracles plus documented 4-state/X semantics",
            "script_path": script_path.name,
            "script_sha256": sha256_file(script_path),
            "tool_versions": {
                "iverilog": tools["iverilog_version"],
                "vvp": tools["vvp_version"],
                "python": platform.python_version(),
                "python_implementation": platform.python_implementation(),
                "platform": platform.platform(),
            },
            "tool_provenance": {
                "resolution_source": tools["source"],
                "user_local_prefix": "~/.local/iverilog" if tools["source"] == "user_local_default" else None,
                "ivl_base_rel": tools["base_rel"],
                "compile_flags": "-g2012 -B <prefix>/lib/<triple>/ivl (Icarus 12.0 relocated tree)",
                "compile_commands": {
                    "fifo": "iverilog -B <ivl-base> -g2012 -s tb_fifo -o sim_fifo rtl/sync_fifo.sv harness/tb_fifo.sv",
                    "arbiter": "iverilog -B <ivl-base> -g2012 -s tb_arbiter -o sim_arb rtl/rr_arbiter.sv harness/tb_arbiter.sv",
                },
                "runtime_command": "vvp <sim> (cwd contains stim.txt; per-trace fresh simulation, timeout 10s)",
                "acquisition": "Icarus Verilog 12.0 relocated user tree at ~/.local/iverilog (bin/iverilog, bin/vvp, lib/x86_64-linux-gnu/ivl); the compiler support dir is passed via -B. Alternative: set --iverilog-prefix or IVERILOG_HOME to a matching 12.0 prefix; version is checked exactly (iverilog -V and vvp -V).",
                "volatile_paths_used": [],
                "volatile_paths_note": "No /tmp or volatile tool path is required; only auto-cleaned temporary workdirs are created during runs. Tool logs (logs/) and run.log are excluded from determinism.",
            },
        },
        "config": {
            "seed": SEED,
            "fifo_depth": FIFO_DEPTH,
            "fifo_width": FIFO_WIDTH,
            "arbiter_n_req": ARB_N,
            "timeout_seconds": DEFAULT_TIMEOUT_S,
            "trace_count": len(traces),
            "cycles_per_random_trace": 60,
            "trace_categories": ["directed", "random", "known2", "x_injection", "reset",
                                 "backpressure", "full", "empty", "mid_reset", "x_data",
                                 "control_x", "pulse", "wraparound", "rotation"],
            "x_injection_policy": "X injected only on data/handshake/req inputs; reset is always known 0/1; X on reset is out of scope",
            "x_semantics": {
                "sources": "FIFO in_data bits/in_valid/out_ready, arbiter req bits, uninitialized/stale FIFO memory; reset never X",
                "propagation": "X data stored/returned verbatim; FIFO handshake X follows Icarus if/case semantics (no X generated on in_ready/out_valid); arbiter X req bits treated as not-1 and not propagated to grant",
                "comparison_rules": "exact 4-state equality; X matches only X; out_data ignored only when out_valid=0; known-X distinct from ignored",
                "coverage_limits": "X/Z on rst_n, clock Z/tristate, non-default params, exhaustive X placements not covered",
            },
            "randomization": "Python random.Random(seed) fixed order; trace generation is deterministic",
            "finite_horizon": "fixed seed finite traces (directed + random 60-cycle traces per listed category); not exhaustive",
            "stimulus_distribution": summary["stimulus_distribution"],
        },
        "detection_definitions": DETECTION_DEFINITIONS,
        "oracle_provenance": {
            "crosscheck_sync_fifo": "scripts/crosscheck/sync-fifo-rtl.py::RtlFifo (imported read-only)",
            "crosscheck_rtl_arbiter": "scripts/crosscheck/rtl-arbiter.py::step/scan (imported read-only)",
            "four_state_oracle": "implemented in this probe (Fifo4State/Arb4State) as documented extension; cross-checked against imported crosscheck oracle on all known2 traces",
            "validation_status": "imported crosscheck scripts are run as regression controls and pass; our 4-state oracle agrees with them on every known2 trace cycle (see summary.oracle_known2_compat); Icarus X behavior is additionally pinned by the four x_semantics_fixed_tests probes",
            "known_differences": "existing crosscheck models are 2-state and do not model reset/X/uninitialized FIFO memory; the adapter resets pointers/count on rst_n=0 while preserving memory, and the 4-state extension models X explicitly",
            "bug_isolation_protocol": "on mismatch: (a) any our-oracle vs imported-crosscheck disagreement is an oracle control failure, not a DUT bug; (b) a mismatch where both oracles agree on known2 inputs is functional_mismatch (DUT-vs-golden); (c) sabotage traces are replayed with golden RTL passing the same minimized trace; non-reproducible CEX are rejected",
        },
        "inputs": inputs,
        "summary": summary,
        "x_semantics_fixed_tests": x_semantics_fixed_tests,
        "cex_validation": cex_validation,
        "traces": trace_results,
        "sabotage_controls": sabotage_results,
        "cex_files": [f"cex/{n}" for n in cex_files],
        "regression_checks": regressions,
        "controls": controls,
        "failures": failures,
    }
    (out_dir / "results.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "out_dir": str(out_dir),
        "summary": summary,
        "sabotage": [{"design": s["design"], "detected": s["detected"],
                      "status": s["status"], "cex": s["cex"]} for s in sabotage_results],
        "controls": {k: v["pass"] for k, v in controls.items()},
        "failures": failures,
    }, indent=2))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
