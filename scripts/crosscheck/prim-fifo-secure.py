#!/usr/bin/env python3
"""Independent Verifier cross-check for `prim-fifo-secure` (issue #148).

Re-implemented from `research/tasks/prim-fifo-secure/contract.json`'s
`nl_spec` / frozen definitions and the pinned adapted Secure=1 closure, NOT
from the Lean proof.  Standard library only; no Lean import, no external tool.
The checked-in Yosys 0.71 JSON image is read as pinned data only (never
re-generated).

It verifies:
  * pinned JSON SHA-256 `83308703...`, creator Yosys 0.71+164, single module
    `prim_fifo_sync`, 140-cell census, 12 ports / 27 bits, seven `$adff`
    cells (wptr/rptr primary+secondary 2-bit counters ARST 00/00/11/11,
    two 1-bit error registers ARST 0, 1-bit under_rst ARST 1, all active-low)
    and one reset-less 16-bit `$dff` storage cell, plus Lean pin metadata
    string consistency;
  * promoted external shim files under `external/opentitan/shim/` and the
    frozen probe snapshots: SHA pins, manifest trust boundary, and
    representation-only transform checks (enum->localparam exact values,
    generic-flop rename reconstructing the upstream SHA, prim_count active
    logic preservation with import removal / 4'hF / flat indexed part-selects
    and no active logic change, reused #46 vbits shim);
  * an independent exact 140-cell two-state evaluator (all 19 cell types)
    compared against an independent transcription of `secureNextCount` /
    `secureFifoStep` / `secureFifoToGState` and frozen `Gen.PrimFifoD2.step/out`
    on the reset branch with arbitrary initial storage bits, exhaustive
    reachable pointer/underRst/input transitions, and 300 random sequences x
    10 normal steps (3,000 steps), plus 600 netlist-only random rst/clr steps
    checking the reachable complement sum/error invariant (err_o = 0);
  * deliberate sabotage variants (primary no-incr, secondary constant,
    incorrect error update, wrong reset ARST, storage clear on reset, wrong
    push lane, JSON SHA/cell/register-pin mismatch, shim transform changes)
    that MUST all be detected.

Final line: Checker.finish() -> {"task_id": "prim-fifo-secure",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

import copy
import hashlib
import json
import random
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

JSON_PATH = "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json"
JSON_SHA256 = "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20"
YOSYS_VERSION = "0.71+164"
YOSYS_SHA1 = "9e75a4385"
COMMIT = "d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e"
LICENSE_SHA256 = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"

CELL_CENSUS = {
    "$add": 13, "$adff": 7, "$and": 7, "$dff": 1, "$eq": 3,
    "$logic_and": 20, "$logic_not": 12, "$logic_or": 4, "$mul": 2,
    "$mux": 37, "$ne": 2, "$neg": 2, "$not": 9, "$or": 2,
    "$reduce_and": 4, "$shift": 2, "$shiftx": 1, "$sub": 8, "$xor": 4,
}

PORTS = {
    "clk_i": 1, "rst_ni": 1, "clr_i": 1, "wvalid_i": 1, "wready_o": 1,
    "wdata_i": 8, "rvalid_o": 1, "rready_i": 1, "rdata_o": 8,
    "full_o": 1, "depth_o": 2, "err_o": 1,
}

# Register cell names from the pinned 140-cell JSON (raw backslashes).
WPTR_PRI = r"$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.\gen_secure_ptrs.u_wptr.\gen_cnts[0].u_cnt_flop.$procdff$244"
WPTR_SEC = r"$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.\gen_secure_ptrs.u_wptr.\gen_cnts[1].u_cnt_flop.$procdff$249"
RPTR_PRI = r"$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.\gen_secure_ptrs.u_rptr.\gen_cnts[0].u_cnt_flop.$procdff$244"
RPTR_SEC = r"$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.\gen_secure_ptrs.u_rptr.\gen_cnts[1].u_cnt_flop.$procdff$249"
WPTR_ERR = r"$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.\gen_secure_ptrs.u_wptr.$procdff$239"
RPTR_ERR = r"$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.\gen_secure_ptrs.u_rptr.$procdff$239"
UNDER_RST = "$procdff$234"
STORAGE = "$procdff$227"

# (field, cell name, cell type, width, ARST_VALUE int or None)
REGISTER_PINS = [
    ("wptrPri", WPTR_PRI, "$adff", 2, 0),
    ("wptrSec", WPTR_SEC, "$adff", 2, 3),
    ("rptrPri", RPTR_PRI, "$adff", 2, 0),
    ("rptrSec", RPTR_SEC, "$adff", 2, 3),
    ("wErr", WPTR_ERR, "$adff", 1, 0),
    ("rErr", RPTR_ERR, "$adff", 1, 0),
    ("underRst", UNDER_RST, "$adff", 1, 1),
    ("storage", STORAGE, "$dff", 16, None),
]
REG_ORDER = [r[0] for r in REGISTER_PINS]

MANIFEST_PATH = "external/opentitan/sources-prim-fifo-secure.json"
BASE_MANIFEST_PATH = "external/opentitan/sources.json"
ADDED_UPSTREAM = [
    ("hw/ip/prim/rtl/prim_count.sv",
     "ca250480197b9558b8159072138eece290f1a678bcfe6be32e601c44931c898d", 12206),
    ("hw/ip/prim/rtl/prim_count_pkg.sv",
     "8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df", 595),
    ("hw/ip/prim_generic/rtl/prim_generic_flop.sv",
     "aee23ae22d314f2e9ef672f1d2da4555d29e9a0e0dc2d2b5f8b81f6396a39951", 620),
]
SHIM_PINS = {
    "prim_count_pkg.sv": (
        "external/opentitan/shim/prim-fifo-secure/prim_count_pkg.sv",
        "aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15",
        "hw/ip/prim/rtl/prim_count_pkg.sv",
    ),
    "prim_flop.sv": (
        "external/opentitan/shim/prim-fifo-secure/prim_flop.sv",
        "6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549",
        "hw/ip/prim_generic/rtl/prim_generic_flop.sv",
    ),
    "prim_count.sv": (
        "external/opentitan/shim/prim-fifo-secure/prim_count.sv",
        "c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039",
        "hw/ip/prim/rtl/prim_count.sv",
    ),
    "prim_util_pkg.sv": (
        "external/opentitan/shim/prim_util_pkg.sv",
        "121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920",
        "hw/ip/prim/rtl/prim_util_pkg.sv",
    ),
}
PROBE_SHIM_PINS = {
    "prim_count_pkg.sv": "aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15",
    "prim_flop.sv": "6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549",
    "prim_count.sv": "c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039",
    "prim_util_pkg.sv": "121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def pbits(v) -> int:
    if isinstance(v, int):
        return v
    if isinstance(v, str):
        return int(v, 2)
    raise ValueError(f"bad parameter {v!r}")


def signed(x: int, width: int) -> int:
    return x - (1 << width) if width > 0 and (x >> (width - 1)) & 1 else x


def strip_sv_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


# ---- representation-only shim checks (pure functions; also sabotaged) ----

def pkg_errors(raw: bytes) -> list[str]:
    errs: list[str] = []
    if sha256_bytes(raw) != SHIM_PINS["prim_count_pkg.sv"][1]:
        errs.append("prim_count_pkg shim sha256")
    text = raw.decode("utf-8")
    active = norm_ws(strip_sv_comments(text))
    if not re.search(r"\bpackage\s+prim_count_pkg\s*;", active):
        errs.append("package prim_count_pkg declaration")
    if "typedef logic [3:0] action_mask_t;" not in active:
        errs.append("action_mask_t 4-bit typedef")
    lps = dict((m.group(1), int(m.group(2), 16)) for m in re.finditer(
        r"localparam\s+logic\s*\[3:0\]\s+(\w+)\s*=\s*4'h([0-9A-Fa-f])", active))
    if lps != {"Clr": 0x1, "Set": 0x2, "Incr": 0x4, "Decr": 0x8}:
        errs.append(f"localparam action map {lps!r}")
    if re.search(r"\benum\b", active):
        errs.append("enum keyword remains in active package")
    if re.search(r"\baction_e\b", active):
        errs.append("action_e remains in active package")
    if re.search(r"\b(assign|always|if|for|function)\b", active):
        errs.append("unexpected active logic in prim_count_pkg shim")
    if not re.search(r"\bendpackage\s*:\s*prim_count_pkg\b", active):
        errs.append("endpackage prim_count_pkg")
    return errs


def flop_errors(raw: bytes) -> list[str]:
    errs: list[str] = []
    if sha256_bytes(raw) != SHIM_PINS["prim_flop.sv"][1]:
        errs.append("prim_flop shim sha256")
    text = raw.decode("utf-8")
    if "prim_generic_flop" in text:
        errs.append("upstream module name leaked into prim_flop shim")
    if "module prim_flop #" not in text:
        errs.append("module prim_flop declaration")
    if "prim_generic_flop" in strip_sv_comments(text):
        errs.append("generic flop name in active text")
    rebuilt = raw.replace(b"module prim_flop #", b"module prim_generic_flop #")
    upstream_sha = ADDED_UPSTREAM[2][1]
    if sha256_bytes(rebuilt) != upstream_sha:
        errs.append("rename-only reconstruction does not match upstream generic_flop sha")
    active = norm_ws(strip_sv_comments(text))
    if "always_ff @(posedge clk_i or negedge rst_ni)" not in active or \
            "q_o <= ResetValue;" not in active or "q_o <= d_i;" not in active:
        errs.append("flop active body changed")
    return errs


PRIM_COUNT_ACTIVE_TOKENS = [
    "module prim_count #(",
    "parameter int Width = 2",
    "parameter logic [Width-1:0] ResetValue = '0",
    "parameter bit EnableAlertTriggerSVA = 1",
    "parameter logic [3:0] PossibleActions = 4'hF",
    "localparam int NumCnt = 2;",
    "logic [NumCnt*Width-1:0] cnt_d, cnt_d_committed, cnt_q;",
    "logic [NumCnt*Width-1:0] fpv_force;",
    "assign fpv_force = '0;",
    "for (genvar k = 0; k < NumCnt; k++) begin : gen_cnts",
    "localparam logic [Width-1:0] ResetValueK = (k == 0) ? ResetValue : ({Width{1'b1}} - ResetValue);",
    "assign incr_en = incr_en_i;",
    "assign decr_en = decr_en_i;",
    "assign set_val = set_cnt_i;",
    "assign incr_en = decr_en_i;",
    "assign decr_en = incr_en_i;",
    "assign set_val = {Width{1'b1}} - set_cnt_i;",
    "assign ext_cnt = (decr_en) ? {1'b0, cnt_q[k*Width +: Width]} - {1'b0, step_i} : (incr_en) ? {1'b0, cnt_q[k*Width +: Width]} + {1'b0, step_i} : {1'b0, cnt_q[k*Width +: Width]};",
    "assign oflow = incr_en && ext_cnt[Width];",
    "assign uflow = decr_en && ext_cnt[Width];",
    "assign cnt_sat = (uflow) ? '0 : (oflow) ? {Width{1'b1}} : ext_cnt[Width-1:0];",
    "assign cnt_en = (incr_en ^ decr_en) && ((incr_en && !(&cnt_q[k*Width +: Width])) || (decr_en && !(cnt_q[k*Width +: Width] == '0)));",
    "assign cnt_d[k*Width +: Width] = (clr_i) ? ResetValueK : (set_i) ? set_val : (cnt_en) ? cnt_sat : cnt_q[k*Width +: Width];",
    "assign cnt_d_committed[k*Width +: Width] = commit_i ? cnt_d[k*Width +: Width] : cnt_q[k*Width +: Width];",
    "prim_flop #( .Width(Width), .ResetValue(ResetValueK) ) u_cnt_flop (",
    ".d_i(cnt_d_committed[k*Width +: Width]),",
    "assign cnt_q[k*Width +: Width] = fpv_force[k*Width +: Width] + cnt_unforced_q;",
    "assign sum = (cnt_q[0 +: Width] + cnt_q[Width +: Width]);",
    "assign err_d = (sum != {1'b0, {Width{1'b1}}});",
    "always_ff @(posedge clk_i or negedge rst_ni) begin if (!rst_ni) begin err_q <= 1'b0; end else begin err_q <= err_d; end end",
    "assign err_o = err_q;",
    "assign cnt_o = cnt_q[0 +: Width];",
    "assign cnt_after_commit_o = cnt_d[0 +: Width];",
]


def prim_count_errors(raw: bytes) -> list[str]:
    errs: list[str] = []
    if sha256_bytes(raw) != SHIM_PINS["prim_count.sv"][1]:
        errs.append("prim_count shim sha256")
    text = raw.decode("utf-8")
    no_comments = strip_sv_comments(text)
    idx = no_comments.find("`ifdef INC_ASSERT")
    if idx < 0:
        errs.append("missing `ifdef INC_ASSERT marker")
        return errs
    active_part = no_comments[:idx]
    flat = norm_ws(active_part)
    if "import prim_count_pkg" in flat:
        errs.append("header package import remains")
    if "parameter action_mask_t" in flat:
        errs.append("action_mask_t PossibleActions parameter remains")
    if re.search(r"\bResetValues\b", flat):
        errs.append("two-D ResetValues array remains")
    if re.search(r"\[NumCnt-1:0\]\s*\[Width-1:0\]", flat):
        errs.append("two-D packed array remains")
    if "cnt_q[k]" in flat or "cnt_d[k]" in flat:
        errs.append("2-D indexing remains in active text")
    for tok in PRIM_COUNT_ACTIVE_TOKENS:
        if tok not in flat:
            errs.append(f"active logic token changed/missing: {tok[:50]}")
    return errs


def util_pkg_errors(raw: bytes) -> list[str]:
    errs: list[str] = []
    if sha256_bytes(raw) != SHIM_PINS["prim_util_pkg.sv"][1]:
        errs.append("prim_util_pkg shim sha256")
    text = raw.decode("utf-8")
    active = norm_ws(strip_sv_comments(text))
    if "package prim_util_pkg;" not in active:
        errs.append("package prim_util_pkg")
    if "function automatic integer vbits(input integer value);" not in active:
        errs.append("vbits function signature")
    if "vbits = (value == 1) ? 1 : $clog2(value);" not in active:
        errs.append("vbits assignment form")
    if re.search(r"\breturn\b", active):
        errs.append("upstream return statement remains")
    return errs


def manifest_errors(doc: dict) -> list[str]:
    errs: list[str] = []
    if doc.get("upstream") != "lowRISC/opentitan" or doc.get("commit") != COMMIT:
        errs.append("manifest upstream/commit")
    if doc.get("pin_kind") != "commit":
        errs.append("manifest pin_kind")
    if doc.get("license") != "Apache-2.0" or doc.get("license_sha256") != LICENSE_SHA256:
        errs.append("manifest license")
    if doc.get("base_manifest") != "sources.json":
        errs.append("manifest base_manifest")
    files = {f.get("path"): (f.get("sha256"), f.get("bytes")) for f in doc.get("files", [])}
    for path, sha, size in ADDED_UPSTREAM:
        if files.get(path) != (sha, size):
            errs.append(f"manifest added file pin {path}")
    if len(files) != len(ADDED_UPSTREAM):
        errs.append("manifest added file count")
    inst = doc.get("instance", {})
    want_params = {"Depth": 2, "Width": 8, "Pass": 0, "OutputZeroIfEmpty": 1,
                   "Secure": 1, "NeverClears": 0}
    if inst.get("module") != "prim_fifo_sync" or inst.get("parameters") != want_params:
        errs.append("manifest instance parameters")
    if inst.get("json_path") != JSON_PATH or inst.get("json_sha256") != JSON_SHA256:
        errs.append("manifest json pin")
    if inst.get("cell_count") != 140 or inst.get("adff_cells") != 7 or \
            inst.get("dff_cells") != 1 or inst.get("storage_width") != 16:
        errs.append("manifest cell metadata")
    shims = {s.get("path"): (s.get("sha256"), s.get("upstream")) for s in doc.get("shim", [])}
    for name, (relpath, sha, upstream) in SHIM_PINS.items():
        manifest_rel = relpath.removeprefix("external/opentitan/")
        if manifest_rel not in shims or shims[manifest_rel] != (sha, upstream):
            errs.append(f"manifest shim pin {relpath}")
    if len(shims) != len(SHIM_PINS):
        errs.append("manifest shim count")
    return errs


# ---- pinned JSON image validation ----

def image_errors(raw: bytes, doc: dict) -> list[str]:
    errs: list[str] = []
    if sha256_bytes(raw) != JSON_SHA256:
        errs.append("JSON sha256")
    creator = str(doc.get("creator", ""))
    if YOSYS_VERSION not in creator or YOSYS_SHA1 not in creator:
        errs.append("creator Yosys version/sha1")
    modules = doc.get("modules", {})
    if list(modules) != ["prim_fifo_sync"]:
        errs.append(f"modules {sorted(modules)}")
        return errs
    mod = modules["prim_fifo_sync"]
    cells = mod.get("cells", {})
    if len(cells) != 140:
        errs.append(f"cell count {len(cells)}")
    census = dict(Counter(c.get("type") for c in cells.values()))
    if census != CELL_CENSUS:
        errs.append(f"cell census {census}")
    ports = mod.get("ports", {})
    got_ports = {k: len(v.get("bits", [])) for k, v in ports.items()}
    if got_ports != PORTS:
        errs.append(f"ports {got_ports}")
    if sum(got_ports.values()) != 27:
        errs.append("port bit total")
    seq = {n: c for n, c in cells.items()
           if c.get("type") in ("$adff", "$dff")}
    if set(seq) != {r[1] for r in REGISTER_PINS}:
        errs.append(f"register cell set {sorted(seq)}")
    for field, name, typ, width, arst in REGISTER_PINS:
        c = cells.get(name)
        if not c:
            errs.append(f"missing register {field}")
            continue
        if c.get("type") != typ:
            errs.append(f"{field} type {c.get('type')} != {typ}")
        p = c.get("parameters", {})
        if pbits(p.get("WIDTH", 0)) != width:
            errs.append(f"{field} width")
        if pbits(p.get("CLK_POLARITY", 0)) != 1:
            errs.append(f"{field} CLK_POLARITY")
        if len(c.get("connections", {}).get("Q", [])) != width:
            errs.append(f"{field} Q width")
        if arst is None:
            if any(k.startswith(("ARST", "SRST", "RESET")) for k in p):
                errs.append(f"{field} storage must have no reset")
        else:
            if pbits(p.get("ARST_VALUE", -1)) != arst:
                errs.append(f"{field} ARST_VALUE")
            if pbits(p.get("ARST_POLARITY", -1)) != 0:
                errs.append(f"{field} ARST_POLARITY")
            if len(c.get("connections", {}).get("ARST", [])) != 1:
                errs.append(f"{field} ARST connection")
    return errs


def lean_pin_errors(lean_text: str) -> list[str]:
    errs: list[str] = []
    if JSON_PATH not in lean_text:
        errs.append("Lean pin jsonPath")
    if JSON_SHA256 not in lean_text:
        errs.append("Lean pin jsonSha256")
    if 'yosysVersion := "0.71+164"' not in lean_text:
        errs.append("Lean pin yosysVersion")
    if "cells := 140" not in lean_text:
        errs.append("Lean pin cells")
    if "storageWidth := 16" not in lean_text:
        errs.append("Lean pin storageWidth")
    for _field, name, _typ, _width, _arst in REGISTER_PINS:
        escaped = name.replace("\\", "\\\\")
        if f'"{escaped}"' not in lean_text:
            errs.append(f"Lean pin cell name {name}")
    return errs


# ---- exact 140-cell netlist evaluator ----

class Netlist:
    """The checked-in 140-cell Yosys image, evaluated cell by cell in 2-state."""

    def __init__(self, path: Path) -> None:
        raw = path.read_bytes()
        if sha256_bytes(raw) != JSON_SHA256:
            raise SystemExit(f"JSON sha256 mismatch: {sha256_bytes(raw)}")
        data = json.loads(raw)
        self.mod = next(iter(data["modules"].values()))
        self.cells = self.mod["cells"]
        self.ports = {n: p["bits"] for n, p in self.mod["ports"].items()}
        self.comb = []
        for name, c in self.cells.items():
            if c["type"] not in ("$adff", "$dff"):
                self.comb.append((name, c))
        # topological order by Y-net driver dependencies (counterexample-free)
        prod: dict[int, int] = {}
        for idx, (_name, c) in enumerate(self.comb):
            for b in c["connections"].get("Y", []):
                if isinstance(b, int):
                    prod[b] = idx
        deps: list[set[int]] = []
        for idx, (_name, c) in enumerate(self.comb):
            ds: set[int] = set()
            for port, con in c["connections"].items():
                if port == "Y":
                    continue
                for b in con:
                    if isinstance(b, int) and b in prod:
                        ds.add(prod[b])
            deps.append(ds)
        remaining = set(range(len(self.comb)))
        order: list[int] = []
        while remaining:
            ready = sorted(i for i in remaining if not (deps[i] & remaining))
            if not ready:
                raise SystemExit("combinational cycle in pinned JSON")
            for i in ready:
                order.append(i)
                remaining.remove(i)
        self.order = order

    @staticmethod
    def _word(bits, env: dict[int, int]) -> int:
        v = 0
        for i, b in enumerate(bits):
            if isinstance(b, int):
                bit = env.get(b, 0)
            elif b == "1":
                bit = 1
            elif b == "0":
                bit = 0
            else:
                raise ValueError(f"non-2-state literal {b!r}")
            if bit:
                v |= 1 << i
        return v

    @staticmethod
    def _eval_cell(c, env: dict[int, int]) -> None:
        t = c["type"]
        con = c["connections"]
        p = c.get("parameters", {})
        if t == "$mux":
            res = (Netlist._word(con["B"], env)
                   if Netlist._word(con["S"], env) & 1
                   else Netlist._word(con["A"], env))
        else:
            a = Netlist._word(con["A"], env)
            wa = pbits(p.get("A_WIDTH", len(con["A"])))
            sa = pbits(p.get("A_SIGNED", 0))
            if t == "$not":
                res = ~a
            elif t == "$and":
                res = a & Netlist._word(con["B"], env)
            elif t == "$or":
                res = a | Netlist._word(con["B"], env)
            elif t == "$xor":
                res = a ^ Netlist._word(con["B"], env)
            elif t == "$add":
                b = Netlist._word(con["B"], env)
                wb = pbits(p.get("B_WIDTH", len(con["B"])))
                sb = pbits(p.get("B_SIGNED", 0))
                res = (signed(a, wa) if sa else a) + (signed(b, wb) if sb else b)
            elif t == "$sub":
                b = Netlist._word(con["B"], env)
                wb = pbits(p.get("B_WIDTH", len(con["B"])))
                sb = pbits(p.get("B_SIGNED", 0))
                res = (signed(a, wa) if sa else a) - (signed(b, wb) if sb else b)
            elif t == "$mul":
                b = Netlist._word(con["B"], env)
                wb = pbits(p.get("B_WIDTH", len(con["B"])))
                sb = pbits(p.get("B_SIGNED", 0))
                res = (signed(a, wa) if sa else a) * (signed(b, wb) if sb else b)
            elif t == "$neg":
                res = -(signed(a, wa) if sa else a)
            elif t in ("$eq", "$ne"):
                b = Netlist._word(con["B"], env)
                wb = pbits(p.get("B_WIDTH", len(con["B"])))
                b &= (1 << wb) - 1
                a &= (1 << wa) - 1
                eq = int(a == b)
                res = eq if t == "$eq" else 1 - eq
            elif t == "$reduce_and":
                res = int(a == (1 << wa) - 1)
            elif t == "$logic_not":
                res = 1 - int(a != 0)
            elif t == "$logic_and":
                res = int(a != 0 and Netlist._word(con["B"], env) != 0)
            elif t == "$logic_or":
                res = int(a != 0 or Netlist._word(con["B"], env) != 0)
            elif t == "$shift":
                b = Netlist._word(con["B"], env)
                wb = pbits(p.get("B_WIDTH", len(con["B"])))
                sb = pbits(p.get("B_SIGNED", 0))
                av = signed(a, wa) if sa else a
                sh = signed(b, wb) if sb else b
                res = (av << (-sh)) if sh < 0 else (av >> sh)
            elif t == "$shiftx":
                b = Netlist._word(con["B"], env)
                wb = pbits(p.get("B_WIDTH", len(con["B"])))
                sb = pbits(p.get("B_SIGNED", 0))
                sh = signed(b, wb) if sb else b
                res = 0 if sh < 0 else (a >> sh)
            else:
                raise SystemExit(f"unsupported cell {t}")
        y = con.get("Y", [])
        if y:
            res &= (1 << len(y)) - 1
            for i, net in enumerate(y):
                if isinstance(net, int):
                    env[net] = (res >> i) & 1

    def _set_port(self, env: dict[int, int], name: str, value: int) -> None:
        for i, net in enumerate(self.ports[name]):
            if isinstance(net, int):
                env[net] = (value >> i) & 1

    def _get_port(self, env: dict[int, int], name: str) -> int:
        return self._word(self.ports[name], env)

    def _eval_env(self, state: tuple[int, ...], rst_n: int, wvalid: int,
                  wdata: int, rready: int, clr: int) -> dict[int, int]:
        env: dict[int, int] = {}
        for (_field, name, _typ, width, _arst), val in zip(REGISTER_PINS, state):
            q = self.cells[name]["connections"]["Q"]
            if len(q) != width:
                raise SystemExit(f"Q width mismatch {name}")
            for i, net in enumerate(q):
                if isinstance(net, int):
                    env[net] = (val >> i) & 1
        self._set_port(env, "clk_i", 0)
        self._set_port(env, "rst_ni", rst_n & 1)
        self._set_port(env, "clr_i", clr & 1)
        self._set_port(env, "wvalid_i", wvalid & 1)
        self._set_port(env, "rready_i", rready & 1)
        self._set_port(env, "wdata_i", wdata & 0xFF)
        for idx in self.order:
            self._eval_cell(self.comb[idx][1], env)
        return env

    def _read_outputs(self, env: dict[int, int]):
        return {
            "wready": self._get_port(env, "wready_o"),
            "rvalid": self._get_port(env, "rvalid_o"),
            "rdata": self._get_port(env, "rdata_o"),
            "full": self._get_port(env, "full_o"),
            "depth": self._get_port(env, "depth_o"),
            "err": self._get_port(env, "err_o"),
        }

    def step(self, state: tuple[int, ...], rst_n: int, wvalid: int,
             wdata: int, rready: int, clr: int = 0):
        env = self._eval_env(state, rst_n, wvalid, wdata, rready, clr)
        nxt: list[int] = []
        for _field, name, typ, width, _arst in REGISTER_PINS:
            c = self.cells[name]
            con = c["connections"]
            par = c.get("parameters", {})
            d = self._word(con["D"], env) & ((1 << width) - 1)
            if typ == "$adff":
                arst = self._word(con["ARST"], env) & 1
                pol = pbits(par["ARST_POLARITY"]) & 1
                rstval = pbits(par["ARST_VALUE"]) & ((1 << width) - 1)
                val = rstval if arst == pol else d
            else:
                val = d
            nxt.append(val & ((1 << width) - 1))
        nxt_t = tuple(nxt)
        # Synchronous observation: after the clock edge the combinational
        # outputs reflect the updated register state (same inputs held).
        env_post = self._eval_env(nxt_t, rst_n, wvalid, wdata, rready, clr)
        out = self._read_outputs(env_post)
        return out, nxt_t


# ---- independent Lean hand model transcription ----

def next_pair(p: int, sct: int, incr: bool):
    wrap = incr and (p % 2 == 1)
    set_val = 2 if p < 2 else 0
    p2 = set_val if wrap else ((p + 1) & 3 if incr else p)
    if wrap:
        s2 = (3 - set_val) & 3
    elif incr:
        s2 = 0 if sct == 0 else (sct - 1) & 3
    else:
        s2 = sct
    return p2, s2


def next_pair_variant(p: int, sct: int, incr: bool, variant: str):
    if variant == "primary_no_incr":
        _p2, s2 = next_pair(p, sct, incr)
        return p, s2
    if variant == "secondary_constant":
        p2, _s2 = next_pair(p, sct, incr)
        return p2, sct
    return next_pair(p, sct, incr)


def secure_step(state: tuple[int, ...], rst_n: bool, wvalid: bool,
                wdata: int, rready: bool, variant: str = "good") -> tuple[int, ...]:
    wpri, wsec, rpri, rsec, werr, rerr, under, storage = state
    if not rst_n:
        if variant == "reset_arst":
            return (0, 0, 0, 0, False, False, False, storage)
        if variant == "reset_clear_mem":
            return (0, 3, 0, 3, False, False, True, 0)
        return (0, 3, 0, 3, False, False, True, storage)
    full = ((wpri + 2) % 4 == rpri)
    empty = (wpri == rpri)
    push = bool(wvalid) and not full and not under
    pop = bool(rready) and not empty and not under
    w2, wsec2 = next_pair_variant(wpri, wsec, push, variant)
    r2, rsec2 = next_pair_variant(rpri, rsec, pop, variant)
    werr2 = (wpri + wsec != 3)
    rerr2 = (rpri + rsec != 3)
    if variant == "err_wrong":
        werr2 = (wpri + wsec == 3)  # inverted update: true on healthy states
    if variant == "err_always_true":
        werr2 = True
    storage2 = storage
    if push:
        lane = ((wpri + 1) % 2) if variant == "push_wrong_lane" else (wpri % 2)
        mask = 0xFF << (8 * lane)
        storage2 = (storage & ~mask) | ((wdata & 0xFF) << (8 * lane))
    return (w2, wsec2, r2, rsec2, werr2, rerr2, False, storage2)


def project_g(state: tuple[int, ...]):
    wpri, _wsec, rpri, _rsec, _werr, _rerr, under, storage = state
    return (wpri, rpri, bool(under), storage)


def gen_step(g, rst_n: bool, wvalid: bool, wdata: int, rready: bool):
    wptr, rptr, under, storage = g
    if not rst_n:
        return (0, 0, True, storage)
    push = bool(wvalid) and wptr != (rptr + 2) % 4 and not under
    pop = bool(rready) and wptr != rptr and not under
    w2 = (wptr + 1) % 4 if push else wptr
    r2 = (rptr + 1) % 4 if pop else rptr
    storage2 = storage
    if push:
        lane = wptr % 2
        mask = 0xFF << (8 * lane)
        storage2 = (storage & ~mask) | ((wdata & 0xFF) << (8 * lane))
    return (w2, r2, False, storage2)


def gen_out(g):
    wptr, rptr, under, storage = g
    out_valid = (wptr != rptr) and not under
    out_data = ((storage >> (8 * (rptr % 2))) & 0xFF) if out_valid else None
    in_ready = (wptr != (rptr + 2) % 4) and not under
    return {"outValid": out_valid, "outData": out_data, "inReady": in_ready}


def net_out_to_fifo(out):
    return {
        "outValid": bool(out["rvalid"]),
        "outData": out["rdata"] if out["rvalid"] else None,
        "inReady": bool(out["wready"]),
    }


def state_from_tuple(st):
    wpri, wsec, rpri, rsec, werr, rerr, under, storage = st
    return {
        "wptrPri": wpri, "wptrSec": wsec,
        "rptrPri": rpri, "rptrSec": rsec,
        "wErr": bool(werr), "rErr": bool(rerr),
        "underRst": bool(under), "storage": storage,
    }


def invariant_ok(st) -> bool:
    wpri, wsec, rpri, rsec, werr, rerr, _under, _storage = st
    return (wpri + wsec == 3 and rpri + rsec == 3 and
            not werr and not rerr)


def step_matches_net(net: Netlist, state, rst_n, wvalid, wdata, rready,
                     variant: str = "good") -> bool:
    _, nxt = net.step(state, int(rst_n), int(wvalid), wdata, int(rready))
    want = secure_step(state, rst_n, wvalid, wdata, rready, variant=variant)
    return nxt == want


def main() -> int:
    c = Checker("prim-fifo-secure")

    # ---- 1. pinned JSON image ----
    json_path = ROOT / JSON_PATH
    raw = json_path.read_bytes()
    doc = json.loads(raw.decode("utf-8"))
    c.equal(sha256_bytes(raw), JSON_SHA256, "pinned JSON sha256")
    img_errs = image_errors(raw, doc)
    c.check(not img_errs, f"pinned JSON image validation ({img_errs[:3]})")
    cells = doc["modules"]["prim_fifo_sync"]["cells"]
    c.equal(len(cells), 140, "pinned JSON has 140 cells")
    c.equal(dict(Counter(v["type"] for v in cells.values())), CELL_CENSUS,
            "140-cell census matches contract")
    c.equal(sum(len(v["bits"]) for v in doc["modules"]["prim_fifo_sync"]["ports"].values()),
            27, "12 ports total 27 bits")
    for field, name, typ, width, arst in REGISTER_PINS:
        c.check(name in cells and cells[name]["type"] == typ,
                f"register pin {field} {typ} exists")
        c.equal(pbits(cells[name]["parameters"]["WIDTH"]), width,
                f"register pin {field} width {width}")
        if arst is not None:
            c.equal(pbits(cells[name]["parameters"]["ARST_VALUE"]), arst,
                    f"register pin {field} ARST_VALUE {arst}")
            c.equal(pbits(cells[name]["parameters"]["ARST_POLARITY"]), 0,
                    f"register pin {field} active-low ARST")
        else:
            c.check(not any(k.startswith(("ARST", "SRST", "RESET"))
                            for k in cells[name]["parameters"]),
                    "storage $dff reset-less")

    # ---- 2. external manifest, shim files and representation-only scope ----
    manifest_path = ROOT / MANIFEST_PATH
    manifest_doc = json.loads(manifest_path.read_text(encoding="utf-8"))
    man_errs = manifest_errors(manifest_doc)
    c.check(not man_errs, f"external Secure=1 manifest validation ({man_errs[:3]})")
    base_manifest = json.loads((ROOT / BASE_MANIFEST_PATH).read_text(encoding="utf-8"))
    c.equal(base_manifest.get("commit"), COMMIT, "base #46 manifest commit pin")
    c.equal(base_manifest.get("license_sha256"), LICENSE_SHA256,
            "base #46 manifest license pin")
    for path, sha, size in ADDED_UPSTREAM:
        up = ROOT / "external/opentitan/upstream" / path
        # If the git-ignored upstream tree is materialised locally, verify it too.
        c.check((not up.exists()) or sha256_bytes(up.read_bytes()) == sha,
                f"optional local upstream pin {path}")
    for name, (relpath, sha, _upstream) in SHIM_PINS.items():
        p = ROOT / relpath
        c.check(p.exists(), f"shim exists {relpath}")
        if p.exists():
            c.equal(sha256_bytes(p.read_bytes()), sha, f"shim sha256 {name}")
        probe = ROOT / "research/tasks/prim-fifo-secure/probe/shim" / name
        c.check(probe.exists() and sha256_bytes(probe.read_bytes()) == PROBE_SHIM_PINS[name],
                f"frozen probe shim snapshot sha {name}")
        if p.exists() and probe.exists():
            c.check(p.read_bytes() == probe.read_bytes(),
                    f"promoted shim matches frozen probe snapshot {name}")
    pkg_raw = (ROOT / SHIM_PINS["prim_count_pkg.sv"][0]).read_bytes()
    flop_raw = (ROOT / SHIM_PINS["prim_flop.sv"][0]).read_bytes()
    count_raw = (ROOT / SHIM_PINS["prim_count.sv"][0]).read_bytes()
    util_raw = (ROOT / SHIM_PINS["prim_util_pkg.sv"][0]).read_bytes()
    c.check(not pkg_errors(pkg_raw), "prim_count_pkg enum->localparam transform exact")
    c.check(not flop_errors(flop_raw), "prim_flop rename-only transform reconstructs upstream sha")
    c.check(not prim_count_errors(count_raw), "prim_count active logic preserved (import/4'hF/flat)")
    c.check(not util_pkg_errors(util_raw), "prim_util_pkg reused #46 vbits shim exact")

    # Lean pin metadata consistency (new module only).
    lean_path = ROOT / "SilicaMine/Spec/PrimFifoSecure.lean"
    c.check(lean_path.exists(), "additive Lean module exists")
    if lean_path.exists():
        lean_errs = lean_pin_errors(lean_path.read_text(encoding="utf-8"))
        c.check(not lean_errs, f"Lean pin metadata consistency ({lean_errs[:3]})")

    # ---- 3. exact 140-cell netlist evaluator vs hand model / Gen ----
    net = Netlist(json_path)
    c.equal(len(net.comb), 132, "132 combinational cells evaluated")
    c.equal(len(REGISTER_PINS), 8, "8 sequential register cells total")

    # Reset branch: arbitrary pre-reset register contents and storage bits,
    # clean reset (wvalid=0) holds reset-less storage and loads all ARST values.
    reset_states = [
        (0, 3, 0, 3, 0, 0, 1, 0x0000),
        (1, 2, 2, 1, 0, 0, 0, 0xFFFF),
        (2, 1, 3, 0, 1, 1, 0, 0xA55A),
        (3, 0, 1, 2, 0, 1, 1, 0x5AA5),
        (0, 0, 0, 0, 1, 1, 0, 0x0001),
    ]
    reset_ok = True
    for st in reset_states:
        _, nxt = net.step(st, 0, 0, 0, 0)
        want = secure_step(st, False, False, 0, False)
        if nxt != want or project_g(nxt) != gen_step(project_g(st), False, False, 0, False):
            reset_ok = False
            print(f"reset mismatch: net={nxt} model={want}")
        if nxt[7] != st[7]:
            reset_ok = False
            print(f"reset storage not held: {st[7]:04x} -> {nxt[7]:04x}")
    c.check(reset_ok, "reset branch: arbitrary storage held + ARST state matches model/Gen")

    # Reset with active write when underRst=0: document the known mid-stream
    # reset storage-write caveat (outside the claimed reset-deasserted trajectory).
    caveat_state = (0, 3, 0, 3, 0, 0, 0, 0x0000)
    _, caveat_nxt = net.step(caveat_state, 0, 1, 0x3C, 0)
    c.check(caveat_nxt[7] != 0,
            "mid-stream reset + active write can write storage (documented out-of-scope caveat)")

    # Exhaustive invariant-state transitions (all pointer pairs, both underRst,
    # four handshake combos, three payloads, two storage patterns).
    exhaustive_ok = True
    exhaustive_steps = 0
    for wpri in range(4):
        for rpri in range(4):
            wsec, rsec = 3 - wpri, 3 - rpri
            for under in (0, 1):
                for storage in (0x5AA5, 0xFFFF):
                    st = (wpri, wsec, rpri, rsec, 0, 0, under, storage)
                    if not invariant_ok(st):
                        exhaustive_ok = False
                    for wvalid in (0, 1):
                        for rready in (0, 1):
                            for wdata in (0x00, 0xA5, 0xFF):
                                _, nxt = net.step(st, 1, wvalid, wdata, rready)
                                want = secure_step(st, True, bool(wvalid), wdata, bool(rready))
                                if nxt != want:
                                    exhaustive_ok = False
                                    print(f"exhaustive next mismatch {st} in={(wvalid, rready, wdata)}: {nxt} != {want}")
                                    break
                                if project_g(nxt) != gen_step(project_g(st), True, bool(wvalid), wdata, bool(rready)):
                                    exhaustive_ok = False
                                    print(f"exhaustive Gen projection mismatch {st}")
                                    break
                                if not invariant_ok(nxt):
                                    exhaustive_ok = False
                                    print(f"exhaustive next invariant break {st} -> {nxt}")
                                    break
                                if under == 0 or project_g(nxt)[2] is False:
                                    out, _ = net.step(st, 1, wvalid, wdata, rready)
                                    if net_out_to_fifo(out) != gen_out(project_g(nxt)):
                                        exhaustive_ok = False
                                        print(f"exhaustive output mismatch {st}: {out}")
                                        break
                                exhaustive_steps += 1
    c.check(exhaustive_ok, f"exhaustive invariant transitions ({exhaustive_steps} steps) match hand model/Gen")

    # Random streams: arbitrary initial storage + clean reset then 10 normal
    # steps, 300 sequences = 3,000 normal steps (seed fixed).
    rng = random.Random(148)
    random_ok = True
    normal_steps = 0
    invariant_steps = 0
    storage_patterns = [0x0000, 0xFFFF, 0xA55A, 0x5AA5, 0x3C00, 0x00C3]
    for trial in range(300):
        init_storage = (storage_patterns[trial % len(storage_patterns)]
                        if trial < 60 else rng.randrange(1 << 16))
        # Arbitrary pre-reset register contents; clean reset asserts rst_ni=0
        # with wvalid=0 so the reset-less $dff storage must be held.
        pre = (rng.randrange(4), rng.randrange(4), rng.randrange(4),
               rng.randrange(4), rng.randrange(2), rng.randrange(2),
               rng.randrange(2), init_storage)
        res_out, nxt = net.step(pre, 0, 0, 0, 0)
        want_r = secure_step(pre, False, False, 0, False)
        if nxt != want_r or nxt[7] != init_storage:
            random_ok = False
            print(f"random reset mismatch trial={trial}: {nxt} != {want_r}")
            break
        if project_g(nxt) != gen_step(project_g(pre), False, False, 0, False):
            random_ok = False
            print(f"random reset Gen mismatch trial={trial}")
            break
        if not invariant_ok(nxt):
            random_ok = False
            print(f"random reset invariant break trial={trial}: {nxt}")
            break
        invariant_steps += 1
        st = nxt
        g = project_g(st)
        for cyc in range(10):
            wvalid = rng.randrange(2)
            rready = rng.randrange(2)
            wdata = rng.randrange(256)
            out, nxt = net.step(st, 1, wvalid, wdata, rready)
            want = secure_step(st, True, bool(wvalid), wdata, bool(rready))
            if nxt != want:
                random_ok = False
                print(f"random next mismatch trial={trial} cyc={cyc}: {nxt} != {want}")
                break
            g2 = gen_step(g, True, bool(wvalid), wdata, bool(rready))
            if project_g(nxt) != g2:
                random_ok = False
                print(f"random Gen projection mismatch trial={trial} cyc={cyc}")
                break
            if not invariant_ok(nxt) or out["err"] != 0:
                random_ok = False
                print(f"random invariant/err break trial={trial} cyc={cyc}: {nxt} err={out['err']}")
                break
            if net_out_to_fifo(out) != gen_out(g2):
                random_ok = False
                print(f"random output mismatch trial={trial} cyc={cyc}: {out} vs {gen_out(g2)}")
                break
                # (synchronous outputs after the edge reflect nxt/g2)
            st, g = nxt, g2
            normal_steps += 1
            invariant_steps += 1
        if not random_ok:
            break
    c.check(random_ok, f"300 random reset+10 streams: {normal_steps} normal steps match model/Gen")
    c.check(invariant_steps >= 500,
            f"reachable complement/error invariant checked on {invariant_steps} >= 500 steps")
    c.check(normal_steps >= 3000, f"{normal_steps} >= 3000 normal projection steps")

    # Netlist-only random rst/clr invariant stream (600 steps; clr_i is a
    # non-claim for projection but prim_count's Clr keeps the sum = 3 / error 0).
    inv_rng = random.Random(0x148)
    inv_ok = True
    inv_steps = 0
    st = (0, 3, 0, 3, 0, 0, 1, 0xA55A)
    for _ in range(600):
        rst_n = 0 if inv_rng.random() < 0.08 else 1
        clr = 0 if inv_rng.random() < 0.8 else 1
        wvalid = inv_rng.randrange(2)
        rready = inv_rng.randrange(2)
        wdata = inv_rng.randrange(256)
        out, st = net.step(st, rst_n, wvalid, wdata, rready, clr=clr)
        if not invariant_ok(st) or out["err"] != 0:
            inv_ok = False
            print(f"random rst/clr invariant break at step {inv_steps}: {st} err={out['err']}")
            break
        inv_steps += 1
    c.check(inv_ok and inv_steps == 600,
            "600 random rst/clr netlist steps keep sum=3 and err=0")

    # Full FIFO / empty state output and handshake checks.
    full_st = (2, 1, 0, 3, 0, 0, 0, 0x2211)
    out, nxt = net.step(full_st, 1, 1, 0x3C, 0)
    c.equal((out["full"], out["wready"], out["rvalid"], out["rdata"]),
            (1, 0, 1, 0x11), "full state outputs (push blocked, head readable)")
    c.equal(nxt, (2, 1, 0, 3, 0, 0, 0, 0x2211), "full state push blocked")
    empty_st = (0, 3, 0, 3, 0, 0, 0, 0x2211)
    out, nxt = net.step(empty_st, 1, 0, 0, 1)
    c.equal((out["full"], out["wready"], out["rvalid"]),
            (0, 1, 0), "empty state outputs (pop blocked)")
    c.equal(nxt, empty_st, "empty state pop blocked")

    # ---- 4. sabotage variants: each MUST be detected ----
    probe_state = (0, 3, 0, 3, 0, 0, 0, 0x5AA5)
    push_args = (True, True, 0x3C, False)
    for variant, st, args, label in [
        ("primary_no_incr", probe_state, push_args, "primary no-increment"),
        ("secondary_constant", probe_state, push_args, "secondary constant"),
        ("err_wrong", probe_state, push_args, "incorrect error update"),
        ("err_always_true", probe_state, push_args, "error always true"),
        ("reset_arst", (2, 1, 3, 0, 1, 1, 0, 0xA55A), (False, False, 0, False),
         "wrong reset ARST"),
        ("reset_clear_mem", (0, 3, 0, 3, 0, 0, 0, 0xA55A), (False, False, 0, False),
         "storage clear on reset"),
        ("push_wrong_lane", probe_state, push_args, "wrong push lane"),
    ]:
        c.check(not step_matches_net(net, st, *args, variant=variant),
                f"sabotage detected: {label}")

    # JSON SHA/cell/register-pin mismatch sabotage.
    c.check(bool(image_errors(raw + b" ", doc)),
            "sabotage detected: JSON SHA mismatch")
    bad_cell_doc = copy.deepcopy(doc)
    del bad_cell_doc["modules"]["prim_fifo_sync"]["cells"][STORAGE]
    c.check(bool(image_errors(raw, bad_cell_doc)),
            "sabotage detected: JSON cell census/count mismatch")
    bad_reg_doc = copy.deepcopy(doc)
    bad_reg_doc["modules"]["prim_fifo_sync"]["cells"][RPTR_SEC]["parameters"]["ARST_VALUE"] = "00"
    c.check(bool(image_errors(raw, bad_reg_doc)),
            "sabotage detected: register ARST pin mismatch")
    bad_port_doc = copy.deepcopy(doc)
    bad_port_doc["modules"]["prim_fifo_sync"]["ports"]["rdata_o"]["bits"] = \
        bad_port_doc["modules"]["prim_fifo_sync"]["ports"]["rdata_o"]["bits"][:7]
    c.check(bool(image_errors(raw, bad_port_doc)),
            "sabotage detected: port width mismatch")

    # Shim transform sabotage.
    bad_pkg = pkg_raw.replace(b"Clr  = 4'h1", b"Clr  = 4'h9")
    if bad_pkg == pkg_raw:
        bad_pkg = pkg_raw.replace(b"4'h1", b"4'h9")
    c.check(bool(pkg_errors(bad_pkg)),
            "sabotage detected: prim_count_pkg localparam value changed")
    bad_flop = flop_raw.replace(b"q_o <= d_i;", b"q_o <= ~d_i;")
    c.check(bool(flop_errors(bad_flop)),
            "sabotage detected: prim_flop body changed")
    bad_count = count_raw.replace(b"PossibleActions = 4'hF", b"PossibleActions = 4'h7")
    c.check(bool(prim_count_errors(bad_count)),
            "sabotage detected: prim_count possible-actions default changed")
    bad_manifest = copy.deepcopy(manifest_doc)
    bad_manifest["files"][0]["sha256"] = "0" * 64
    c.check(bool(manifest_errors(bad_manifest)),
            "sabotage detected: manifest upstream pin changed")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
