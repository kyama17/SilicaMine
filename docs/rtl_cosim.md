# RTL Co-Simulation Suite

Executable, self-checking tests that anchor the reference SystemVerilog under
`rtl/` to concrete input/output behaviour.  The Lean 4 side of SilicaMine is
already proved; this suite adds a second, independent evidence channel for seven
of the RTL files: a simulator that actually executes the Verilog.

Status (2026-12-02): **7 / 7 cases PASS**, tool **Icarus Verilog 12.0 (stable)**.

---

## 1. What this is (and is not)

**What it is.**  For each covered block, a testbench in `rtl/tb/` instantiates
the *unmodified* RTL with explicit parameter overrides, drives a handful of
deterministic corner vectors, and compares the RTL outputs against values
computed from the Lean theorem statements for that block.  The comparison is
self-checking: every check prints `PASS ...` or `FAIL ...`, and the testbench
calls `$fatal` (non-zero exit) if any check failed.

**What it is not.**  This is **simulation evidence, not a refinement proof**.

* It checks the vectors that are written down, not all inputs.  A passing run
  says "these corner cases behave as the Lean specification predicts"; it does
  not say "the RTL implements the Lean function for every input".
* It does **not** close the model-to-RTL gap.  The correspondence between an
  RTL register and a Lean state field (`SkidState.main`, `List α` queue, …) is a
  human mapping, recorded in `docs/rtl_correspondence.md` and
  `docs/HANDOFF.md`, not something the simulator proves.  Simulation can only
  falsify a claimed behaviour, never establish the refinement relation.
* Icarus Verilog is a functional, event-driven simulator.  There is no timing
  analysis, no gate-level or synthesis-correlation check, no metastability or
  CDC analysis, and no formal property checking here.
* The testbenches assume the four-state (`X`) discipline of `!==`: an
  uninitialised or `X` output fails the check rather than silently passing.
  That is a sanity net, not an X-propagation proof.

In short: the Lean theorems are the proof; this suite is a regression harness
that would catch an RTL regression (or a wrong corner case) immediately.

---

## 2. Running it

```sh
cd /home/yamamoto/SilicaMine
python3 scripts/rtl_cosim.py
```

Exit code `0` means: every selected case compiled, ran, printed at least one
`PASS` line, and printed no `FAIL` line.  Tail of the reference run:

```
    | PASS axi4_lite: skew c=2: B valid at u+c+1=5
    | PASS axi4_lite: backpressure: B held valid at cycle 6
    | PASS axi4_lite: witness: B cycles 4/5/6 for l=0/1/2 (not constant)
    | PASS axi4_lite: read: R data is the written 0xAB
    | PASS axi4_lite: all 74 checks passed
    | /home/yamamoto/SilicaMine/rtl/tb/tb_axi4_lite_slave.sv:304: $finish called at 706000 (1ps)

summary: 7/7 cases PASS, 0 FAIL
overall: PASS
```

Options:

| Option | Meaning |
|---|---|
| `--case NAME` | run only that case (repeatable; `a,b` also accepted) |
| `--json` | print a JSON summary (per-case exit codes, PASS/FAIL counts, timings) |
| `--list` | list case names, RTL files, testbenches |
| `--scratch DIR` | artifact directory (default: a fresh dir under `/tmp/opencode`) |
| `--timeout S` | per-step timeout (default 180 s) |

The runner never writes inside `rtl/`; compiled `.vvp` files and logs go to the
scratch directory printed in the header.  `SILICAMINE_COSIM_SCRATCH` overrides
the default scratch location (handy in CI); the path is printed either way.

### Toolchain

The suite needs Icarus Verilog 12.  The runner resolves the tools as:

1. `iverilog` / `vvp` on `PATH`;
2. `$IVERILOG_HOME/bin`;
3. `~/.local/iverilog/bin` (the extraction used in this workspace).

If none of those exist it prints an error and exits `2` — it never tries to
install or rebuild the tool.  When a prefix-style install keeps the compiler
passes under `lib/<triple>/ivl` (as the `~/.local/iverilog` tree does), the
runner passes `-B <that dir>` so `iverilog` finds `ivl`/`ivlpp`; this is
detected automatically and recorded in the JSON summary as `ivl_base`.

Version used for the reference run:

```
Icarus Verilog version 12.0 (stable)
Icarus Verilog runtime version 12.0 (stable)
```

Each case is compiled as:

```sh
iverilog -g2012 -B ~/.local/iverilog/lib/x86_64-linux-gnu/ivl \
    -o <scratch>/<case>.vvp rtl/<mod>.sv rtl/tb/tb_<mod>.sv
vvp <scratch>/<case>.vvp
```

`-g2012` is required: the RTL uses `logic`, `always_comb`/`always_ff`,
`unique case`, and `int` loop variables.  For the two files that use
`unique case`, Icarus warns `Case unique/unique0 qualities are ignored` on
stderr; that warning is harmless and does not affect the exit status.

---

## 3. Coverage

| RTL file | Testbench | What is checked | Lean theorem(s) it is evidence for |
|---|---|---|---|
| `rtl/rca.sv` | `rtl/tb/tb_rca.sv` | 12 vectors: sum and `cout` at `WIDTH=8` and `WIDTH=4` (carry-in, carry-out, all-ones wraparound) | `rca_toNat`, `rca_eq_add`, `rca_cout_iff`, `rca_comm`, `rca_zero` |
| `rtl/prefix_adder.sv` | `rtl/tb/tb_prefix_adder.sv` | 13 vectors: the `tb_rca` corner set at `WIDTH=8`, replayed at `WIDTH=16` (four prefix stages) | `prefixAdder_eq_rca`, `prefixAdder_toNat`, `prefixAdder_eq_add`, `prefixAdder_cout_iff`, `prefixOp_assoc` |
| `rtl/multiplier.sv` | `rtl/tb/tb_multiplier.sv` | 14 products at `W=4` and `W=8`, full 2W-bit result compared; includes 15*15, 200*100, 255*255 | `mul_toNat`, `mul_eq_mul`, `mul_comm`, `mul_zero`, `mul_one` |
| `rtl/skid_buffer.sv` | `rtl/tb/tb_skid_buffer.sv` | 40 checks: reset, zero-bubble stream, backpressure stall, skid promotion, drain, async reset, golden-FIFO order | `skid_reset_safe`, `skid_zero_bubble_streaming`, `skid_output_stable`, `skid_bounded_occupancy`, `skid_data_integrity`, `skid_inv_holds` |
| `rtl/sync_fifo.sv` | `rtl/tb/tb_sync_fifo.sv` | 41 checks at `DEPTH=4`: fill, overflow rejection, drain order, push/pop overlap, async reset | `fifo_reset_safe`, `fifo_outValid_iff`, `fifo_bounded_occupancy`, `fifo_data_integrity`, `fifo_output_stable` |
| `rtl/rr_arbiter.sv` | `rtl/tb/tb_rr_arbiter.sv` | 22 checks at `N_REQ=4` and `N_REQ=2`: two-request rotation, single/idle requests, all-request priority, one-hot and work conservation | `arbiter_onehot0`, `arbiter_grant_implies_req`, `arbiter_work_conserving`, `arbiter_starvation_free`, `grantShape_holds` |
| `rtl/axi4_lite_slave.sv` | `rtl/tb/tb_axi4_lite_slave.sv` | 74 checks at `ADDR_W=2`, `DATA_W=8`: AW/W skews `c=0,1,2` with B at `u+c+1`, `bready=0` backpressure stability, the no-constant-latency witness (AW@3, W@3+`l`, B@4+`l`), write `0xAB` then read it back | `axi_write_cost_eq`, `axi_slave_b_stable`, `axi_write_no_const_latency`, `writeMem` |

(The per-case counts are check counts; the runner additionally counts the
closing `PASS <mod>: all N checks passed` summary line.)

### Corner cases in detail

* **`rca`** — `WIDTH=8`: 3+5 (no carry), 200+100 (carry-out, sum 44), 3+5+cin,
  255+0+cin (wrap to 0), 255+255 (254, carry), 255+255+cin (255, carry), 0+0,
  127+128 (no carry boundary).  `WIDTH=4`: 3+5, 15+1 (wrap), 15+15, 10+5+cin.
* **`prefix_adder`** — the same 8 vectors at `WIDTH=8`, then at `WIDTH=16`:
  0x1234+0x4321, 0xFFFF+1, 0xFFFF+0xFFFF+cin, 0x8000+0x8000, 0x00FF+0xFF00.
* **`multiplier`** — `W=4`: 2*5, 3*5, 15*15, 0*7, 1*9, 5*3.  `W=8`: 2*5, 3*5,
  15*15, 200*100, 255*255, 128*2, 0*255, 100*200.
* **`skid_buffer`** — reset; 8-beat stream with `out_ready=1` (checked every
  cycle for no bubble, one-cycle latency, and `in_ready` never dropping);
  stall with `out_ready=0` (output stable, one beat enters the skid,
  `in_ready` drops, the following beat is rejected); promotion of the skid
  entry on release; drain; async reset while occupied.  A golden FIFO
  enqueues every `in_valid && in_ready` beat and dequeues every
  `out_valid && out_ready` beat, comparing `out_data` and requiring
  `pushes == pops` at the end.
* **`sync_fifo`** — reset; fill to `DEPTH` with `in_ready` high at occupancy
  0..3 and low at 4; overflow attempt rejected (no push, head unchanged);
  drain order 0xA1..0xA4; push+pop overlap at occupancy 0 and at occupancy 3
  (occupancy unchanged); a write attempt while full is refused because
  `in_ready` is already low; refill; async reset mid-stream.  Same golden-FIFO
  scoreboard as the skid buffer.
* **`rr_arbiter`** — reset; `{0,1}` under constant load rotates 0→1→0→1;
  `{2,3}` rotates 2→3→2; single requests 0/1/3; no request gives no grant;
  all-request priority follows the pointer through 2→3→0.  Each step also
  asserts the grant is one-hot or zero, that `grant ⊆ req`, and that a
  pending request is granted on the next cycle.  `N_REQ=2` repeats the
  rotation on the `PTR_W=1` path.
* **`axi4_lite`** — reset; for `c = 0, 1, 2`, AW at `u=2`, W at `u+c`, and B
  checked in *every* cycle of the window: it is valid exactly at `u+c+1` and
  nowhere else (response cycle 3/4/5), with a single `OKAY` beat.  `bready=0`
  for six cycles after a commit holds `B` valid and `OKAY` and keeps
  `awready`/`wready` low; `bready=1` then drops it.  The no-constant-latency
  witness issues AW at 3 and W at `3+l` for `l=0,1,2`; the cycle-local spec is
  empty at cycle 4 in every case while B appears at `4+l`, so the response cycle
  moves with `l` (4/5/6).  Finally a write of `0xAB` to address 1 is read back
  through AR/R one cycle later.

### Notes on the mapping

* `docs/rtl_correspondence.md` gives signal-level tables only for `rca.sv`,
  `skid_buffer.sv`, and `axi4_lite_slave.sv`.  For `prefix_adder.sv`,
  `multiplier.sv`, `sync_fifo.sv`, and `rr_arbiter.sv` the module-level
  correspondence is recorded in `docs/HANDOFF.md`
  (`Arithmetic` / `Protocol` tables) and `docs/survey_itp_hardware.md`; the
  theorem names in the table above are the entry points for each block.
* The Lean models are width-generic (`∀ W`, `∀ N`, `α` arbitrary); the
  testbenches instantiate two concrete sizes per block.  That is the gap
  between "checked at these sizes" and "proved for all sizes" — the proof
  covers the general case, the simulation only samples it.
* `sync_fifo`'s Lean model tracks a list of arbitrary depth `N`; the RTL uses
  `DEPTH=4` here.  `skid_buffer` is data-width generic (`DATA_W=8` in the
  testbench, `α` in Lean).  `rr_arbiter`'s Lean model uses `N+1` requesters
  for `N`; the RTL uses `N_REQ` directly, and the testbench fixes `N_REQ` to
  4 and 2.
* `valid`/`ready` blocks are driven by a 10 ns clock (`always #5 clk = ~clk`)
  with inputs applied between edges and outputs sampled 1 ns after the edge,
  matching the registered (`always_ff`) nature of the RTL.  The arbiter's
  registered grant is therefore checked one cycle after the requests that
  produced it, exactly as `arbEval_succ_grant` states it in Lean.

### Modules deliberately not covered

`rtl/tilelink_ul_slave.sv`, `rtl/mxfp8_dot.sv`, `rtl/systolic_pe.sv`,
`rtl/sat_accum.sv`, and `rtl/approx_mul.sv` have no case in this suite.  They
are not out of scope in principle, but each needs a protocol driver or a
floating-point stimulus generator that is a project of its own; the seven
blocks above are the combinational datapath and single-clock valid/ready cores
that a handful of vectors can pin down meaningfully.

---

## 4. Adding a case

1. Write `rtl/tb/tb_<mod>.sv` that instantiates `rtl/<mod>.sv`, prints
   `PASS ...` / `FAIL ...` lines whose text starts with the module name (one
   `PASS` per check), and calls `$fatal(1, ...)` if anything failed.
2. Add a `Case(name=..., rtl=..., tb=..., description=...)` entry to `CASES`
   in `scripts/rtl_cosim.py`.
3. `python3 scripts/rtl_cosim.py --case <mod>` and confirm exit code `0`.

Keep testbenches deterministic: no `$random`, no time-based races, and drive
every input explicitly after reset so an `X` can never be mistaken for a pass.

---

## 5. Files

```
rtl/tb/tb_rca.sv            rca: sum/cout corner vectors at W=8 and W=4
rtl/tb/tb_prefix_adder.sv   prefix adder: same vectors at W=8, W=16
rtl/tb/tb_multiplier.sv     multiplier: exact 2W-bit products at W=4, W=8
rtl/tb/tb_skid_buffer.sv    skid buffer: streaming, stall, promotion, reset
rtl/tb/tb_sync_fifo.sv      FIFO: fill, overflow, drain, overlap, reset
rtl/tb/tb_rr_arbiter.sv     arbiter: rotation, work conservation, N=4 and N=2
rtl/tb/tb_axi4_lite_slave.sv AXI4-Lite write cost, backpressure, readback
scripts/rtl_cosim.py        runner (stdlib only, PATH/prefix tool discovery)
docs/rtl_cosim.md           this document
```
