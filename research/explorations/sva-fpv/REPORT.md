# T-013 probe5: SVA/FPV generation evaluation (rr_arbiter / sync_fifo)

Evaluation of candidate assertion sets with a two-stage tool flow:
Verilator 5.055 concurrent-SVA lint plus Yosys 0.71/SBY immediate-assert
wrappers (BMC/cover/induction attempt), and simple RTL mutation kill rates.

## Scope and non-claims

- Targets: `rtl/rr_arbiter.sv` (N_REQ=4) and `rtl/sync_fifo.sv`
  (DEPTH=4, DATA_W=8); both RTL inputs and existing regression scripts are
  read-only and SHA-256 pinned.
- Property sets: `baseline` (hand-written simple safety/simulation-style
  assertions) and `generated` (template-generated monitor/reference
  properties). **No LLM generation was performed** (no API in this
  environment); no pseudo-LLM results are reported.
- Formal results are **bounded BMC depth 8** (plus an induction attempt
  recorded separately, not required for success). Cover-witness runs check
  non-vacuous reachability; broken-property controls must fail with a CEX.
- Mutation kill rates are measured on a small synthetic mutant set
  (7 simple SV edits) for internal property-set comparison only; not a
  general assertion-quality benchmark.
- Not claimed: complete SystemVerilog/SVA support, unbounded proof of all
  properties, industrial FPV, LLM superiority, new RTL/OpenTitan
  vulnerabilities, new mathematical theorems, or publication/artifact
  metadata changes.

## Provenance, tools and inputs

- Probe id: `sva-fpv`; fixed placeholder seed `0x0` (0); none; deterministic formal runs, fixed placeholder seed 0.
- Builder script: `sva_probe.py` (SHA-256 `61907b7b0037888d0962da04ca2f943bfd2c927a875536f125d662a6fb672864`).
- Python: 3.12.3; platform `Linux-6.8.0-155-generic-x86_64-with-glibc2.39`.

| tool | version | expected match |
|---|---|---|
| yosys | `Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)` | True |
| sby | `SBY v0.71-7-gb21f778` | True |
| verilator | `Verilator 5.055 devel rev v5.054-474-geb5a00532 (mod)` | True |
| bitwuzla | `0.9.1` | True |

- Tool resolution source: `documented_local_fallback`.
- Acquisition/provisioning: Preinstalled YosysHQ oss-cad-suite unpacked at volatile /tmp/opencode/ocs-second/oss-cad-suite (not committed). Resolved from --tools-bin, OSS_CAD_SUITE_BIN, PATH, or documented local fallback; versions checked: Yosys 0.71+164 (git sha1 9e75a4385), SBY v0.71-7-gb21f778, Verilator 5.055, bitwuzla 0.9.1. Re-provision with matching oss-cad-suite or pass --tools-bin.
- SBY command: `sby -f job.sby (mode bmc depth 8 / cover depth 8 with -DWITNESS / prove depth 8; engines smtbmc bitwuzla; read -formal wrapper.sv dut.sv; prep -top <top>)`
- Verilator command: `verilator --lint-only -Wall --top-module <top> sva/<file>.sv`
- Yosys concurrent-SVA negative command: `yosys -q -p 'read_verilog -sv -formal sva/<file>.sv'`
- Reproduce: `python3 research/explorations/sva-fpv/run.py`.

| role | path | size | SHA-256 | expected match |
|---|---|---:|---|---|
| pinned_input | `rtl/rr_arbiter.sv` | 1356 | `1e9d7585e296950b1c0d87726a08a059e808b9bbf1152a76d5c2164ffc50060f` | True |
| pinned_input | `rtl/tb/tb_rr_arbiter.sv` | 5465 | `e4003d7a5a4bb75c41c5fbfcee6bff5b7a22515f1a8a6077059fc9fb9d9b3b2a` | True |
| pinned_input | `rtl/sync_fifo.sv` | 1740 | `74e86b9d4c0862d2b95e37dce98c9bea66f21181b4f951e740b728a89822f385` | True |
| pinned_input | `rtl/axi4_lite_slave.sv` | 5648 | `8b0f4b7d4c9b2ed5929bd3d0daa45f928ac7664ed2edda365b3d1e5a373e2c58` | True |
| pinned_input | `rtl/tb/tb_axi4_lite_slave.sv` | 11060 | `78e3983dd7c94a44be5e7073f39f4dad0599301a5eccd3dd030931896500ac02` | True |
| pinned_input | `scripts/rtl_cosim.py` | 17113 | `4031b3452e8486fb95a26805a00c896d23f7e3e4ba421242964a95eef0804b10` | True |
| pinned_input | `scripts/crosscheck/xbar-liveness.py` | 16351 | `20b22702d24069cbecb20c853737892352378862d69e3a5401ac2c37003878cd` | True |
| pinned_input | `SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean` | 21564 | `cfd26eb12b97a3b98fb0dc8aedcd1818ce8f5905eb4b8697e5f16bc128affa2d` | True |
| pinned_input | `research/tasks/xbar-liveness/contract.json` | 15108 | `27ad4e7e53f34cd8d3b3d732418b3b108e8c6eb71b45926bdf57275ac5ed71c6` | True |
| harness_or_regression | `research/explorations/sva-fpv/harness/rr_arbiter_baseline.sv` | 1338 | `0b758e771d6d12a6f98c7ac1f44f196396be322c30dd5c2f67bd9200fe99eb80` | True |
| harness_or_regression | `research/explorations/sva-fpv/harness/rr_arbiter_generated.sv` | 2910 | `b238952a6f5318202d544d5ee95f9aac99d9a2685d9ed23297ae3120e03376d8` | True |
| harness_or_regression | `research/explorations/sva-fpv/harness/sync_fifo_baseline.sv` | 2118 | `72db074587f2a996b62495c25ce89cb1ee54e02fa4805402df706d3ae1b4e608` | True |
| harness_or_regression | `research/explorations/sva-fpv/harness/sync_fifo_generated.sv` | 3227 | `aebc59c03cc1230ac260c5774ac2e2c88d975629207bab53baad8b6c7e74ff70` | True |
| harness_or_regression | `research/explorations/sva-fpv/sva/rr_arbiter_concurrent.sv` | 966 | `269230c1da6ba1adb1448445a1fa46276ab2d554ada59c5a7d8e67c1192f4c64` | True |
| harness_or_regression | `research/explorations/sva-fpv/sva/sync_fifo_concurrent.sv` | 1208 | `6fe8eb3671e16a233962cf572e22694fa259537f9827d5707c5a968d3e1713b0` | True |
| harness_or_regression | `scripts/crosscheck/rtl-arbiter.py` | 6028 | `d32566da5b3269a94aeaa00f4b7633f32cc11f3f74ccbcf12a5417185b32cc37` | True |
| harness_or_regression | `scripts/crosscheck/sync-fifo-rtl.py` | 5830 | `0981b8176b34707af529f5f644189f4193683503623d3d53d2ad76055c5f7640` | True |
| harness_or_regression | `scripts/crosscheck/prim-fifo-secure.py` | 45958 | `ab310bbe2b189fddd9d5b69158481ce1c9766ad79d1bd0504fad8b09c5bfe27a` | True |
| harness_or_regression | `scripts/audit_stats.py` | 5763 | `3c3f373e23085be797e960068d8babb1ac53e5fc82d8df774402f642fb2325dd` | True |
| harness_or_regression | `scripts/claims.py` | 11177 | `34b4da9c121b3c38f346ef846d33ba7c71754a9d6b18a7b9779c77ab96fdd357` | True |

## SVA/SystemVerilog interop (two-stage flow)

Conversion rules: concurrent SVA candidate strings are syntax-checked
with Verilator `--lint-only -Wall`. Yosys 0.71's formal frontend cannot
parse concurrent SVA (`assert property`, `property ... endproperty`),
so the same properties are expressed as immediate `assert(...)` inside
wrapper modules using `prev_*` registers, monitor counters/queues, an
initial-reset assumption (`if (!f_past_valid) assume(!rst_n);`), and
history monitors equivalent to `$past`/temporal references.

### Verilator concurrent-SVA lint

| target | path | status | exit | log |
|---|---|---|---:|---|
| rr_arbiter | `research/explorations/sva-fpv/sva/rr_arbiter_concurrent.sv` | pass | 0 | `logs/verilator_lint_rr_arbiter.log` |
| sync_fifo | `research/explorations/sva-fpv/sva/sync_fifo_concurrent.sv` | pass | 0 | `logs/verilator_lint_sync_fifo.log` |

### Yosys 0.71 concurrent-SVA negative result

| target | path | exit | errors | rejected as expected | log |
|---|---|---:|---|---|---|
| rr_arbiter | `research/explorations/sva-fpv/sva/rr_arbiter_concurrent.sv` | 1 | `['ERROR: syntax error, unexpected TOK_PROPERTY']` | True | `logs/yosys_concurrent_sva_negative_rr_arbiter.log` |
| sync_fifo | `research/explorations/sva-fpv/sva/sync_fifo_concurrent.sv` | 1 | `['ERROR: syntax error, unexpected TOK_PROPERTY']` | True | `logs/yosys_concurrent_sva_negative_sync_fifo.log` |

- Status policy: `pass = SBY DONE(PASS); cex = counterexample/failure; timeout/inconclusive/unsupported/unknown are never pass or killed; mutant killed means status==cex on mutant run`
- Detection definitions: `{'golden_pass': 'all golden immediate-assertion wrappers return SBY BMC PASS at depth 8', 'mutant_killed': 'SBY returns a counterexample/failure (status cex) for the mutant under the given property set; timeout/inconclusive/unsupported are not killed', 'kill_rate': 'killed mutants / total mutants for that target and property set', 'nonvacuity': 'cover-witness run passes and reaches at least all declared cover statements; broken-property control must fail (CEX)', 'sva_interop': 'Verilator lint accepts concurrent SVA syntax (exit 0); Yosys 0.71 built-in read_verilog rejects concurrent SVA (recorded negative); Yosys formal verification uses immediate assertion wrappers'}`
- Candidate groups: baseline provenance `hand-authored/template baseline properties derived from RTL spec, Lean theorem names, and memo examples`; generated provenance `template-generated monitor/reference property set (pointer/occupancy/queue monitors and bounded fairness counters)`; LLM used: `False` — No LLM API available; no LLM candidates were generated and no pseudo-LLM results are reported.
- Induction conditions: `SBY mode prove, depth 8, smtbmc bitwuzla, basecase depth 8 + k-induction over the same wrapper`; extra invariants: `none added beyond wrapper monitor registers and initial reset assumption`; observed: only rr_baseline induction attempt passed; rr_generated, fifo_baseline, fifo_generated were inconclusive (recorded separately, never counted as pass); claim: bounded BMC depth 8 is the primary evidence; no unbounded proof is claimed
- Bounded scope: BMC depth 8; cover-witness depth 8; induction attempt depth 8; fairness property is a bounded wait-counter invariant, not an unbounded starvation-free liveness theorem

### Assertion catalog (SVA source text and immediate conversion)

| id | set | group | meaning | concurrent SVA text | immediate wrapper form | wrapper line |
|---|---|---|---|---|---|---:|
| `RR_B1` | rr_baseline | baseline | one-hot-or-zero grant | `assert property (@(posedge clk) disable iff (!rst_n) (grant & (grant - 1)) == 0);` | `assert((grant & (grant - 4'b0001)) == 4'b0000);` | 26 |
| `RR_B2` | rr_baseline | baseline | grant subset of previous request | `assert property (@(posedge clk) disable iff (!rst_n) (grant & ~$past(req)) == 0);` | `assert((grant & ~prev_req) == 4'b0000);` | 29 |
| `RR_B3` | rr_baseline | baseline | previous request zero implies grant zero | `assert property (@(posedge clk) disable iff (!rst_n) ($past(req) == 0 |-> grant == 0));` | `assert((prev_req != 4'b0000) || (grant == 4'b0000));` | 32 |
| `RR_B4` | rr_baseline | baseline | work conservation: nonzero previous request implies grant | `assert property (@(posedge clk) disable iff (!rst_n) ($past(req) != 0 |-> grant != 0));` | `assert((prev_req == 4'b0000) || (grant != 4'b0000));` | 35 |
| `RR_G1` | rr_generated | generated | exact cyclic-priority grant from tracked pointer monitor | `assert property (@(posedge clk) disable iff (!rst_n) (grant == scan_grant(mon_ptr, $past(req))));` | `assert(grant == exp_grant);` | 80 |
| `RR_G2_w0` | rr_generated | generated | bounded fairness wait for request 0 <= 6 | `assert property (@(posedge clk) disable iff (!rst_n) (wait0 <= 6));` | `assert(wait0 <= 4'd6);` | 83 |
| `RR_G2_w1` | rr_generated | generated | bounded fairness wait for request 1 <= 6 | `assert property (@(posedge clk) disable iff (!rst_n) (wait1 <= 6));` | `assert(wait1 <= 4'd6);` | 85 |
| `RR_G2_w2` | rr_generated | generated | bounded fairness wait for request 2 <= 6 | `assert property (@(posedge clk) disable iff (!rst_n) (wait2 <= 6));` | `assert(wait2 <= 4'd6);` | 87 |
| `RR_G2_w3` | rr_generated | generated | bounded fairness wait for request 3 <= 6 | `assert property (@(posedge clk) disable iff (!rst_n) (wait3 <= 6));` | `assert(wait3 <= 4'd6);` | 89 |
| `RR_G3` | rr_generated | generated | reset clears registered grant on first post-reset cycle | `assert property (@(posedge clk) disable iff (!rst_n) ($past(!rst_n) |-> grant == 0));` | `assert(!( !prev_rst_n ) || (grant == 4'b0000));` | 92 |
| `FIFO_B1` | fifo_baseline | baseline | backpressure keeps out_valid asserted | `assert property (@(posedge clk) disable iff (!rst_n) ($past(out_valid) && !$past(out_ready) |-> out_valid));` | `assert(out_valid);` | 39 |
| `FIFO_B2` | fifo_baseline | baseline | backpressure keeps out_data stable | `assert property (@(posedge clk) disable iff (!rst_n) ($past(out_valid) && !$past(out_ready) |-> $stable(out_data)));` | `assert(out_data == prev_out_data);` | 43 |
| `FIFO_B3` | fifo_baseline | baseline | reset empties FIFO and keeps in_ready | `assert property (@(posedge clk) disable iff (!rst_n) ($past(!rst_n) |-> !out_valid && in_ready));` | `assert(!out_valid && in_ready);` | 47 |
| `FIFO_B4` | fifo_baseline | baseline | accepted push implies out_valid next cycle | `assert property (@(posedge clk) disable iff (!rst_n) ($past(in_valid) && $past(in_ready) |-> out_valid));` | `assert(out_valid);` | 51 |
| `FIFO_B5` | fifo_baseline | baseline | empty FIFO implies in_ready | `assert property (@(posedge clk) disable iff (!rst_n) (!out_valid |-> in_ready));` | `assert(in_ready);` | 55 |
| `FIFO_G1` | fifo_generated | generated | write-then-read from empty preserves data and valid | `assert property (@(posedge clk) disable iff (!rst_n) (!$past(out_valid) && $past(in_valid) && $past(in_ready) |-> out_valid && out_data == $past(in_data)));` | `assert(out_valid && (out_data == prev_in_data));` | 76 |
| `FIFO_G2` | fifo_generated | generated | in_ready matches monitored occupancy < DEPTH | `assert property (@(posedge clk) disable iff (!rst_n) (in_ready == (mon_occ < DEPTH)));` | `assert(in_ready == (mon_occ < 3'd4));` | 79 |
| `FIFO_G3` | fifo_generated | generated | out_valid matches monitored occupancy != 0 | `assert property (@(posedge clk) disable iff (!rst_n) (out_valid == (mon_occ != 0)));` | `assert(out_valid == (mon_occ != 3'd0));` | 82 |
| `FIFO_G4` | fifo_generated | generated | out_data matches monitored queue head when valid | `assert property (@(posedge clk) disable iff (!rst_n) (mon_occ != 0 |-> out_data == mon_read(mon_head)));` | `assert(out_data == mon_read(mon_head, mon_m0, mon_m1, mon_m2, mon_m3));` | 86 |

All catalog entries have `llm_used=false`; baseline and generated groups are
distinguished above. Conversion from concurrent SVA to immediate asserts is
manual/template translation, not a semantic proof of equivalence of the forms.

## Golden formal runs (BMC / cover-witness / induction attempt)

| set | target | top | properties | BMC depth | BMC | cover | covers reached/expected | induction attempt (depth) |
|---|---|---|---:|---:|---|---|---|---|
| rr_baseline | rr_arbiter | `rr_baseline_top` | 4 | 8 | pass | pass | 3/3 | pass (8) |
| rr_generated | rr_arbiter | `rr_generated_top` | 3 | 8 | pass | pass | 4/4 | inconclusive (8) |
| fifo_baseline | sync_fifo | `fifo_baseline_top` | 5 | 8 | pass | pass | 4/4 | inconclusive (8) |
| fifo_generated | sync_fifo | `fifo_generated_top` | 4 | 8 | pass | pass | 4/4 | inconclusive (8) |

Property sets:
- `rr_baseline` (`rr_baseline_top`, 4 assertions): B1 one-hot-or-zero: (grant & (grant-1)) == 0; B2 grant subset of previous request: (grant & ~prev_req) == 0; B3 no spurious grant: prev_req == 0 -> grant == 0; B4 work conservation: prev_req != 0 -> grant != 0
- `rr_generated` (`rr_generated_top`, 6 assertions): G1 exact cyclic priority: grant == scan(mon_ptr, prev_req) via tracked pointer monitor; G2 bounded fairness: per-request wait counter <= 6; G3 reset clears grant on first cycle after reset release
- `fifo_baseline` (`fifo_baseline_top`, 5 assertions): F1 backpressure stability of out_valid; F2 backpressure stability of out_data; F3 reset empties FIFO and keeps in_ready; F4 accepted push implies out_valid next cycle; F5 empty FIFO implies in_ready
- `fifo_generated` (`fifo_generated_top`, 4 assertions): G1 write-then-read from empty: valid + data preserved; G2 in_ready matches monitored occupancy < DEPTH; G3 out_valid matches monitored occupancy != 0; G4 out_data matches monitored queue head when valid

Broken-property controls (intentionally appended false assertion must fail with CEX):

| set | target | status | detected | CEX JSON | log |
|---|---|---|---|---|---|
| rr_baseline | rr_arbiter | cex | True | `cex/broken_property_rr_baseline.json` | `logs/broken_property_rr_baseline.log` |
| fifo_baseline | sync_fifo | cex | True | `cex/broken_property_fifo_baseline.json` | `logs/broken_property_fifo_baseline.log` |

Broken-constraint / vacuity controls:

| set | target | constraint | status | covers reached | detected | witness JSON | log |
|---|---|---|---|---:|---|---|---|
| rr_baseline | rr_arbiter | assume(!rst_n) unconditionally (over-constrained reset) | cex | 0 | True | `witnesses/broken_constraint_rr_cover.json` | `logs/broken_constraint_rr_cover.log` |

Note: induction attempts returned `inconclusive` for rr_generated and
both FIFO sets (monitor-state induction needs an invariant); they are
reported as inconclusive, not pass. The primary bounded BMC runs all
pass at depth 8. Broken constraint permanently assumes reset, making
cover witnesses unreachable; its cover run is detected as non-vacuous failure.

## Mutants and kill rates

- Mutants total: 6 (3 rr_arbiter, 3 sync_fifo)

| mutant | target | description | rr_baseline | rr_generated | fifo_baseline | fifo_generated |
|---|---|---|---|---|---|---|
| `arb_m1_no_grant` | rr_arbiter | grant bit never set (no grant ever) | cex | cex | — | — |
| `arb_m2_multi_grant` | rr_arbiter | found flag ignored: multiple grant bits possible | cex | cex | — | — |
| `arb_m3_ptr_frozen` | rr_arbiter | rotating pointer never advances | pass | cex | — | — |
| `fifo_m1_ready_threshold` | sync_fifo | in_ready deasserts one slot early | — | — | pass | cex |
| `fifo_m2_wrong_read_lane` | sync_fifo | read data from tail instead of head | — | — | cex | cex |
| `fifo_m3_count_update` | sync_fifo | push decrements count instead of incrementing | — | — | pass | cex |

| target:set | mutants | killed | kill rate | status counts | survived mutants |
|---|---:|---:|---:|---|---|
| rr_arbiter:rr_baseline | 3 | 2 | 0.666667 | `{'cex': 2, 'pass': 1}` | `['arb_m3_ptr_frozen']` |
| rr_arbiter:rr_generated | 3 | 3 | 1.0 | `{'cex': 3}` | `[]` |
| sync_fifo:fifo_baseline | 3 | 1 | 0.333333 | `{'cex': 1, 'pass': 2}` | `['fifo_m1_ready_threshold', 'fifo_m3_count_update']` |
| sync_fifo:fifo_generated | 3 | 3 | 1.0 | `{'cex': 3}` | `[]` |

Per-mutant killed-by-assertion evidence:

| mutant | set | status | killed by assertions | CEX JSON | log |
|---|---|---|---|---|---|
| `arb_m1_no_grant` | rr_baseline | cex | `['RR_B4']` | `cex/mutant_arb_m1_no_grant_rr_baseline.json` | `logs/mutant_arb_m1_no_grant_rr_baseline.log` |
| `arb_m1_no_grant` | rr_generated | cex | `['RR_G1']` | `cex/mutant_arb_m1_no_grant_rr_generated.json` | `logs/mutant_arb_m1_no_grant_rr_generated.log` |
| `arb_m2_multi_grant` | rr_baseline | cex | `['RR_B1']` | `cex/mutant_arb_m2_multi_grant_rr_baseline.json` | `logs/mutant_arb_m2_multi_grant_rr_baseline.log` |
| `arb_m2_multi_grant` | rr_generated | cex | `['RR_G1']` | `cex/mutant_arb_m2_multi_grant_rr_generated.json` | `logs/mutant_arb_m2_multi_grant_rr_generated.log` |
| `arb_m3_ptr_frozen` | rr_baseline | pass | `[]` | `None` | `logs/mutant_arb_m3_ptr_frozen_rr_baseline.log` |
| `arb_m3_ptr_frozen` | rr_generated | cex | `['RR_G1']` | `cex/mutant_arb_m3_ptr_frozen_rr_generated.json` | `logs/mutant_arb_m3_ptr_frozen_rr_generated.log` |
| `fifo_m1_ready_threshold` | fifo_baseline | pass | `[]` | `None` | `logs/mutant_fifo_m1_ready_threshold_fifo_baseline.log` |
| `fifo_m1_ready_threshold` | fifo_generated | cex | `['FIFO_G2']` | `cex/mutant_fifo_m1_ready_threshold_fifo_generated.json` | `logs/mutant_fifo_m1_ready_threshold_fifo_generated.log` |
| `fifo_m2_wrong_read_lane` | fifo_baseline | cex | `['FIFO_B2']` | `cex/mutant_fifo_m2_wrong_read_lane_fifo_baseline.json` | `logs/mutant_fifo_m2_wrong_read_lane_fifo_baseline.log` |
| `fifo_m2_wrong_read_lane` | fifo_generated | cex | `['FIFO_G1', 'FIFO_G4']` | `cex/mutant_fifo_m2_wrong_read_lane_fifo_generated.json` | `logs/mutant_fifo_m2_wrong_read_lane_fifo_generated.log` |
| `fifo_m3_count_update` | fifo_baseline | pass | `[]` | `None` | `logs/mutant_fifo_m3_count_update_fifo_baseline.log` |
| `fifo_m3_count_update` | fifo_generated | cex | `['FIFO_G2']` | `cex/mutant_fifo_m3_count_update_fifo_generated.json` | `logs/mutant_fifo_m3_count_update_fifo_generated.log` |

Assertion kill counts (number of mutants killed with that assertion reported):

| set | assertion | kills |
|---|---|---:|
| rr_baseline | `RR_B1` | 1 |
| rr_baseline | `RR_B2` | 0 |
| rr_baseline | `RR_B3` | 0 |
| rr_baseline | `RR_B4` | 1 |
| rr_generated | `RR_G1` | 3 |
| rr_generated | `RR_G2_w0` | 0 |
| rr_generated | `RR_G2_w1` | 0 |
| rr_generated | `RR_G2_w2` | 0 |
| rr_generated | `RR_G2_w3` | 0 |
| rr_generated | `RR_G3` | 0 |
| fifo_baseline | `FIFO_B1` | 0 |
| fifo_baseline | `FIFO_B2` | 1 |
| fifo_baseline | `FIFO_B3` | 0 |
| fifo_baseline | `FIFO_B4` | 0 |
| fifo_baseline | `FIFO_B5` | 0 |
| fifo_generated | `FIFO_G1` | 1 |
| fifo_generated | `FIFO_G2` | 2 |
| fifo_generated | `FIFO_G3` | 0 |
| fifo_generated | `FIFO_G4` | 1 |

Mutant definitions / SHA / diffs:
- `arb_m1_no_grant` (rr_arbiter): grant bit never set (no grant ever) — `grant_d[idx] = 1'b1;` -> `grant_d[idx] = 1'b0;` (mutant SHA-256 `4b23f5e9b54c7625140d4e9180ae942037b02d0ecaceb7124cc796964d78a918`, diff `mutants/arb_m1_no_grant.diff` SHA-256 `af9d43268b0f45070d5d15beee460f42cac0d795b702745cf15a15eba117de76`)
- `arb_m2_multi_grant` (rr_arbiter): found flag ignored: multiple grant bits possible — `if (!found && req[idx]) begin` -> `if (req[idx]) begin` (mutant SHA-256 `ccc40ccd735bd79422de4a42ca20641956ad7abc1102ef9886dca68e7e3ce22b`, diff `mutants/arb_m2_multi_grant.diff` SHA-256 `b1f5dc1ea49e8f8fd097aeebcaf610475608c3bc28c3b315f1169c6725dde065`)
- `arb_m3_ptr_frozen` (rr_arbiter): rotating pointer never advances — `ptr_d        = (idx == N_REQ - 1) ? '0 : PTR_W'(idx + 1);` -> `ptr_d        = ptr_q;` (mutant SHA-256 `b6a3104a55453e56cae30634455e7bb3bea48298d8ece7a2824cf8b440a02c95`, diff `mutants/arb_m3_ptr_frozen.diff` SHA-256 `a94b513e3adf20be86c6fe855432c51ec8ca5982c82582574b7496849c43c39e`)
- `fifo_m1_ready_threshold` (sync_fifo): in_ready deasserts one slot early — `assign in_ready  = (count_q < DEPTH);` -> `assign in_ready  = (count_q < (DEPTH - 1));` (mutant SHA-256 `d617cbc5cb103cd3f55d467eaf54cc7a6a107f822b179d4b1f69387f1e8e5279`, diff `mutants/fifo_m1_ready_threshold.diff` SHA-256 `4392bdc0635c14602b6eb2a36f7cd44efffe043b3e466833cb384d0df3692f03`)
- `fifo_m2_wrong_read_lane` (sync_fifo): read data from tail instead of head — `assign out_data  = mem[head_q];` -> `assign out_data  = mem[tail_q];` (mutant SHA-256 `40bb8fd43ae0027ced57292241521659babb8ce8f89960701ae55e88c36f854e`, diff `mutants/fifo_m2_wrong_read_lane.diff` SHA-256 `3a7970fa0e818fbfcf51ed4e4612f364f6cb890d7fd0e8738f586c4b53eb829f`)
- `fifo_m3_count_update` (sync_fifo): push decrements count instead of incrementing — `2'b10:   count_q <= count_q + 1'b1;` -> `2'b10:   count_q <= count_q - 1'b1;` (mutant SHA-256 `fdcd6d95707ca2fc44796f4bb180c4a7609d188a4987f578b80953c677715643`, diff `mutants/fifo_m3_count_update.diff` SHA-256 `158fc5643cfe3c8d861a688e84dc1ce0bb4afc948b9b9df01229609d5c2b4ecc`)

Status policy for kill accounting: killed iff SBY returns a counterexample
(`status=cex`); timeout/inconclusive/unsupported/fail/unknown are never
counted as pass or killed. Surviving mutants are disclosed above.
## CEX and witness artifacts

- CEX files (`cex/`): 22 files — `cex/broken_property_fifo_baseline.json`, `cex/broken_property_fifo_baseline.vcd`, `cex/broken_property_rr_baseline.json`, `cex/broken_property_rr_baseline.vcd`, `cex/mutant_arb_m1_no_grant_rr_baseline.json`, `cex/mutant_arb_m1_no_grant_rr_baseline.vcd`, `cex/mutant_arb_m1_no_grant_rr_generated.json`, `cex/mutant_arb_m1_no_grant_rr_generated.vcd`, `cex/mutant_arb_m2_multi_grant_rr_baseline.json`, `cex/mutant_arb_m2_multi_grant_rr_baseline.vcd`, `cex/mutant_arb_m2_multi_grant_rr_generated.json`, `cex/mutant_arb_m2_multi_grant_rr_generated.vcd`, `cex/mutant_arb_m3_ptr_frozen_rr_generated.json`, `cex/mutant_arb_m3_ptr_frozen_rr_generated.vcd`, `cex/mutant_fifo_m1_ready_threshold_fifo_generated.json`, `cex/mutant_fifo_m1_ready_threshold_fifo_generated.vcd`, `cex/mutant_fifo_m2_wrong_read_lane_fifo_baseline.json`, `cex/mutant_fifo_m2_wrong_read_lane_fifo_baseline.vcd`, `cex/mutant_fifo_m2_wrong_read_lane_fifo_generated.json`, `cex/mutant_fifo_m2_wrong_read_lane_fifo_generated.vcd`, `cex/mutant_fifo_m3_count_update_fifo_generated.json`, `cex/mutant_fifo_m3_count_update_fifo_generated.vcd`
- Witness files (`witnesses/`): 14 files — `witnesses/broken_constraint_rr_cover.json`, `witnesses/golden_fifo_baseline_cover.json`, `witnesses/golden_fifo_baseline_cover_trace0.vcd`, `witnesses/golden_fifo_baseline_cover_trace1.vcd`, `witnesses/golden_fifo_generated_cover.json`, `witnesses/golden_fifo_generated_cover_trace0.vcd`, `witnesses/golden_fifo_generated_cover_trace1.vcd`, `witnesses/golden_rr_baseline_cover.json`, `witnesses/golden_rr_baseline_cover_trace0.vcd`, `witnesses/golden_rr_baseline_cover_trace1.vcd`, `witnesses/golden_rr_generated_cover.json`, `witnesses/golden_rr_generated_cover_trace0.vcd`, `witnesses/golden_rr_generated_cover_trace1.vcd`, `witnesses/golden_rr_generated_cover_trace2.vcd`
- Mutant diffs stored under `mutants/*.diff`; each CEX JSON contains
  wrapper/DUT SHA-256, failed assertion IDs/messages, failed step, VCD
  reference where produced, log path, and reproduce command.

## Controls, regressions and failures

| control | pass |
|---|---|
| tool_versions_match | True |
| inputs_pinned | True |
| verilator_concurrent_sva_lint_pass | True |
| yosys_concurrent_sva_rejected_recorded | True |
| golden_bmc_pass | True |
| golden_cover_witness_nonvacuity | True |
| broken_property_control_fails | True |
| broken_constraint_vacuity_detected | True |
| generated_candidates_kill_at_least_75pct | True |
| regression_rtl_cosim | True |
| regression_crosscheck_rtl_arbiter | True |
| regression_crosscheck_sync_fifo | True |
| regression_crosscheck_prim_fifo_secure | True |
| regression_audit_stats_check | True |
| regression_claims_check | True |
| assertion_catalog_complete | True |
| mutants_4_to_6 | True |
| cex_artifacts_saved_with_fields | True |
| witness_artifacts_saved | True |

| regression | command | exit | pass | log |
|---|---|---:|---|---|
| rtl_cosim | `python3 scripts/rtl_cosim.py` | 0 | True | `logs/rtl_cosim.log` |
| crosscheck_rtl_arbiter | `python3 scripts/crosscheck/rtl-arbiter.py` | 0 | True | `logs/crosscheck_rtl_arbiter.log` |
| crosscheck_sync_fifo | `python3 scripts/crosscheck/sync-fifo-rtl.py` | 0 | True | `logs/crosscheck_sync_fifo.log` |
| crosscheck_prim_fifo_secure | `python3 scripts/crosscheck/prim-fifo-secure.py` | 0 | True | `logs/crosscheck_prim_fifo_secure.log` |
| audit_stats_check | `python3 scripts/audit_stats.py --check` | 0 | True | `logs/audit_stats_check.log` |
| claims_check | `python3 scripts/claims.py check` | 0 | True | `logs/claims_check.log` |

- Failures: `[]`.

## Limitations

- Bounded BMC depth 8 is the primary formal evidence; unbounded proof is
  not claimed (induction attempt passes only for rr_baseline and is
  inconclusive for the other sets).
- Generated monitor properties are reference-style assertions; their
  higher kill rate reflects stronger template/monitor content, not LLM
  generation or a general claim about assertion design.
- Mutant set is small (7 synthetic SV edits) and tests only these
  property sets; timeout/inconclusive/unsupported are never counted as pass
  or killed.
- No timing/glitch/metastability, physical/security, or publication
  claim; logs under `logs/` contain wall times/temp paths and are excluded
  from determinism.

