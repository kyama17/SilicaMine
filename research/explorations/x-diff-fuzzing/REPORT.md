# T-013 probe4: X/4-state differential fuzzing (sync_fifo / rr_arbiter)

Fixed-seed differential fuzzing of `rtl/sync_fifo.sv` and
`rtl/rr_arbiter.sv` with Icarus Verilog 12.0 against the existing
crosscheck reference models plus a documented 4-state/X oracle.

## Scope, non-claims and invariants

- Read-only RTL inputs and existing crosscheck scripts are pinned by SHA-256;
  no existing RTL/task/JSON/Lean/crosscheck file or main dirty/untracked file
  is modified.
- Oracle for 2-state traces is imported directly from
  `scripts/crosscheck/sync-fifo-rtl.py` (`RtlFifo`) and
  `scripts/crosscheck/rtl-arbiter.py` (`step/scan`).
- The 4-state oracle is a documented probe extension; it is cross-checked
  against the imported crosscheck oracle on every known 2-state trace cycle.
- X is injected on data/handshake/request inputs only; reset is kept
  known 0/1 (X on reset is out of scope).
- Finite fixed-seed horizon and default parameters only: not formal proof,
  exhaustive X analysis, physical/security guarantee, publication claim, or
  artifact-metadata update.

## Provenance, tool, volatile paths and inputs

- Probe id: `x-diff-fuzzing`; fixed seed `0x5eed2026` (1592598566).
- Builder script: `xfuzz_probe.py` (SHA-256 `96d75b1443333a7b95157c9ce62d46ceab80976f121923f1d95ca0bc64d7c8dd`).
- Icarus: `Icarus Verilog version 12.0 (stable) ()`; runtime: `Icarus Verilog runtime version 12.0 (stable) ()`.
- Tool provenance: Icarus Verilog 12.0 relocated user tree at ~/.local/iverilog (bin/iverilog, bin/vvp, lib/x86_64-linux-gnu/ivl); the compiler support dir is passed via -B. Alternative: set --iverilog-prefix or IVERILOG_HOME to a matching 12.0 prefix; version is checked exactly (iverilog -V and vvp -V).
- Volatile paths used: `[]`; No /tmp or volatile tool path is required; only auto-cleaned temporary workdirs are created during runs. Tool logs (logs/) and run.log are excluded from determinism.
- Compile commands: `iverilog -B <ivl-base> -g2012 -s tb_fifo -o sim_fifo rtl/sync_fifo.sv harness/tb_fifo.sv`; `iverilog -B <ivl-base> -g2012 -s tb_arbiter -o sim_arb rtl/rr_arbiter.sv harness/tb_arbiter.sv`.
- Runtime: vvp <sim> (cwd contains stim.txt; per-trace fresh simulation, timeout 10s)
- Reproduce: `python3 research/explorations/x-diff-fuzzing/run.py`.

| role | path | size | SHA-256 |
|---|---|---:|---|
| rtl | `rtl/sync_fifo.sv` | 1740 | `74e86b9d4c0862d2b95e37dce98c9bea66f21181b4f951e740b728a89822f385` |
| rtl | `rtl/rr_arbiter.sv` | 1356 | `1e9d7585e296950b1c0d87726a08a059e808b9bbf1152a76d5c2164ffc50060f` |
| crosscheck_oracle | `scripts/crosscheck/sync-fifo-rtl.py` | 5830 | `0981b8176b34707af529f5f644189f4193683503623d3d53d2ad76055c5f7640` |
| crosscheck_oracle | `scripts/crosscheck/rtl-arbiter.py` | 6028 | `d32566da5b3269a94aeaa00f4b7633f32cc11f3f74ccbcf12a5417185b32cc37` |
| crosscheck_support | `scripts/crosscheck/_common.py` | 4143 | `e01abb16f1fbd14c4f50e01431e21d7eb85b1077e66a25e1fd34c997f1486a9d` |
| harness | `research/explorations/x-diff-fuzzing/harness/tb_fifo.sv` | 917 | `62f610ffc51408245f3c9e7a3696a8a1ef35c7d1b80c131ca6b857f88153eca6` |
| harness | `research/explorations/x-diff-fuzzing/harness/tb_arbiter.sv` | 659 | `7abcb7504e659d9b7314772b1223d6e650932d3351a90db65572f4fda315422f` |

## Oracle validity, known differences and bug isolation

- `crosscheck_sync_fifo`: scripts/crosscheck/sync-fifo-rtl.py::RtlFifo (imported read-only)
- `crosscheck_rtl_arbiter`: scripts/crosscheck/rtl-arbiter.py::step/scan (imported read-only)
- `four_state_oracle`: implemented in this probe (Fifo4State/Arb4State) as documented extension; cross-checked against imported crosscheck oracle on all known2 traces
- `validation_status`: imported crosscheck scripts are run as regression controls and pass; our 4-state oracle agrees with them on every known2 trace cycle (see summary.oracle_known2_compat); Icarus X behavior is additionally pinned by the four x_semantics_fixed_tests probes
- `known_differences`: existing crosscheck models are 2-state and do not model reset/X/uninitialized FIFO memory; the adapter resets pointers/count on rst_n=0 while preserving memory, and the 4-state extension models X explicitly
- `bug_isolation_protocol`: on mismatch: (a) any our-oracle vs imported-crosscheck disagreement is an oracle control failure, not a DUT bug; (b) a mismatch where both oracles agree on known2 inputs is functional_mismatch (DUT-vs-golden); (c) sabotage traces are replayed with golden RTL passing the same minimized trace; non-reproducible CEX are rejected

- Known2 oracle compatibility measured: 823 checks, 0 mismatches (examples: `[]`).

## Detection and success definitions

- `observation_convention`: For each cycle: inputs are applied (including 4-state x), one clock pulse is issued, and the post-edge outputs are sampled after NBA settling; the oracle state is updated by the same inputs before comparison (post-edge synchronous observation).
- `fifo_fields`: in_ready and out_valid are compared exactly as 2-state strings; out_data is compared as an exact 4-state 32-bit string only when both expected and actual out_valid are '1'. Uninitialized/stale out_data while out_valid='0' is ignored.
- `arbiter_fields`: grant is compared exactly as a 4-state 4-bit string.
- `x_semantics`: Verilog/Icarus semantics modeled explicitly: if(X) takes the false branch, so FIFO push = in_valid & in_ready updates mem/tail only when the 4-state AND is exactly '1'; pop = out_ready & out_valid updates head only when exactly '1'. unique case({push,pop}) matches only exact 2'b10/2'b01 for count +/-1; if either handshake is X the count holds (default), even if the other is known 1 and its mem/head/tail update fires; observed directly in Icarus and modeled. X differences were discovered during trace development and folded into this documented oracle, not hidden. FIFO memory starts uninitialized ('x') and stores 4-state data bits verbatim; an X in control does not advance pointers/write memory. Arbiter scans req bits treating X as not-1 (the if condition is false); a known 1 still wins and X never appears in grant from the scan. X is injected on data/handshake/req inputs only; reset is always kept known (0 or 1) and X on reset is out of scope.
- `oracle_2state`: Imported from the existing read-only crosscheck scripts: scripts/crosscheck/sync-fifo-rtl.py RtlFifo uses the same wrap/count update; scripts/crosscheck/rtl-arbiter.py step/scan is the registered cyclic scan. Reset handling in the oracle follows the RTL: clear pointers/count (FIFO) or ptr/grant (arbiter), preserving reset-less FIFO memory.
- `oracle_4state_extension`: A 4-state oracle implements the same transitions over 0/1/x strings; on all 2-state traces it is cross-checked against the imported crosscheck models at every cycle. It is a documented extension, not part of the original crosscheck scripts.
- `mismatch_classification`: pass = no mismatch; functional_mismatch = mismatch on a known-input 2-state trace where the oracle is the existing crosscheck model; x_mismatch = mismatch on an X-injected trace vs the documented 4-state semantics; tool_error/timeout/unsupported = simulator failed, timed out, or output could not be parsed; none of these are pass.
- `x_sources`: X is injected on FIFO in_data bits, FIFO in_valid/out_ready, and arbiter req bits. Reset (rst_n) is never X. FIFO memory starts uninitialized X and retains stale X until overwritten.
- `x_propagation`: X data bits are stored and returned verbatim as X in out_data when out_valid=1. X handshake controls follow the documented Icarus if/case behavior (controlled state update; no X is invented on in_ready/out_valid). Arbiter req X bits are treated as not-1 and never propagate X into registered grant. X is not ignored or silently coerced to 0 in oracle inputs or outputs.
- `x_comparison_rules`: Exact 4-state string equality (zero/non-zero/X must match exactly; X matches only X, never 0/1). FIFO out_data is compared only when out_valid=1 and is explicitly marked ignored (None) when out_valid=0; known-X (output must be X) and ignored fields are distinct.
- `x_output_counting`: x_output_cycles_any_port counts cycles where ANY output token contains x, including FIFO out_data=x while out_valid=0 (uninitialized/stale memory that is NOT compared). x_output_cycles_compared_fields counts cycles where an x appears in a field actually subject to comparison (FIFO in_ready/out_valid always, out_data only when both out_valid=1; arbiter grant). x_output_data_ignored_x_cycles counts cycles with x only in ignored out_data while out_valid=0. The two are deliberately separate so ignored data X is not misread as compared X.
- `covered_x_definitions`: covered: initial reset + X on data (single/multi/all bits), X on in_valid, X on out_ready, both handshake X, X data pushed then read, reset preserving stale memory, arbiter X on single/multiple/all req bits and x around known winners. Not covered: X/Z on rst_n, Z/tristate drives, X on clock, non-default parameters, non-default FIFO depth.
- `sabotage_policy`: An intentionally broken RTL copy must fail a directed trace, its CEX must be minimized to the first-mismatch prefix, replay-verified on a fresh Icarus run, and the golden RTL must pass the same minimized trace (positive sabotage control + negative healthy control). Non-reproducible failures are rejected, not reported as accepted CEX.

## Stimulus distribution and finite horizon

- Traces/cycles: 37 traces / 1839 cycles; cycle range 7..61; random trace length 60 cycles; fixed seed `0x5eed2026`.

| design | traces | cycles | known2 traces/cycles | x4 traces/cycles |
|---|---:|---:|---|---|
| fifo | 19 | 937 | 9 / 421 | 10 / 516 |
| arbiter | 18 | 902 | 9 / 402 | 9 / 500 |

| tag | trace count |
|---|---:|
| backpressure | 1 |
| control_x | 1 |
| data_x | 1 |
| directed | 9 |
| empty | 1 |
| full | 1 |
| known2 | 12 |
| mid_reset | 2 |
| pulse | 1 |
| random | 28 |
| registered | 1 |
| req_x | 1 |
| reset | 4 |
| rotation | 1 |
| simultaneous | 1 |
| wraparound | 1 |
| x_injection | 19 |

## Evaluation metrics and campaign summary

- Status counts: `{'pass': 37}`; mismatch cycles: 0.
- X-injected input cycles: 694; X in ANY output port cycles: 452 (includes ignored out_data while out_valid=0: 115 cycles); X in COMPARED output fields cycles: 337.
- Metrics: `{'pass_rate': 1.0, 'known2_pass_rate': 1.0, 'x4_pass_rate': 1.0, 'known2_traces': 18, 'known2_pass': 18, 'x4_traces': 19, 'x4_pass': 19, 'timeout_count': 0, 'tool_error_count': 0, 'unsupported_count': 0, 'status_policy': "only status=='pass' counts as success; functional_mismatch/x_mismatch/tool_error/timeout/unsupported are never success"}`
- X coverage limits: `X/Z on rst_n, clock Z/tristate, non-default params, exhaustive X placements not covered`

| design | traces | cycles | pass | known2 pass | x4 pass | status counts | X input cycles | X out any-port | X out compared-field | ignored out_data X |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| fifo | 19 | 937 | 19 | 9/9 | 10/10 | `{'pass': 19}` | 421 | 452 | 337 | 115 |
| arbiter | 18 | 902 | 18 | 9/9 | 9/9 | `{'pass': 18}` | 273 | 0 | 0 | 0 |

## Reproducible Icarus X-semantics fixed tests

Pinned expected outputs (4-state) verify Icarus behavior independently of
random traces; FIFO data is compared only when out_valid=1 (`None`=ignored).

| test | design | cycles | expected | actual | pass |
|---|---|---:|---|---|---|
| `fifo_x_case_count_hold` | fifo | 6 | `[['1', '0', None], ['1', '1', '00000000000000000000000000000001'], ['1', '1', '00000000000000000000000000000001'], ['1', '0', None], ['1', '1', '00000000000000000000000000000010'], ['1', '0', None]]` | `[['1', '0', None], ['1', '1', '00000000000000000000000000000001'], ['1', '1', '00000000000000000000000000000001'], ['1', '0', None], ['1', '1', '00000000000000000000000000000010'], ['1', '0', None]]` | True |
| `fifo_x_control_no_advance` | fifo | 4 | `[['1', '0', None], ['1', '0', None], ['1', '1', '00000000000000000000000000000010'], ['1', '1', 'xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx']]` | `[['1', '0', None], ['1', '0', None], ['1', '1', '00000000000000000000000000000010'], ['1', '1', 'xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx']]` | True |
| `fifo_x_data_propagates` | fifo | 5 | `[['1', '0', None], ['1', '1', '0000000000000000000000000000000x'], ['1', '0', None], ['1', '1', 'xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx'], ['1', '0', None]]` | `[['1', '0', None], ['1', '1', '0000000000000000000000000000000x'], ['1', '0', None], ['1', '1', 'xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx'], ['1', '0', None]]` | True |
| `arbiter_x_req_not_one` | arbiter | 6 | `[['0000'], ['0010'], ['0000'], ['0000'], ['1000'], ['0000']]` | `[['0000'], ['0010'], ['0000'], ['0000'], ['1000'], ['0000']]` | True |

## Per-trace results

| trace | design | kind | tags | cycles | status | mism cycles | CEX |
|---|---|---|---|---:|---|---:|---|
| `fifo_directed_reset_fill_full_empty` | fifo | known2 | directed,reset,backpressure,full,empty | 23 | pass | 0 | — |
| `fifo_directed_simultaneous_wrap` | fifo | known2 | directed,simultaneous,wraparound | 21 | pass | 0 | — |
| `fifo_directed_mid_reset` | fifo | known2 | directed,reset,mid_reset | 11 | pass | 0 | — |
| `fifo_directed_x_data` | fifo | x4 | directed,x_injection,data_x | 12 | pass | 0 | — |
| `fifo_directed_x_handshake` | fifo | x4 | directed,x_injection,control_x | 16 | pass | 0 | — |
| `fifo_random_known2_00` | fifo | known2 | random,known2 | 61 | pass | 0 | — |
| `fifo_random_known2_01` | fifo | known2 | random,known2 | 61 | pass | 0 | — |
| `fifo_random_known2_02` | fifo | known2 | random,known2 | 61 | pass | 0 | — |
| `fifo_random_known2_03` | fifo | known2 | random,known2 | 61 | pass | 0 | — |
| `fifo_random_known2_04` | fifo | known2 | random,known2 | 61 | pass | 0 | — |
| `fifo_random_known2_05` | fifo | known2 | random,known2 | 61 | pass | 0 | — |
| `fifo_random_x4_00` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_01` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_02` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_03` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_04` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_05` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_06` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `fifo_random_x4_07` | fifo | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_directed_rotation` | arbiter | known2 | directed,reset,rotation | 17 | pass | 0 | — |
| `arbiter_directed_single_pulses` | arbiter | known2 | directed,pulse,registered | 12 | pass | 0 | — |
| `arbiter_directed_mid_reset` | arbiter | known2 | directed,reset,mid_reset | 7 | pass | 0 | — |
| `arbiter_directed_x_req` | arbiter | x4 | directed,x_injection,req_x | 12 | pass | 0 | — |
| `arbiter_random_known2_00` | arbiter | known2 | random,known2 | 61 | pass | 0 | — |
| `arbiter_random_known2_01` | arbiter | known2 | random,known2 | 61 | pass | 0 | — |
| `arbiter_random_known2_02` | arbiter | known2 | random,known2 | 61 | pass | 0 | — |
| `arbiter_random_known2_03` | arbiter | known2 | random,known2 | 61 | pass | 0 | — |
| `arbiter_random_known2_04` | arbiter | known2 | random,known2 | 61 | pass | 0 | — |
| `arbiter_random_known2_05` | arbiter | known2 | random,known2 | 61 | pass | 0 | — |
| `arbiter_random_x4_00` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_01` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_02` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_03` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_04` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_05` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_06` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |
| `arbiter_random_x4_07` | arbiter | x4 | random,x_injection | 61 | pass | 0 | — |

All golden traces pass (known2 and X-injected); no functional or
X-semantics mismatches were observed on the fixed-seed campaign.

## Sabotage controls, CEX minimization and replay

- CEX validation: accepted 2, rejected 0, reasons `[]`.

| design | trace | sabotage description | status | detected | minimized cycles | full cycles | replay verified | golden control | CEX |
|---|---|---|---|---|---:|---:|---|---|---|
| fifo | `fifo_directed_reset_fill_full_empty` | in_ready threshold changed from count<DEPTH to count<DEPTH-1 | functional_mismatch | True | 4 | 23 | True | True | `cex/sabotage_fifo.json` |
| arbiter | `arbiter_directed_rotation` | grant_d[idx] forced 0 instead of 1 | functional_mismatch | True | 3 | 17 | True | True | `cex/sabotage_arbiter.json` |

CEX files saved: `cex/sabotage_arbiter.json`, `cex/sabotage_fifo.json`.
Each CEX JSON records: minimized prefix inputs/cycle seconds, golden vs
faulty outputs, first mismatch, minimization method, replay verification,
golden-RTL control on the same minimized trace, false-positive isolation
record, and reproduce command (`python3 research/explorations/x-diff-fuzzing/run.py`).
Non-reproducible failures are rejected (not reported as accepted CEX).

## X-semantics observation

Direct Icarus observation folded into the documented oracle: `if (push)`
fires only for known `1`, but `unique case ({push,pop})` matches only
exact `2'b10`/`2'b01`. With one handshake known `1` and the other `x`,
the known branch may still update memory/head/tail while count holds
(case default). This is pinned by the fixed tests above. Arbiter scan
treats X request bits as not-1 and never propagates X into grant.

## Controls, regressions and failures

| control | pass |
|---|---|
| icarus_12_0_version | True |
| inputs_present | True |
| crosscheck_oracles_imported | True |
| golden_compile | True |
| x_semantics_reproducible_tests | True |
| oracle_known2_compatibility | True |
| golden_baseline_all_traces_pass | True |
| healthy_dut_negative_control | True |
| x_injection_present | True |
| sabotage_detected_with_cex | True |
| sabotage_dut_positive_control | True |
| cex_replay_verified | True |
| timeout_skip_tool_error_not_success | True |
| cex_files_saved | True |
| regression_crosscheck_sync_fifo | True |
| regression_crosscheck_rtl_arbiter | True |
| regression_crosscheck_prim_fifo_secure | True |
| regression_audit_stats_check | True |
| regression_claims_check | True |

| regression | command | exit | pass | log |
|---|---|---:|---|---|
| crosscheck_sync_fifo | `python3 scripts/crosscheck/sync-fifo-rtl.py` | 0 | True | `logs/crosscheck_sync_fifo.log` |
| crosscheck_rtl_arbiter | `python3 scripts/crosscheck/rtl-arbiter.py` | 0 | True | `logs/crosscheck_rtl_arbiter.log` |
| crosscheck_prim_fifo_secure | `python3 scripts/crosscheck/prim-fifo-secure.py` | 0 | True | `logs/crosscheck_prim_fifo_secure.log` |
| audit_stats_check | `python3 scripts/audit_stats.py --check` | 0 | True | `logs/audit_stats_check.log` |
| claims_check | `python3 scripts/claims.py check` | 0 | True | `logs/claims_check.log` |

- Failures: `[]`.

## Limitations

- Fixed-seed finite traces (directed + random); not exhaustive for X
  placement, parameter values, or reset-X behavior.
- Only default `sync_fifo` (DEPTH=4, DATA_W=32) and `rr_arbiter` (N_REQ=4).
- X on reset is not tested (reset is kept known 0/1); Z/tristate drives,
  clock X, non-default depths/widths are out of scope.
- Icarus 12.0 ignores `unique case` qualities; the implemented case
  semantics are what the oracle matches (pinned by fixed tests).
- No timing/glitch/metastability, synthesis, physical, or security claim;
  no publication or artifact metadata change.

