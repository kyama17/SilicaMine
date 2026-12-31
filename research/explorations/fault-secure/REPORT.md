# Fault-injection probe: pinned prim_fifo_sync Secure=1 (140-cell JSON)

Exploration probe for T-013 (non-Lean chip-verification exploration).
Synthetic 2-state sensitivity analysis on the existing #148 pinned image;
not a publication and not a physical/security guarantee.

## Provenance, inputs and reproduction

- Probe id: `fault-secure`.
- Pinned JSON: `research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json` (size 176046 bytes, SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`).
- Evaluator source: `scripts/crosscheck/prim-fifo-secure.py` (size 45958 bytes, SHA-256 `ab310bbe2b189fddd9d5b69158481ce1c9766ad79d1bd0504fad8b09c5bfe27a`).
- Campaign script: `fault_campaign.py` (SHA-256 `4d49733e12379d9475ea77c476da4a55aba864957f77f0d1ee15bcc465068347`).
- Tool: Python 3.12.3 (CPython), stdlib only.
- Seed: 328 (`0x148`); traces: 28; normal cycles: 480; fault runs: 29300; quick=False.
- Reproduce from the repository root: `python3 research/explorations/fault-secure/run.py`.
- Determinism: on the same Python/platform, reruns and different checkout
  paths produce byte-identical `results.json`, `fault_summary.csv`,
  `counterexamples.*`, and `REPORT.md` (no absolute repo path or timestamps;
  `run.log` is excluded because it records wall times).
- Single-entry runner also executes the unchanged existing crosscheck
  `python3 scripts/crosscheck/prim-fifo-secure.py` and records its exit code,
  pass flag and checks count in `manifest.json` / `run.log`.
- Inputs are read-only snapshots; `research/tasks/**`, `scripts/crosscheck/**`
  and existing frozen artifacts were not modified.

## Scope and relation to existing assets

- Reuses the exact 140-cell netlist evaluator (`Netlist`) from
  `scripts/crosscheck/prim-fifo-secure.py` and the pinned Secure=1 JSON.
- Evaluates the pinned image cell-by-cell in 2-state logic; no Lean
  re-proof, no Yosys re-run, no waveform/timing model.
- Targets register faults only (see fault model below); combinational-cell
  output faults, clock/reset-network faults, physical fault models, X/4-state,
  and multi-fault campaigns are out of scope.

## Fault model and detection definitions

Fault models (from `results.json:meta.fault_models`):

- flip: single-bit transient upset on a register Q bit at the post-edge state of injection cycle t0 (persists until normal next-state overwrite); injections at every normal cycle
- stuck0/stuck1: single register Q bit permanently forced to 0/1 from cycle t0 onward (forced in the state before the t0 edge and after every subsequent edge; an ARST reset cannot clear it); injections at every directed-trace cycle and every 2nd random-trace cycle
- arst_bitflip: one bit of an $adff register ARST_VALUE inverted permanently (reset-value fault); applied during the initial clean reset (rst_ni=0) and observed through the same reset-deasserted normal trace
- spurious_reset: force rst_ni=0 for one edge at normal cycle t0 on the pristine netlist while that cycle's inputs are held (mid-stream reset caveat); aggregated separately from register-bit faults

Configuration and sampling:

- `clr_i=0`; seed `0x148`; 28 traces / 480 normal cycles.
- Trajectory: clean reset with arbitrary reset-less initial storage, then reset-deasserted normal cycles with clr_i=0; mid-stream reset is only the separate spurious_reset class.
- Observation: synchronous pre-edge input -> edge updates state -> outputs observed from updated state with held input, matching scripts/crosscheck/prim-fifo-secure.py::Netlist.step.
- Injection schedule `flip`: all cycles of all traces, all 27 register bits.
- Injection schedule `stuck0_stuck1`: all cycles of directed traces + every 2nd cycle (0,2,...) of random traces, all 27 register bits.
- Injection schedule `arst_bitflip`: once per trace at clean reset, all 11 ARST_VALUE bits of the 7 $adff registers.
- Injection schedule `spurious_reset`: every cycle of all traces, one forced reset cycle.
- Initial storage: explicit per trace (reset-less $dff held through clean reset); patterns + fixed-seed random in traces.

Detection definitions (from `results.json:detection_definitions`; flags
are independent, so `detected` is the union and categories can overlap):

- `observable_detected`: any of the 6 output ports (wready,rvalid,rdata,full,depth,err) differs from the fault-free golden trajectory at any cycle within the remaining trace horizon (including injection cycle; ARST faults also compare the reset-cycle output).
- `err_o_flag`: output port err (err_o) differs from golden at any cycle; golden err_o is always 0 on fault-free trajectories.
- `functional_output_mismatch`: any of the 5 functional output ports (wready,rvalid,rdata,full,depth) differs from golden at any cycle.
- `silent_corruption`: functional_output_mismatch is true while err_o_flag is false over the entire remaining horizon (err remained 0 despite wrong functional output).
- `err_only`: err_o_flag is true while functional_output_mismatch is false.
- `both_err_and_functional`: both err_o_flag and functional_output_mismatch are true (independent flags, can both be counted).
- `undetected`: observable_detected is false over the remaining horizon; state_diff/invariant_violated diagnostics may still be true.
- `state_diff`: internal 8-register state tuple differs from golden at any cycle after injection.
- `invariant_violated`: crosscheck invariant (wpri+wsec==3 and rpri+rsec==3 and wErr==0 and rErr==0) fails at any cycle.

## Fault-free separation and controls

- Normal steps checked against independent hand model + `Gen` projection: 480.
- Reset-state mismatches: 0; hand-model/Gen mismatches: 0; invariant violations: 0; `err_o != 0`: 0.
- Fault-free pass: `True`. All detections below are relative to this fault-free trajectory per trace.

| control | pass | detail |
|---|---|---|
| negative_fault_free_zero_detections | True | `{"normal_steps_checked": 480, "reset_state_mismatches": 0, "hand_model_gen_mismatches": 0, "invariant_violations": 0, "err_o_nonzero": 0}` |
| positive_known_primary_flip_detected | True | `{"fault": "flip wptrPri[0]", "detected": 480, "runs": 480, "rate": 1.0}` |
| known_secondary_flip_detected_in_some_traces | True | `{"fault": "flip wptrSec[0]", "detected": 452, "runs": 480}` |
| known_error_flag_stuck0_undetected_negative_control | True | `{"fault": "stuck0 wErr[0]", "detected": 0, "runs": 288}` |
| complete_fault_matrix | True | `{"rows": 93, "class_counts": {"flip": 27, "stuck0": 27, "stuck1": 27, "arst_bitflip": 11, "spurious_reset": 1}, "expected": {"flip": 27, "stuck0": 27, "stuck1": 27, "arst_bitflip": 11, "spurious_reset": 1}}` |

- Failures recorded by the script: `[]`.

## Detection overview by fault class

`det/runs` = observable output mismatch (union of functional and `err_o`);
`silent` = functional mismatch while `err_o` stayed equal to golden (0);
`err_only` and `both` partition the remaining observed runs; `undet` = no
output/err mismatch within the finite horizon (internal state may still differ).

| class | variants | runs | detected | det. rate | functional mismatch | `err_o` flagged | silent corruption | err-only | both | undetected | invariant violated |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| flip | 27 | 12960 | 8086 | 62.4% | 5318 | 4576 | 3510 | 2768 | 1808 | 4874 | 4800 |
| stuck0 | 27 | 7776 | 5123 | 65.9% | 4052 | 2145 | 2978 | 1071 | 1074 | 2653 | 2209 |
| stuck1 | 27 | 7776 | 6071 | 78.1% | 4397 | 2721 | 3350 | 1674 | 1047 | 1705 | 2785 |
| arst_bitflip | 11 | 308 | 308 | 100.0% | 140 | 280 | 28 | 168 | 112 | 0 | 280 |
| spurious_reset | 1 | 480 | 480 | 100.0% | 480 | 0 | 480 | 0 | 0 | 0 | 0 |

### Detection by fault location (detected/runs)

| location | flip | stuck0 | stuck1 | arst_bitflip | spurious_reset |
|---|---|---|---|---|---|
| wptrPri | 960/960 (100.0%) | 563/576 (97.7%) | 538/576 (93.4%) | 56/56 (100.0%) | — |
| wptrSec | 904/960 (94.2%) | 525/576 (91.1%) | 550/576 (95.5%) | 56/56 (100.0%) | — |
| rptrPri | 960/960 (100.0%) | 559/576 (97.0%) | 549/576 (95.3%) | 56/56 (100.0%) | — |
| rptrSec | 904/960 (94.2%) | 539/576 (93.6%) | 531/576 (92.2%) | 56/56 (100.0%) | — |
| error_flags | 960/960 (100.0%) | 0/576 (0.0%) | 576/576 (100.0%) | 56/56 (100.0%) | — |
| underRst | 454/480 (94.6%) | 14/288 (4.9%) | 287/288 (99.7%) | 28/28 (100.0%) | — |
| storage | 2944/7680 (38.3%) | 2923/4608 (63.4%) | 3040/4608 (66.0%) | — | — |
| reset_control | — | — | — | — | 480/480 (100.0%) |

### Non-storage single-bit details

Cell format: `detected/runs (silent corruption / err_o flagged / undetected)`.

| bit | flip | stuck0 | stuck1 |
|---|---|---|---|
| wptrPri[0] | 480/480 (silent 28 / err 452 / undet 0) | 283/288 (silent 6 / err 277 / undet 5) | 280/288 (silent 7 / err 273 / undet 8) |
| wptrPri[1] | 480/480 (silent 28 / err 452 / undet 0) | 280/288 (silent 7 / err 273 / undet 8) | 258/288 (silent 6 / err 252 / undet 30) |
| wptrSec[0] | 452/480 (silent 0 / err 452 / undet 28) | 273/288 (silent 0 / err 273 / undet 15) | 277/288 (silent 0 / err 277 / undet 11) |
| wptrSec[1] | 452/480 (silent 0 / err 452 / undet 28) | 252/288 (silent 0 / err 252 / undet 36) | 273/288 (silent 0 / err 273 / undet 15) |
| rptrPri[0] | 480/480 (silent 28 / err 452 / undet 0) | 285/288 (silent 8 / err 277 / undet 3) | 282/288 (silent 8 / err 274 / undet 6) |
| rptrPri[1] | 480/480 (silent 28 / err 452 / undet 0) | 274/288 (silent 20 / err 254 / undet 14) | 267/288 (silent 2 / err 265 / undet 21) |
| rptrSec[0] | 452/480 (silent 0 / err 452 / undet 28) | 274/288 (silent 0 / err 274 / undet 14) | 277/288 (silent 0 / err 277 / undet 11) |
| rptrSec[1] | 452/480 (silent 0 / err 452 / undet 28) | 265/288 (silent 0 / err 265 / undet 23) | 254/288 (silent 0 / err 254 / undet 34) |
| wErr[0] | 480/480 (silent 0 / err 480 / undet 0) | 0/288 (silent 0 / err 0 / undet 288) | 288/288 (silent 0 / err 288 / undet 0) |
| rErr[0] | 480/480 (silent 0 / err 480 / undet 0) | 0/288 (silent 0 / err 0 / undet 288) | 288/288 (silent 0 / err 288 / undet 0) |
| underRst[0] | 454/480 (silent 454 / err 0 / undet 26) | 14/288 (silent 14 / err 0 / undet 274) | 287/288 (silent 287 / err 0 / undet 1) |

### Storage bits 0..15

| bit | flip det. | stuck0 det. | stuck1 det. |
|---|---:|---:|---:|
| storage[0] | 189/480 | 201/288 | 155/288 |
| storage[1] | 189/480 | 180/288 | 221/288 |
| storage[2] | 189/480 | 219/288 | 175/288 |
| storage[3] | 189/480 | 152/288 | 241/288 |
| storage[4] | 189/480 | 199/288 | 168/288 |
| storage[5] | 189/480 | 172/288 | 205/288 |
| storage[6] | 189/480 | 173/288 | 159/288 |
| storage[7] | 189/480 | 147/288 | 185/288 |
| storage[8] | 179/480 | 167/288 | 199/288 |
| storage[9] | 179/480 | 195/288 | 209/288 |
| storage[10] | 179/480 | 225/288 | 178/288 |
| storage[11] | 179/480 | 185/288 | 202/288 |
| storage[12] | 179/480 | 190/288 | 190/288 |
| storage[13] | 179/480 | 180/288 | 196/288 |
| storage[14] | 179/480 | 176/288 | 171/288 |
| storage[15] | 179/480 | 162/288 | 186/288 |

### ARST_VALUE bit flips and spurious reset

| field | bit | faulty value | detected/runs | err_o flagged | functional mismatch | silent corruption | invariant violated |
|---|---:|---:|---|---:|---:|---:|---:|
| rErr | 0 | 1 | 28/28 | 28 | 0 | 0 | 28 |
| rptrPri | 0 | 1 | 28/28 | 28 | 28 | 0 | 28 |
| rptrPri | 1 | 1 | 28/28 | 28 | 28 | 0 | 28 |
| rptrSec | 0 | 0 | 28/28 | 28 | 0 | 0 | 28 |
| rptrSec | 1 | 0 | 28/28 | 28 | 0 | 0 | 28 |
| underRst | 0 | 0 | 28/28 | 0 | 28 | 28 | 0 |
| wErr | 0 | 1 | 28/28 | 28 | 0 | 0 | 28 |
| wptrPri | 0 | 1 | 28/28 | 28 | 28 | 0 | 28 |
| wptrPri | 1 | 1 | 28/28 | 28 | 28 | 0 | 28 |
| wptrSec | 0 | 0 | 28/28 | 28 | 0 | 0 | 28 |
| wptrSec | 1 | 0 | 28/28 | 28 | 0 | 0 | 28 |

Spurious one-cycle `rst_ni=0` pulse on the pristine netlist:

- 480/480 detected by output mismatch; `err_o` flagged 0; functional mismatch 480; silent corruption 480; invariant violated 0; state diverged 480.
  This class is a separate one-cycle reset event (mid-stream reset caveat),
  not mixed into the register-bit fault totals.

## Undetected corners and observations

Rows with at least one undetected run (sorted by undetected fraction; full
detail in `fault_summary.csv` and `results.json:rows`):

| class | bit | value | undetected/runs | silent state-only |
|---|---|---:|---|---:|
| stuck0 | rErr[0] | 0 | 288/288 | 0 |
| stuck0 | wErr[0] | 0 | 288/288 | 0 |
| stuck0 | underRst[0] | 0 | 274/288 | 14 |
| flip | storage[10] | None | 301/480 | 301 |
| flip | storage[11] | None | 301/480 | 301 |
| flip | storage[12] | None | 301/480 | 301 |
| flip | storage[13] | None | 301/480 | 301 |
| flip | storage[14] | None | 301/480 | 301 |
| flip | storage[15] | None | 301/480 | 301 |
| flip | storage[8] | None | 301/480 | 301 |
| flip | storage[9] | None | 301/480 | 301 |
| flip | storage[0] | None | 291/480 | 291 |
| flip | storage[1] | None | 291/480 | 291 |
| flip | storage[2] | None | 291/480 | 291 |
| flip | storage[3] | None | 291/480 | 291 |
| flip | storage[4] | None | 291/480 | 291 |
| flip | storage[5] | None | 291/480 | 291 |
| flip | storage[6] | None | 291/480 | 291 |
| flip | storage[7] | None | 291/480 | 291 |
| stuck0 | storage[7] | 0 | 141/288 | 44 |
| stuck0 | storage[3] | 0 | 136/288 | 52 |
| stuck1 | storage[0] | 1 | 133/288 | 39 |
| stuck1 | storage[6] | 1 | 129/288 | 36 |
| stuck0 | storage[15] | 0 | 126/288 | 35 |
| stuck0 | storage[8] | 0 | 121/288 | 41 |
| stuck1 | storage[4] | 1 | 120/288 | 40 |
| stuck1 | storage[14] | 1 | 117/288 | 29 |
| stuck0 | storage[5] | 0 | 116/288 | 44 |
| stuck0 | storage[6] | 0 | 115/288 | 24 |
| stuck1 | storage[2] | 1 | 113/288 | 38 |
| stuck0 | storage[14] | 0 | 112/288 | 24 |
| stuck1 | storage[10] | 1 | 110/288 | 33 |
| stuck0 | storage[13] | 0 | 108/288 | 46 |
| stuck0 | storage[1] | 0 | 108/288 | 48 |
| stuck0 | storage[11] | 0 | 103/288 | 32 |
| stuck1 | storage[7] | 1 | 103/288 | 41 |
| stuck1 | storage[15] | 1 | 102/288 | 39 |
| stuck0 | storage[12] | 0 | 98/288 | 38 |
| stuck1 | storage[12] | 1 | 98/288 | 37 |
| stuck0 | storage[9] | 0 | 93/288 | 31 |

- **stuck0 with zero observable detection**: rErr[0], wErr[0]. These faults do not change any output port on the tested traces.
- **`err_o` separation**: `err_o` assertion, functional-only mismatch (silent
  corruption), and undetected runs are counted independently in every table above.
  A functional mismatch with `err_o=0` is still observable (silent corruption),
  not "undetected".
- **Error-register stuck-at-0**: `wErr`/`rErr` are 0 on legal trajectories, so a
  single stuck-at-0 fault on an error register does not raise `err_o` by itself
  (masking appears only in a multi-fault scenario, out of scope here).
- **`underRst` stuck-at-0**: after the deasserted reset cycle `underRst` is
  already 0; late stuck-at-0 injections are mostly behaviorally identical to
  the fault-free state. Stuck-at-1 or early injections can gate handshakes.
- **Storage bits**: observable only when the affected byte lane is read
  before the bit is overwritten; otherwise the state corrupts silently.
- **Secondary pointers / error registers**: outputs depend on the primary
  pointer, so secondary/error divergence is exposed on a subsequent clock via
  the redundant-counter check. Last-cycle injections can fall outside the finite
  trace horizon and are counted as undetected, not as impossible to detect.
- **ARST_VALUE and spurious reset**: reset-value-bit faults diverge in all
  sampled runs; a one-cycle spurious reset changes handshake outputs without
  asserting `err_o` and is kept as a separate class (mid-stream reset caveat).

## Counterexample replays

Cycle-by-cycle replays of representative detected/silent cases are in
`counterexamples.md` and `counterexamples.json`. Excerpt:

```markdown
# Counterexample replays

## flip wptrPri[0] value=None (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=0, first_signals=['depth', 'rvalid'], replay_matches_example=True, err_invariant_violated=True

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0111/0011000/0000000000000000` | `1,1,00,0,1,0` | depth,rvalid | False |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `1001/0011100/0001000100000000` | `0,1,00,1,2,1` | depth,err,full,rdata,wready | False |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001000100000000` | `0,1,00,1,2,0` | rdata | True |

## flip wptrSec[0] value=None (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=1, first_signals=['err'], replay_matches_example=True, err_invariant_violated=True

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0010/0011000/0000000000000000` | `1,0,00,0,0,0` |  | False |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0101/0011100/0000000000010001` | `1,1,11,0,1,1` | err | False |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011100/0001001000010001` | `0,1,11,1,2,1` | err | False |
| 3 | (1,13,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |

## flip storage[5] value=None (trace `directed_fill_full_drain`, inject cycle 0)

- detected=False, first_cycle=None, first_signals=None, replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011000/0000000000100000` | `1,0,00,0,0,0` |  | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` |  | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 3 | (1,13,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 4 | (1,20,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 5 | (1,21,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| … | | | | | | | |
| 20 | (1,36,1) | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` |  | True |
| 21 | (1,37,1) | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` |  | True |
| 22 | (1,10,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |
| 23 | (1,11,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |

## stuck0 wErr[0] value=0 (trace `directed_fill_full_drain`, inject cycle 0)

- detected=False, first_cycle=None, first_signals=None, replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` |  | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` |  | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 3 | (1,13,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 4 | (1,20,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| 5 | (1,21,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` |  | True |
| … | | | | | | | |
| 20 | (1,36,1) | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` | `0110/0011000/0011010100110110` | `1,1,36,0,1,0` |  | True |
| 21 | (1,37,1) | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` | `1001/0110000/0011011100110110` | `1,1,37,0,1,0` |  | True |
| 22 | (1,10,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |
| 23 | (1,11,0) | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` | `1100/0110000/0011011100010000` | `0,1,37,1,2,0` |  | True |

## stuck1 underRst[0] value=1 (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=0, first_signals=['wready'], replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | wready | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | depth,rdata,rvalid,wready | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | depth,full,rdata,rvalid | True |

## arst_bitflip wptrPri[0] value=1 (trace `directed_fill_full_drain`, inject cycle -1)

- detected=True, first_cycle=-1, first_signals=['depth', 'rvalid'], replay_matches_example=True, err_invariant_violated=True

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0111/0011100/0000000000000000` | `1,1,00,0,1,1` | depth,err,rvalid | False |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `1001/0011100/0001000100000000` | `0,1,00,1,2,1` | depth,err,full,rdata,wready | False |

## spurious_reset rst_ni[0] value=0 (trace `directed_fill_full_drain`, inject cycle 0)

- detected=True, first_cycle=0, first_signals=['wready'], replay_matches_example=True, err_invariant_violated=False

| cyc | in (wv,wd,rr) | golden state (wpri,wsec,rpri,rsec,werr,rerr,under,storage) | golden out (wready,rvalid,rdata,full,depth,err) | faulty state | faulty out | mismatch | inv_ok |
|---|---|---|---|---|---|---|---|
| 0 | (1,10,0) | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | `0011/0011001/0000000000000000` | `0,0,00,0,0,0` | wready | True |
| 1 | (1,11,0) | `0110/0011000/0000000000010001` | `1,1,11,0,1,0` | `0011/0011000/0000000000000000` | `1,0,00,0,0,0` | depth,rdata,rvalid | True |
| 2 | (1,12,0) | `1001/0011000/0001001000010001` | `0,1,11,1,2,0` | `0110/0011000/0000000000010010` | `1,1,12,0,1,0` | depth,full,rdata,wready | True |

```

## Limitations and non-claims

- **Synthetic 2-state model only**: no X/4-state values, timing, glitches,
  metastability, pulse-width effects, or analog/physical fault modeling.
- **Register-bit faults only**: the 8 sequential cells (27 state bits) are
  covered for flip/stuck-at; combinational-cell output faults, clock/reset
  network faults, and combinational permanent faults were not injected.
- **Single fault only**: no multiple simultaneous faults or fault sequences;
  masking combinations (e.g. error flag stuck-at-0 plus pointer fault) are
  not explored.
- **Finite sampling, not a proof**: 28 traces (24 random, 4 directed; 480 normal cycles total; fixed seed `0x148`); undetected means not detected within this campaign/horizon, not proven undetectable.
- **Stuck-at abstraction**: modeled as a permanent post-edge Q override from
  the injection cycle onward; reset cannot clear it; cell-library stuck-at
  fault semantics were not derived.
- **`clr_i=0`** in the main campaign (contract scope); `clr_i=1` and mid-stream
  reset storage-write caveats are not mixed into the main totals.
- **No physical fault completeness, security guarantee, or real-chip claim**;
  results are exploratory sensitivity evidence for the synthetic model and
  not a publication/artifact metadata change.
