# T-013 probe3: prim_count representation-only shim equivalence

Exploration probe for the (2c) shim / equivalence requirement. It compares
the existing `prim_fifo_secure` shim files (read-only pin) against the pinned
upstream OpenTitan files with Yosys 0.71+164 (`read_slang` plugin), SBY and
EQY for small `prim_count` parameter instances.

## Scope and non-claims

- **Claim under test**: the existing `prim_count` shim is representation-only
  relative to upstream `prim_count.sv` for the tested parameter instances
  (`Width=2/ResetValue=0`, `Width=2/ResetValue=1`, `Width=3/ResetValue=2`,
  `PossibleActions=4'hF` default), as checked by Yosys equiv/SBY/EQY.
- **Not claimed**: full `prim_fifo_sync` or other module equivalence;
  synthesis/gate-level/physical equivalence; X/4-state or timing/glitch/
  metastability behavior; arbitrary parameter sweep beyond the listed
  configs; INC_ASSERT assertion behavior (assertions are preprocessed out);
  physical/security/fault-completeness guarantees; publication or artifact
  metadata changes.
- Inputs are read-only snapshots; existing tasks/contracts/JSON/Lean/
  crosscheck scripts are not modified.

## Provenance, tools and reproduction

- Probe id: `shim-equivalence`; subject: prim_count representation-only shim vs pinned upstream prim_count.
- Upstream: `lowRISC/opentitan` commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`.
- Builder script: `equiv_probe.py` (SHA-256 `ff91ce7b776a09b128a64cf0a26083a4b11b59a92dd78b145f3b8258c935d278`).
- Seed: 0 (`0x0`): none; deterministic formal runs, seed is a fixed placeholder.
- Reproduce: `python3 research/explorations/shim-equivalence/run.py`.
- Determinism: same Python/platform reruns/checkout paths give byte-identical
  `results.json`, `REPORT.md`, `README.md`, `manifest.json`; `logs/` and
  `run.log` contain tool output/timestamps wall-times and are excluded.

### Tool versions

| tool | version | expected |
|---|---|---|
| yosys | `Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)` | True |
| sby | `SBY v0.71-7-gb21f778` | True |
| eqy | `EQY v0.71-3-gd35005d` | True |
| slang | `slang version 12.1.0+42710c788` | True |
| bitwuzla | `0.9.1` | True |
| z3 | `Z3 version 4.15.5 - 64 bit` | True |
| yosys-abc | `UC Berkeley, ABC 1.01 (compiled Dec  1 2026 16:34:42)` | True |

- Resolution source: `documented_local_fallback`.
- Provisioning/acquisition: Preinstalled YosysHQ oss-cad-suite unpacked at volatile /tmp/opencode/ocs-second/oss-cad-suite (not committed). run.py locates yosys/sby/eqy from --tools-bin, OSS_CAD_SUITE_BIN, PATH, or the documented local fallback, and verifies exact versions: Yosys 0.71+164 (git sha1 9e75a4385), SBY v0.71-7-gb21f778, EQY v0.71-3-gd35005d, yosys-slang plugin with slang 12.1.0+42710c788, bitwuzla 0.9.1, z3 4.15.5, yosys-abc (= UC Berkeley ABC 1.01; present but not directly invoked by these flows). To re-provision: obtain a YosysHQ oss-cad-suite build containing those tool versions and the yosys-slang plugin (or point --tools-bin at one).

### Input pins (path + size + SHA-256; expected from repo manifests)

| role | path | size | SHA-256 | match |
|---|---|---:|---|---|
| upstream:prim_count | `research/explorations/shim-equivalence/inputs/upstream/prim_count.sv` | 12206 | `ca250480197b9558b8159072138eece290f1a678bcfe6be32e601c44931c898d` | True |
| upstream:prim_count_pkg | `research/explorations/shim-equivalence/inputs/upstream/prim_count_pkg.sv` | 595 | `8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df` | True |
| upstream:prim_generic_flop | `research/explorations/shim-equivalence/inputs/upstream/prim_generic_flop.sv` | 620 | `aee23ae22d314f2e9ef672f1d2da4555d29e9a0e0dc2d2b5f8b81f6396a39951` | True |
| upstream:prim_assert | `research/explorations/shim-equivalence/inputs/upstream/prim_assert.sv` | 9966 | `d717d5dbcba3b5aa8a731ef9f8af18b036b49edef282f0a43a51f5ad2dd9bb40` | True |
| upstream:assert_dummy_macros | `research/explorations/shim-equivalence/inputs/upstream/prim_assert_dummy_macros.svh` | 1102 | `cac4a930105da662547de873f0b80246074fb22df9a398663e1c8ac3e7998218` | True |
| upstream:assert_standard_macros | `research/explorations/shim-equivalence/inputs/upstream/prim_assert_standard_macros.svh` | 6761 | `4835706249e017eae999256ea807c526a39a49729196fc0aa18bb8818de86ab6` | True |
| upstream:assert_yosys_macros | `research/explorations/shim-equivalence/inputs/upstream/prim_assert_yosys_macros.svh` | 2709 | `d1fd8c350785a7c6d8cccc0b0c385392b71575397e7dc58c70f07716c8f9f3a3` | True |
| upstream:assert_sec_cm | `research/explorations/shim-equivalence/inputs/upstream/prim_assert_sec_cm.svh` | 7571 | `25db89fe5f250c1bcbd808d0b4808206b9e85ac337b26e4ebb23f2ad569e1a13` | True |
| upstream:prim_flop_macros | `research/explorations/shim-equivalence/inputs/upstream/prim_flop_macros.sv` | 3576 | `2e8e6c2ee484899ae5d0020eaf0c9732c31537c60c30cb2a0a0acd2e92baee03` | True |
| upstream:LICENSE | `research/explorations/shim-equivalence/inputs/upstream/LICENSE` | 11358 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` | True |
| shim:prim_count | `research/tasks/prim-fifo-secure/probe/shim/prim_count.sv` | 12455 | `c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039` | True |
| shim:prim_count_pkg | `research/tasks/prim-fifo-secure/probe/shim/prim_count_pkg.sv` | 708 | `aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15` | True |
| shim:prim_flop | `research/tasks/prim-fifo-secure/probe/shim/prim_flop.sv` | 612 | `6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549` | True |
| shim:prim_util_pkg | `research/tasks/prim-fifo-secure/probe/shim/prim_util_pkg.sv` | 1034 | `121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920` | True |
| pin:base_manifest | `external/opentitan/sources.json` | 3975 | `44e905ea824de9168bbf2fa31668bb225fffc89a02af1ce97084a25602c10ebe` | True |
| pin:secure_manifest | `external/opentitan/sources-prim-fifo-secure.json` | 4368 | `04c909a8dd3c01d374e2179a91258e953d95f3f93552a0a9cbfb05b9337389e6` | True |
| harness:miter_plain | `research/explorations/shim-equivalence/harness/miter_plain.sv` | 1515 | `c178b94b2166b0d93646ef5ef805403d02c8848030af87a82378cd257e276cf4` | True |
| harness:miter_dbg | `research/explorations/shim-equivalence/harness/miter_dbg.sv` | 1717 | `7d369bb02c7e0bd31d610fb8fce4f7179efbf4d14876a6f77cdb9470ad200777` | True |

## Shim transform scope and representation-only checks

Transform claims (text in `results.json:config.transforms_claimed`):

- prim_count_pkg: enum typedef action_e -> 4-bit localparam values Clr=1, Set=2, Incr=4, Decr=8; action_mask_t preserved
- prim_flop: module rename-only from upstream prim_generic_flop
- prim_count: header import removal; PossibleActions parameter type logic[3:0]=4'hF; flattened arrays with indexed part-selects; assertions excluded (INC_ASSERT undefined)
- prim_util_pkg: reused #46 vbits shim, not exercised by the prim_count equivalence runs

| transform check | pass | sabotage detected |
|---|---|---|
| prim_count_pkg enum->localparam values | True | True |
| prim_flop rename-only reconstructs upstream | True | True |
| prim_count representation tokens | True | True |

The prim_count shim transform is additionally checked formally below
(stronger than textual token checks); the package check establishes exact
constant values/widths, and the flop check establishes byte-identical
rename-only reconstruction of upstream `prim_generic_flop.sv`.

Transform check limits: these text/local checks are necessary
representation-only evidence and are sabotage-checked, but by themselves
they do not prove all active logic unchanged; the formal equivalence runs
below support only the listed parameter configs, not a parameter-wide proof.

## Formal equivalence results

Semantics/setup (from `results.json:config.semantics`):

- `state_model`: 2-state bitvector formal (no X/4-state abstraction).
- `reset_assumption`: SBY miter wrapper assumes rst_ni=0 at cycle 0 (f_past_valid initial 0); thereafter rst_ni and all inputs are unconstrained.
- `clr_i`: unconstrained (both 0 and 1 covered by formal runs).
- `async_reset_normalization`: Yosys equiv and SBY prep apply async2sync to $adff/$adffe cells; EQY also proved without explicit async2sync in this environment.
- `observability_transform`: sby_prove_dbg verification copies add output dbg_state_o = {err_q, cnt_q} identically to gold and gate (no logic change) so state equality is inductive.
- `gold_package`: upstream prim_count_pkg.sv is read unmodified via yosys-slang read_slang; gate prim_count does not import prim_count_pkg.
- SBY BMC depth: 12; SBY prove depth: 12; EQY: strategy `simple`, `use sat`, depth 10.

Claim limits (explicit):
- `parameter_range`: only Width=2/ResetValue=0, Width=2/ResetValue=1, Width=3/ResetValue=2 with PossibleActions=4'hF; no all-parameter or other module claim
- `input_range`: after cycle-0 reset assumption in SBY, all module inputs are unconstrained: clr_i, set_i, set_cnt_i, incr_en_i, decr_en_i, step_i, commit_i, and rst_ni (including later reset assertions). Yosys equiv/EQY have no initial-reset assumption and prove after async2sync / partition matching.
- `bounded_scope`: SBY BMC and EQY sat proofs are bounded at depth 12 and 10 respectively; no claim beyond those depths. SBY prove is k-induction (unbounded under its assumptions); Yosys equiv is unbounded after async2sync for the listed configs.
- `transform_check_limits`: text/local transform checks provide necessary representation-only evidence and sabotage-checked token preservation; they alone do not prove all active logic unchanged. The formal equivalence runs support only the listed parameter configs, not a parameter-wide proof.

### Commands

- `yosys_equiv`: `yosys -q -p 'read_slang --top <gold|gate> -G Width=<W> -G ResetValue=<R> -I upstream <files>; hierarchy -check -top <gold|gate>; proc; opt; memory; opt; flatten; opt; write_json <gold|gate>.json'; yosys -p 'read_json gold.json; read_json gate.json; async2sync; equiv_make prim_count_gold prim_count_gate equiv; hierarchy -top equiv; equiv_simple -seq 5; equiv_induct; equiv_status -assert'`
- `sby_bmc_plain`: `sby -f job.sby  # [options] mode bmc, depth 12; [engines] smtbmc bitwuzla; [script] read_slang -I . --top prim_count_miter -G Width=<W> -G ResetValue=<R> prim_count_pkg.sv prim_flop_gold.sv prim_flop_gate.sv prim_count_gold.sv prim_count_gate.sv miter.sv; prep -top prim_count_miter`
- `sby_prove_dbg`: `same as sby_bmc_plain but [options] mode prove, depth 12 and harness miter_dbg.sv (identical dbg_state_o={err_q,cnt_q} observation port added to gold/gate verification copies)`
- `eqy_simple`: `eqy -f prim_count.eqy -j 1  # [gold] read_json gold.json; prep -top prim_count; [gate] read_json gate.json; prep -top prim_count; [strategy simple] use sat; depth 10`
- `supporting_commands.compile_gold_eqy`: `yosys -q -p 'read_slang --top prim_count -G Width=<W> -G ResetValue=<R> -I upstream upstream/prim_count_pkg.sv upstream/prim_flop.sv upstream/prim_count_gold_json.sv; hierarchy -check -top prim_count; proc; opt; memory; opt; flatten; opt; write_json gold.json'`
- `supporting_commands.compile_gate_eqy`: `yosys -q -p 'read_slang --top prim_count -G Width=<W> -G ResetValue=<R> -I upstream upstream/prim_flop.sv upstream/prim_count_gate_json.sv; hierarchy -check -top prim_count; proc; opt; memory; opt; flatten; opt; write_json gate.json'`

| config | Width | ResetValue | Yosys equiv (cells proven/unproven) | SBY BMC plain | SBY prove (+dbg state) | EQY simple (partitions proved) |
|---|---:|---:|---|---|---|---|
| w2_r0 | 2 | 0 | pass (58/0) | pass | pass | pass (45) |
| w2_r1 | 2 | 1 | pass (58/0) | pass | pass | pass (45) |
| w3_r2 | 3 | 2 | pass (77/0) | pass | pass | pass (54) |

- `yosys_equiv`: `read_slang` compiles gold/gate separately, `async2sync`,
  `equiv_make` + `equiv_simple` + `equiv_induct` + `equiv_status -assert`.
- `sby_bmc_plain`: bounded miter on original interfaces with initial-reset
  assumption (`mode bmc`, depth 12, `smtbmc bitwuzla`); outputs compared.
- `sby_prove_dbg`: unbounded `mode prove` (k-induction) with identical
  `dbg_state_o = {err_q, cnt_q}` observation outputs added to both
  verification copies (no logic change), plus output assertions.
- `eqy_simple`: EQY partition equivalence on compiled JSON (`sat`, depth 10);
  both designs use the same `prim_flop` shim flop while gold uses upstream
  `prim_count.sv` + `prim_count_pkg.sv` and gate uses shim `prim_count.sv`.

## Sabotage controls

| sabotage | description | Yosys equiv | SBY BMC | CEX step | detected | log |
|---|---|---|---|---:|---|---|
| sabotage_saturation_removed | overflow saturation removed from gate prim_count copy | unproven | cex | 2 | True | `logs/sabotage_saturation_removed_sby_bmc.log` |
| sabotage_error_compare_changed | err_d sum comparison changed from all-ones to all-zeros | unproven | cex | 2 | True | `logs/sabotage_error_compare_changed_sby_bmc.log` |

Both semantically broken shim variants are rejected by both the Yosys
equivalence flow and SBY BMC (counterexample found); CEX VCD files are
saved under `logs/` when produced.

## Negative results and tool constraints (not hidden)

- **Built-in Yosys 0.71 `read_verilog -sv` limitation**: unsupported_by_builtin_frontend; exit codes `[1, 1]`; errors `['ERROR: syntax error, unexpected TOK_USER_TYPE', "ERROR: syntax error, unexpected TOK_IMPORT, expecting '#' or '(' or ';'"]`. Resolution: Yosys 0.71 built-in -sv frontend rejected upstream enum typedef / module import; used yosys-slang read_slang plugin (slang 12.1.0+42710c788) instead.
- **Async-FF normalization needed**: unsupported_without_normalization; exit code `1`; errors `['ERROR: No SAT model available for async FF cell $auto$ff.cc:337:slice$1_gate ($adffe).  Consider running `async2sync` or `clk2fflogic` first.']`. Resolution: Yosys SAT/equiv flow rejected async FF cells ($adff/$adffe); applied async2sync before equiv_make (SBY prep also applies async2sync).
- **SBY prove without state observation**: status `inconclusive` (exit code 4); expected `not_pass (basecase bounded pass, induction fails on unreachable mismatched states)`. Adding identical dbg_state_o observation ports to both verification copies makes the property inductive; see sby_prove_dbg runs.
- Full logs for all runs are in `logs/` (excluded from byte-identical
  determinism claims because tools print wall times/absolute temp paths).

## Outcome classification (pass / CEX / inconclusive / unsupported / timeout)

- Rule: only explicit status == pass is counted as equivalence pass; cex, unproven, inconclusive, unsupported, compile_error, and timeout are never counted as pass
- Positive equivalence runs: 12/12 pass; sabotage controls detected: 2/2.

| status | count |
|---|---:|
| pass | 12 |
| cex | 2 |
| unproven | 2 |
| inconclusive | 1 |
| unsupported | 2 |
| fail | 0 |
| compile_error | 0 |
| timeout | 0 |

- Diagnostic statuses: `{'builtin_read_verilog_limitation': 'unsupported_by_builtin_frontend', 'equiv_requires_async2sync': 'unsupported_without_normalization', 'sby_prove_without_state_observation': 'inconclusive'}`
- CEX traces from sabotage controls are saved under `logs/` (`*_trace.vcd`);
  timeout/inconclusive/unsupported are never counted as pass.

## Controls and existing regression

| control | pass |
|---|---|
| tool_versions_match | True |
| yosys_slang_plugin_available | True |
| tool_resolution | True |
| pinned_inputs_match | True |
| shim_snapshot_matches_promoted | True |
| transform_prim_count_pkg | True |
| transform_prim_flop_rename | True |
| transform_prim_count_representation | True |
| transform_sabotage_checks_detected | True |
| all_equivalence_runs_pass | True |
| sabotage_controls_detected | True |
| negative_diagnostics_recorded | True |
| existing_crosscheck_regression | True |
| existing_audit_stats_check | True |
| existing_claims_check | True |

- Failures: `[]`.

| existing regression | command | exit | pass | log |
|---|---|---:|---|---|
| existing_crosscheck | `python3 scripts/crosscheck/prim-fifo-secure.py` | 0 | True (checks 92) | `logs/crosscheck_regression.log` |
| existing_audit_stats_check | `python3 scripts/audit_stats.py --check` | 0 | True | `logs/audit_stats_check.log` |
| existing_claims_check | `python3 scripts/claims.py check` | 0 | True | `logs/claims_check.log` |

## Limitations

- Formal equivalence covers `prim_count` only for the listed parameter
  instances and default `PossibleActions=4'hF`; not a parameter-wide proof.
- The Yosys equiv/SBY/EQY runs operate after tool normalization
  (`async2sync`, packetized/2-state SMT bitvectors); X/4-state semantics have
  no representation in these tools and are out of scope.
- The gold RTL is parsed by the `yosys-slang` plugin (required because the
  built-in Yosys 0.71 frontend rejects upstream enum/import syntax); this is a
  trusted tool dependency recorded with version/hash provenance.
- The unbounded SBY proof uses verification-only copies with an added
  internal-state observation port applied identically to gold and gate;
  this is a proof harness transform, not part of the shipped shim.
- `prim_util_pkg.sv` is pinned/checked for snapshot consistency but is not
  instantiated by `prim_count`; assertion code (`INC_ASSERT`) is excluded.
- Bounded results are only for the stated depths: SBY BMC depth 12 and EQY
  sat depth 10; no claim is made for longer bounds. SBY prove is k-induction
  unbounded only under its reset/state-observation assumptions.
- Active-logic invariance beyond the tested parameter configs is not proved
  by the textual transform checks; the formal runs cover only the listed
  instances. `step_i`, `set_cnt_i`, `commit_i` and all other inputs are
  unconstrained after the initial reset assumption.
- No physical-fault, security, synthesis-quality, or publication claim is
  made; this is an exploration artifact only.
