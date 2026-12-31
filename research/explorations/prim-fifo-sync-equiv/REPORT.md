# T-025: prim_fifo_sync shim/adaptation equivalence (upstream vs patched)

Formal equivalence extension of the T-013 probe3 `prim_count` shim
probe to the full OpenTitan `prim_fifo_sync` closure at `Depth=2,
Width=8, Pass=0, OutputZeroIfEmpty=1, NeverClears=0`, for `Secure=0`
and `Secure=1`.

## Scope and non-claims

- Read-only pinned upstream snapshot vs scratch patched/shim adapted gate;
  no existing task, shim, patch, JSON, or Lean file is modified.
- Claim tested: upstream unpatched `prim_fifo_sync` (2-D storage) is
  sequentially equivalent to the adapted gate (storage-flatten patch +
  `prim_util_pkg::vbits` assignment shim; Secure=1 additionally uses the
  existing `prim_count` / `prim_count_pkg` / `prim_flop` representation-only
  shims) for the two listed configs only.
- Not claimed: all Depth/Width/Pass/parameter combinations, Depth=0/1/other
  widths, full SystemVerilog semantics, X/4-state/Z behavior, timing/
  metastability, synthesis/gate-level, physical/security guarantees, new
  RTL vulnerabilities, or publication/artifact metadata changes.
- Reset model: SBY cycle 0 assumes `rst_ni=0` (first post-reset path),
  thereafter `rst_ni` and all other inputs including `clr_i` are free binary
  values (mid-stream reset and clear are covered). Yosys equiv/EQY apply
  `async2sync` and have no initial reset assumption; `rst_ni` is a free input.
- 2-state formal only: X/Z/4-state behavior is explicitly out of scope.
- `storage` is reset-less in upstream (`always_ff @(posedge clk_i)` with no
  reset branch) and is observable only through `rdata_o` when non-empty
  (`OutputZeroIfEmpty=1` forces 0 while empty). BMC/cover compare outputs on
  reset trajectories; `sby_prove_dbg` uses verification-only copies with an
  identical `dbg_state_o` observation port and asserts non-storage internal
  state equality, legal occupancy `depth_o <= 2`, and storage equality only
  for occupied slots (unoccupied reset-less storage is left unconstrained).

## Provenance, tools, inputs and commands

- Probe id: `prim-fifo-sync-equiv`; upstream commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`.
- Seed: 0 (`0x0`): none; deterministic formal runs, fixed placeholder seed 0.
- Builder script: `fifo_equiv_probe.py` (SHA-256 `fdd5087cbdab245f7d7af7597546c943c535b8d70067ef9e10cae7d762ca82d3`).
- Reproduce: `python3 research/explorations/prim-fifo-sync-equiv/run.py`.

| tool | primary version | expected match |
|---|---|---|
| yosys | `Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)` | True |
| sby | `SBY v0.71-7-gb21f778` | True |
| eqy | `EQY v0.71-3-gd35005d` | True |
| slang | `slang version 12.1.0+42710c788` | True |
| bitwuzla | `0.9.1` | True |

- Resolution source: `permanent`; permanent path `~/.local/opt/oss-cad-suite/bin` present: `True`; fallback path `/tmp/opencode/ocs-second/oss-cad-suite/bin` present: `True`.
- Fallback versions (when present; used only if the permanent path is unavailable):
  - yosys: `Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)` (available=True, expected_match=True)
  - sby: `SBY v0.71-7-gb21f778` (available=True, expected_match=True)
  - eqy: `EQY v0.71-3-gd35005d` (available=True, expected_match=True)
  - slang: `slang version 12.1.0+42710c788` (available=True, expected_match=True)
  - bitwuzla: `0.9.1` (available=True, expected_match=True)
- Provisioning/acquisition: Preinstalled YosysHQ oss-cad-suite permanent copy at ~/.local/opt/oss-cad-suite/bin (Yosys 0.71+164 git 9e75a4385, SBY v0.71-7-gb21f778, EQY v0.71-3-gd35005d, yosys-slang plugin/slang 12.1.0+42710c788, bitwuzla 0.9.1). Fallback copy at /tmp/opencode/ocs-second/oss-cad-suite/bin is used only if the permanent path is unavailable. Tools are not committed; --tools-bin/OSS_CAD_SUITE_BIN/PATH override. Re-provision by extracting matching oss-cad-suite.
- Commands:
  - `yosys_compile`: `yosys -q -p 'read_slang --top prim_fifo_sync -G Depth=2 -G Width=8 -G Pass=0 -G OutputZeroIfEmpty=1 -G Secure=<0|1> -G NeverClears=0 -I <inputs> <files>; hierarchy -check -top prim_fifo_sync; proc; opt; memory; opt; flatten; opt; write_json <out>.json'`
  - `yosys_equiv`: `yosys -p 'read_json gold.json; rename prim_fifo_sync prim_fifo_gold; read_json gate.json; rename prim_fifo_sync prim_fifo_gate; async2sync; equiv_make prim_fifo_gold prim_fifo_gate equiv; hierarchy -top equiv; equiv_simple -seq 5; equiv_induct; equiv_status -assert'`
  - `sby_bmc`: `sby -f job.sby (mode bmc depth 8, engines smtbmc bitwuzla; read_json gold_named.json gate_named.json; read -formal fifo_miter.sv; prep -top prim_fifo_sync_miter)`
  - `sby_cover`: `same with mode cover depth 8 and -DWITNESS (non-vacuity witness covers)`
  - `sby_prove_plain`: `same with mode prove depth 8 and plain fifo_miter.sv (recorded as inconclusive negative result, never pass)`
  - `sby_prove_dbg`: `sby -f job.sby (mode prove depth 8; verification-only gold/gate copies with identical dbg_state_o observation port and fifo_miter_dbg.sv asserting non-storage internal state equality, legal occupancy depth_o <= 2, plus occupied-slot storage equality); proof copies compiled via read_slang + proc/opt/flatten`
  - `eqy`: `eqy -f prim_fifo_sync.eqy -j 1 ([gold]/[gate] read_json + async2sync + prep -top prim_fifo_sync; strategy simple: use sat; depth 6)`

| role | path | size | SHA-256 | expected match |
|---|---|---:|---|---|
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_fifo_sync.sv` | 7837 | `2655befe56a70ee672c2f1259a82ef2beb2adf429ed0405bcf26bea7c4de3630` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_fifo_sync_cnt.sv` | 5304 | `be647efa36aa4228db8a9151ac07c83a95cdd9aef71a4488fa619a876d809fbc` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_util_pkg.sv` | 4237 | `6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert.sv` | 9966 | `d717d5dbcba3b5aa8a731ef9f8af18b036b49edef282f0a43a51f5ad2dd9bb40` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_fifo_assert.svh` | 3575 | `9cd4f9edd759567ff6941618477117765e44e810627480b89f41211ea8ba8517` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_dummy_macros.svh` | 1102 | `cac4a930105da662547de873f0b80246074fb22df9a398663e1c8ac3e7998218` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_standard_macros.svh` | 6761 | `4835706249e017eae999256ea807c526a39a49729196fc0aa18bb8818de86ab6` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_yosys_macros.svh` | 2709 | `d1fd8c350785a7c6d8cccc0b0c385392b71575397e7dc58c70f07716c8f9f3a3` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_sec_cm.svh` | 7571 | `25db89fe5f250c1bcbd808d0b4808206b9e85ac337b26e4ebb23f2ad569e1a13` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_flop_macros.sv` | 3576 | `2e8e6c2ee484899ae5d0020eaf0c9732c31537c60c30cb2a0a0acd2e92baee03` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_count.sv` | 12206 | `ca250480197b9558b8159072138eece290f1a678bcfe6be32e601c44931c898d` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_count_pkg.sv` | 595 | `8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_generic_flop.sv` | 620 | `aee23ae22d314f2e9ef672f1d2da4555d29e9a0e0dc2d2b5f8b81f6396a39951` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/inputs/upstream/LICENSE` | 11358 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` | True |
| pinned | `research/tasks/prim-fifo-secure/probe/shim/prim_util_pkg.sv` | 1034 | `121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920` | True |
| pinned | `research/tasks/prim-fifo-secure/probe/shim/prim_count.sv` | 12455 | `c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039` | True |
| pinned | `research/tasks/prim-fifo-secure/probe/shim/prim_count_pkg.sv` | 708 | `aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15` | True |
| pinned | `research/tasks/prim-fifo-secure/probe/shim/prim_flop.sv` | 612 | `6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549` | True |
| pinned | `external/opentitan/shim/prim-fifo-secure/prim_count.sv` | 12455 | `c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039` | True |
| pinned | `external/opentitan/shim/prim-fifo-secure/prim_count_pkg.sv` | 708 | `aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15` | True |
| pinned | `external/opentitan/shim/prim-fifo-secure/prim_flop.sv` | 612 | `6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549` | True |
| pinned | `external/opentitan/shim/prim_util_pkg.sv` | 1034 | `121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/harness/fifo_miter.sv` | 2022 | `26cd0f935b1489e31d26ed88d005fb1f58a48416d3e8266892b1d8463bab47b0` | True |
| pinned | `research/explorations/prim-fifo-sync-equiv/harness/fifo_miter_dbg.sv` | 3122 | `3ab134f29cfa99eb75afd405427b811107321fe9e23af1b3d95b10430ad6775a` | True |
| pinned | `external/opentitan/patches/prim_fifo_sync.patch` | 1752 | `ac2c56d79a4da9b24248f71ee4799e9a2e984177c81f4cac2e745078150f42fb` | True |
| pinned | `external/opentitan/sources.json` | 3975 | `44e905ea824de9168bbf2fa31668bb225fffc89a02af1ce97084a25602c10ebe` | True |
| pinned | `external/opentitan/sources-prim-fifo-secure.json` | 4368 | `04c909a8dd3c01d374e2179a91258e953d95f3f93552a0a9cbfb05b9337389e6` | True |
| pinned | `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` | 60067 | `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6` | True |
| pinned | `research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json` | 176046 | `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20` | True |
| harness_or_regression | `research/explorations/prim-fifo-sync-equiv/harness/fifo_miter.sv` | 2022 | `26cd0f935b1489e31d26ed88d005fb1f58a48416d3e8266892b1d8463bab47b0` | True |
| harness_or_regression | `research/explorations/prim-fifo-sync-equiv/harness/fifo_miter_dbg.sv` | 3122 | `3ab134f29cfa99eb75afd405427b811107321fe9e23af1b3d95b10430ad6775a` | True |
| harness_or_regression | `research/explorations/shim-equivalence/run.py` | 7352 | `38ce6ffce5ab86f33a01d54772f446d908f606d1aa6da6df47f2f0c02c994544` | True |
| harness_or_regression | `research/explorations/shim-equivalence/equiv_probe.py` | 54596 | `ff91ce7b776a09b128a64cf0a26083a4b11b59a92dd78b145f3b8258c935d278` | True |
| harness_or_regression | `research/explorations/shim-equivalence/manifest.json` | 14765 | `74d42a53337b9403f0dd7586489e9639689f8e64da0b0919d2e5da80a835128b` | True |
| harness_or_regression | `scripts/crosscheck/prim-fifo-secure.py` | 45958 | `ab310bbe2b189fddd9d5b69158481ce1c9766ad79d1bd0504fad8b09c5bfe27a` | True |
| harness_or_regression | `scripts/crosscheck/sync-fifo-rtl.py` | 5830 | `0981b8176b34707af529f5f644189f4193683503623d3d53d2ad76055c5f7640` | True |
| harness_or_regression | `scripts/crosscheck/rtl-arbiter.py` | 6028 | `d32566da5b3269a94aeaa00f4b7633f32cc11f3f74ccbcf12a5417185b32cc37` | True |
| harness_or_regression | `scripts/audit_stats.py` | 5763 | `3c3f373e23085be797e960068d8babb1ac53e5fc82d8df774402f642fb2325dd` | True |
| harness_or_regression | `scripts/claims.py` | 11177 | `34b4da9c121b3c38f346ef846d33ba7c71754a9d6b18a7b9779c77ab96fdd357` | True |

Source manifest and promoted-shim consistency:
- `source_manifest_consistency`: pass=True; upstream commit match=True; upstream file checks=13; shim checks=4.
  - `prim_count.sv`: snapshot_matches_promoted=True, manifest_matches_snapshot=True
  - `prim_count_pkg.sv`: snapshot_matches_promoted=True, manifest_matches_snapshot=True
  - `prim_flop.sv`: snapshot_matches_promoted=True, manifest_matches_snapshot=True
  - `prim_util_pkg.sv`: snapshot_matches_promoted=True, manifest_matches_snapshot=True

## Transform checks and negative tool results

- `storage_flatten_patch`: pass=True
  - patched_sha256: `05b8d0164246d7aec7c5707baaef537e80293c3c44c45e35a5e220595f5a5067`
  - expected_sha256: `05b8d0164246d7aec7c5707baaef537e80293c3c44c45e35a5e220595f5a5067`
  - patch_file_sha256: `ac2c56d79a4da9b24248f71ee4799e9a2e984177c81f4cac2e745078150f42fb`
  - changed_line_count: `3`
  - only_storage_hunk_changed: `True`
  - tokens: `{'flat_storage': True, 'indexed_read': True, 'indexed_write': True, 'patch_file_has_hunks': True}`
  - sabotage_patch_detected: `True`
  - changed_lines (3): `[{'line': 184, 'old': '    logic [Depth-1:0][Width-1:0] storage;', 'new': '    logic [Depth*Width-1:0] storage;'}, {'line': 187, 'old': '    assign storage_rdata = storage[fifo_rptr];', 'new': '    assign storage_rdata = storage[fifo_rptr*Width +: Width];'}, {'line': 191, 'old': '        storage[fifo_wptr] <= wdata_i;', 'new': '        storage[fifo_wptr*Width +: Width] <= wdata_i;'}]`
- `prim_util_pkg_vbits_shim`: pass=True
  - tokens: `{'upstream_return_form': True, 'shim_assignment_form': True, 'no_return_in_shim': True}`
  - values_relevant: `{'0': 0, '1': 1, '2': 1, '3': 2, '4': 2, '8': 3, '16': 4}`
  - sabotage_vbits_detected: `True`
  - scope_note: `shim keeps only vbits; other upstream util functions are unused by this FIFO closure`
- `prim_count_pkg`: pass=True
  - detail: tokens={'same_constant_values': True, 'action_mask_t_preserved': True, 'enum_removed_from_shim': True, 'upstream_enum_present': True, 'localparam_width_4bit': True}; extra={'values': {'Clr': 1, 'Set': 2, 'Incr': 4, 'Decr': 8}, 'upstream_values': {'Clr': 1, 'Set': 2, 'Incr': 4, 'Decr': 8}}
  - sabotage_constant_change_detected: `True`
- `prim_flop_rename`: pass=True
  - detail: tokens={'rename_only_reconstructs_upstream': True, 'active_body_unchanged': True}; extra={}
  - sabotage_body_change_detected: `True`
- `prim_count_representation`: pass=True
  - detail: tokens={'upstream_import_present': True, 'shim_import_removed': True, 'parameter_type_default_4bit_allones': True, 'upstream_action_mask_param_present': True, 'upstream_uses_2d_arrays': True, 'shim_uses_flat_indexed_part_select': True, 'active_logic_tokens_preserved': True}; extra={}
  - sabotage_saturation_change_detected: `True`

- `builtin_read_upstream_util_fifo`: status=unsupported_by_builtin_frontend, exit=1, errors=`['ERROR: syntax error, unexpected TOK_ID']`, log=`logs/diag_builtin_upstream_read.log` — Yosys 0.71 built-in read_verilog rejects upstream prim_util_pkg return statement; read_slang used for gold.
- `builtin_read_unpatched_fifo_storage`: status=unsupported_by_builtin_frontend, exit=1, errors=`["ERROR: Failed to detect width of signal access `\\genblk1.gen_normal_fifo.storage'!"]`, log=`logs/diag_builtin_unpatched_fifo.log` — Built-in frontend refuses upstream 2-D storage array; storage flatten patch is required for built-in compile and is the transform being equivalence-checked.

## Semantics and detection scope

- `outputs_compared`: all 6 prim_fifo_sync outputs compared: wready_o, rvalid_o, rdata_o, full_o, depth_o, err_o (including Secure=1 redundant-counter err_o)
- `observation`: Yosys equiv/EQY compare compiled netlist nodes; SBY BMC/cover compare all 6 outputs in a miter after each clock edge with initial reset assumption and free subsequent inputs; SBY prove_dbg uses verification-only copies with identical added dbg_state_o observation ports exposing under_rst, pointers, empty, cnt internal state and flat storage
- `reset_model`: SBY cycle 0 assumes rst_ni=0 (f_past_valid=0 -> assume(!rst_ni)) and thereafter rst_ni is a free binary input, covering mid-stream reset and first post-reset trajectory; Yosys equiv/EQY have no initial-reset assumption and treat rst_ni as a free input with async2sync (arbitrary reset input, not a separate arbitrary-initial-state proof claim)
- `storage_observation`: storage is reset-less in upstream (always_ff @(posedge clk_i) with no reset branch) and is only observable through rdata_o when the FIFO is non-empty (OutputZeroIfEmpty=1 forces rdata_o=0 while empty). BMC/cover compare outputs on reset trajectories; prove_dbg also asserts legal occupancy depth_o <= 2 and storage equality only for occupied slots (depth_o/rptr-derived), allowing arbitrary initial reset-less storage content in unoccupied slots.
- `clr_i`: unconstrained binary input (0 and 1 both covered, including clear/wrap sequences); NeverClears=0
- `x_4state`: formal tools model 2-state bitvectors only; X/Z/4-state behavior is out of scope and not claimed
- `async_reset_normalization`: Yosys equiv and EQY apply async2sync; SBY prep applies async2sync to $adff cells
- `scope`: Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 NeverClears=0, Secure=0 and Secure=1 only
- `status_policy`: pass = explicit tool PASS/proven; cex/unproven/inconclusive/timeout/unsupported/compile_error are never pass
- `sabotage`: semantic sabotage of storage read/write/data, pointer control, Secure=1 err_o comparator and ARST reset must be rejected by Yosys equiv and SBY BMC with saved CEX; transform sabotage checks cover pkg/flop-rename/prim_count representations

- claim limit `parameter_range`: Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 NeverClears=0, Secure=0 and Secure=1 only; no all-parameter or Depth=1/0/other-width claim
- claim limit `input_range`: SBY cycle 0 assumes rst_ni=0; thereafter rst_ni/clr_i/wvalid_i/wdata_i/rready_i are all free binary inputs (clear and mid-stream reset included). Yosys equiv/EQY have no initial reset assumption and treat reset as a free input after async2sync.
- claim limit `bounded_scope`: SBY BMC/cover depth 8 and EQY sat depth 6 are bounded; Yosys equiv is unbounded after async2sync for these configs; SBY prove_plain depth 8 induction attempt is recorded separately (inconclusive and non-pass); SBY prove_dbg proves the inductive invariant on verification-only observation copies under cycle-0 reset assumption (unbounded k-induction, no shipped RTL change).
- claim limit `proof_observation_scope`: prove_dbg adds dbg_state_o observation port identically to gold/gate verification copies and uses legal occupancy (depth_o <= 2) plus occupied-slot storage invariant; it is a proof harness transform, not part of the shipped shim; no X/4-state behavior is modeled.
- claim limit `x_scope`: 2-state formal only; X/Z/4-state behavior not modeled or claimed.
- claim limit `util_scope`: vbits shim behavior verified textually/numerically for relevant values; not a general package equivalence proof.
- claim limit `representation_scope`: pkg/flop/prim_count transform checks are text/local sabotage-checked evidence; formal equivalence covers only listed configs; no parameter-wide proof.

Representation-only proof grounds:
- storage flatten patch: 2-D [Depth-1:0][Width-1:0] storage -> flat [Depth*Width-1:0] with indexed part-selects for read/write (single hunk of 3 changed lines, patched sha 05b8d016...)
- prim_util_pkg vbits shim: return (value==1)?1:$clog2(value) rewritten to assignment form; only vbits is used by this FIFO closure
- Secure=1 uses existing prim_count/prim_count_pkg/prim_flop representation-only shims: prim_count_pkg enum->localparam values, prim_flop rename-only reconstruction of upstream prim_generic_flop, prim_count representation transforms with active logic tokens preserved; formal runs use upstream prim_count+pkg as gold and shim prim_count as gate
- Verification-only proof observation transform: `{'mode': 'prove', 'engine': 'smtbmc bitwuzla', 'depth': 8, 'harness': 'harness/fifo_miter_dbg.sv', 'observation': 'verification-only gold/gate copies add identical dbg_state_o[35:0] port = {storage_flat[15:0], under_rst, fifo_wptr, fifo_rptr, fifo_empty, cnt_dbg[15:0]}; Secure=1 cnt dbg threads {err_q,cnt_q} from the two prim_count instances; no shipped RTL behavior changed', 'invariant': 'legal occupancy invariant depth_o <= 2, non-storage internal state equality, plus storage equality only for occupied slots derived from depth_o and rptr (reset-less storage may be arbitrary in unoccupied slots)', 'reset_assumption': 'cycle 0 assumes rst_ni=0; thereafter free inputs including mid-stream rst_ni/clr_i'}`

## Equivalence results

Parameters: `{'Depth': 2, 'Width': 8, 'Pass': 0, 'OutputZeroIfEmpty': 1, 'NeverClears': 0}`; configs: `[{'name': 'secure0', 'secure': 0}, {'name': 'secure1', 'secure': 1}]`; SBY BMC/cover/plain-prove depth 8; EQY `{'name': 'simple', 'engine': 'sat', 'depth': 6}`.

| config | Secure | cells gold/gate | compile | proof compile | Yosys equiv (proven/unproven) | SBY BMC | cover (covers) | SBY prove plain | SBY prove dbg | EQY simple (partitions) |
|---|---:|---|---|---|---|---|---|---|---|---|
| secure0 | 0 | 39/40 | True | True | pass (77/0) | pass | pass (5) | inconclusive | pass | pass (45) |
| secure1 | 1 | 96/97 | True | True | pass (233/0) | pass | pass (5) | inconclusive | pass | pass (177) |

Compiled JSON images are provenance-pinned by SHA-256 and cell counts in results;
Yosys equiv proves sequential equivalence after `async2sync`, EQY checks
bounded sat equivalence (depth 6), and SBY BMC/cover run depth 8.
SBY `prove_plain` induction attempts are recorded separately as inconclusive
(non-pass; no internal state observation) and are not counted as pass.
`sby_prove_dbg` uses verification-only gold/gate copies with identical
`dbg_state_o` observation ports (no shipped RTL change) and proves the
inductive invariant under the cycle-0 reset assumption.

Outcome classification (only explicit `pass` is success):

- Equivalence runs total: 12; pass: 10; status counts: `{'inconclusive': 2, 'pass': 10}`
- Status policy check: `{'pass': True, 'synthetic_classification': {'timeout': 'timeout', 'inconclusive': 'inconclusive', 'unsupported': 'unsupported', 'cex': 'cex'}, 'nonpass_run_count': 2, 'note': 'only explicit pass status is pass; timeout/inconclusive/unsupported/unproven/cex/compile_error never pass'}`

## Sabotage controls and CEX

Sabotage cases: 10; detected with saved CEX: 10; run status counts: `{'sby_bmc_cex': 10, 'yosys_equiv_unproven': 10}`.

| sabotage | target | scope | config | description | compile | Yosys equiv | SBY BMC | detected | CEX JSON | CEX VCD |
|---|---|---|---|---|---:|---|---|---|---|---|
| storage_read_ptr | fifo | both | secure0 | storage read pointer replaced by write pointer | 0 | unproven | cex | True | `cex/sab_storage_read_ptr_secure0_bmc.json` | `cex/sab_storage_read_ptr_secure0_bmc.vcd` |
| storage_read_ptr | fifo | both | secure1 | storage read pointer replaced by write pointer | 0 | unproven | cex | True | `cex/sab_storage_read_ptr_secure1_bmc.json` | `cex/sab_storage_read_ptr_secure1_bmc.vcd` |
| storage_write_ptr | fifo | both | secure0 | storage write pointer replaced by read pointer | 0 | unproven | cex | True | `cex/sab_storage_write_ptr_secure0_bmc.json` | `cex/sab_storage_write_ptr_secure0_bmc.vcd` |
| storage_write_ptr | fifo | both | secure1 | storage write pointer replaced by read pointer | 0 | unproven | cex | True | `cex/sab_storage_write_ptr_secure1_bmc.json` | `cex/sab_storage_write_ptr_secure1_bmc.vcd` |
| storage_write_data | fifo | both | secure0 | storage write data inverted | 0 | unproven | cex | True | `cex/sab_storage_write_data_secure0_bmc.json` | `cex/sab_storage_write_data_secure0_bmc.vcd` |
| storage_write_data | fifo | both | secure1 | storage write data inverted | 0 | unproven | cex | True | `cex/sab_storage_write_data_secure1_bmc.json` | `cex/sab_storage_write_data_secure1_bmc.vcd` |
| wptr_incr_ignores_ready | fifo | both | secure0 | write pointer increment ignores wready_o | 0 | unproven | cex | True | `cex/sab_wptr_incr_ignores_ready_secure0_bmc.json` | `cex/sab_wptr_incr_ignores_ready_secure0_bmc.vcd` |
| wptr_incr_ignores_ready | fifo | both | secure1 | write pointer increment ignores wready_o | 0 | unproven | cex | True | `cex/sab_wptr_incr_ignores_ready_secure1_bmc.json` | `cex/sab_wptr_incr_ignores_ready_secure1_bmc.vcd` |
| err_compare_changed | prim_count | secure1 | secure1 | gate prim_count err_o comparator changed from all-ones to all-zeros | 0 | unproven | cex | True | `cex/sab_err_compare_changed_secure1_bmc.json` | `cex/sab_err_compare_changed_secure1_bmc.vcd` |
| arst_broken | prim_flop | secure1 | secure1 | gate prim_flop ARST polarity inverted (posedge active-high reset condition mismatch) | 0 | unproven | cex | True | `cex/sab_arst_broken_secure1_bmc.json` | `cex/sab_arst_broken_secure1_bmc.vcd` |

CEX files saved: `cex/sab_arst_broken_secure1_bmc.json`, `cex/sab_arst_broken_secure1_bmc.vcd`, `cex/sab_err_compare_changed_secure1_bmc.json`, `cex/sab_err_compare_changed_secure1_bmc.vcd`, `cex/sab_storage_read_ptr_secure0_bmc.json`, `cex/sab_storage_read_ptr_secure0_bmc.vcd`, `cex/sab_storage_read_ptr_secure1_bmc.json`, `cex/sab_storage_read_ptr_secure1_bmc.vcd`, `cex/sab_storage_write_data_secure0_bmc.json`, `cex/sab_storage_write_data_secure0_bmc.vcd`, `cex/sab_storage_write_data_secure1_bmc.json`, `cex/sab_storage_write_data_secure1_bmc.vcd`, `cex/sab_storage_write_ptr_secure0_bmc.json`, `cex/sab_storage_write_ptr_secure0_bmc.vcd`, `cex/sab_storage_write_ptr_secure1_bmc.json`, `cex/sab_storage_write_ptr_secure1_bmc.vcd`, `cex/sab_wptr_incr_ignores_ready_secure0_bmc.json`, `cex/sab_wptr_incr_ignores_ready_secure0_bmc.vcd`, `cex/sab_wptr_incr_ignores_ready_secure1_bmc.json`, `cex/sab_wptr_incr_ignores_ready_secure1_bmc.vcd`.
Witness files saved: `witnesses/secure0_cover.json`, `witnesses/secure0_cover_trace0.vcd`, `witnesses/secure0_cover_trace1.vcd`, `witnesses/secure0_cover_trace2.vcd`, `witnesses/secure0_cover_trace3.vcd`, `witnesses/secure1_cover.json`, `witnesses/secure1_cover_trace0.vcd`, `witnesses/secure1_cover_trace1.vcd`, `witnesses/secure1_cover_trace2.vcd`, `witnesses/secure1_cover_trace3.vcd`.

## Controls, regressions and failures

| control | pass |
|---|---|
| tool_versions_match | True |
| fallback_tool_versions | True |
| inputs_pinned | True |
| source_manifest_consistency | True |
| transform_storage_flatten_patch | True |
| transform_prim_util_pkg_vbits_shim | True |
| transform_prim_count_pkg | True |
| transform_prim_flop_rename | True |
| transform_prim_count_representation | True |
| transform_sabotage_checks_detected | True |
| negative_builtin_parser_limits_recorded | True |
| golden_yosys_equiv_pass | True |
| golden_sby_bmc_pass | True |
| golden_sby_cover_witness | True |
| golden_sby_prove_dbg_pass | True |
| golden_eqy_pass | True |
| sabotage_detected_with_cex | True |
| probe3_existing_artifacts_unchanged | True |
| regression_crosscheck_prim_fifo_secure | True |
| regression_crosscheck_sync_fifo | True |
| regression_crosscheck_rtl_arbiter | True |
| regression_audit_stats_check | True |
| regression_claims_check | True |
| regression_probe3_shim_equivalence_rerun | True |
| cex_artifacts_saved | True |
| witness_artifacts_saved | True |
| status_policy_nonpass_never_success | True |

| regression | command | exit | checks | pass | log |
|---|---|---:|---:|---|---|
| crosscheck_prim_fifo_secure | `python3 scripts/crosscheck/prim-fifo-secure.py` | 0 | 92 | True | `logs/crosscheck_prim_fifo_secure.log` |
| crosscheck_sync_fifo | `python3 scripts/crosscheck/sync-fifo-rtl.py` | 0 | None | True | `logs/crosscheck_sync_fifo.log` |
| crosscheck_rtl_arbiter | `python3 scripts/crosscheck/rtl-arbiter.py` | 0 | None | True | `logs/crosscheck_rtl_arbiter.log` |
| audit_stats_check | `python3 scripts/audit_stats.py --check` | 0 | None | True | `logs/audit_stats_check.log` |
| claims_check | `python3 scripts/claims.py check` | 0 | None | True | `logs/claims_check.log` |
| probe3_shim_equivalence_rerun | `python3 research/explorations/shim-equivalence/run.py --repo <repo> --out-dir <temp>/probe3_regression --tools-bin <tools>` | 0 | None | True | `logs/probe3_shim_equivalence_rerun.log` |

- Failures: `[]`.

## Reproducibility, determinism and invariants

- Method: deterministic formal run; outputs contain no timestamp or absolute path; fixed placeholder seed 0.
- Clean-checkout expectation: run included probe directory in a fresh checkout/export with only repository-tracked files plus this new directory; results.json, REPORT.md, README.md, manifest.json, cex/* and witnesses/* are byte-identical; logs/ and run.log are excluded.
- Excluded from byte-identical outputs: `['logs/', 'run.log', 'fifo_equiv_probe.log', 'report.log']`.
- Determinism: fixed placeholder seed 0; generated numeric counts come
  from `results.json`/`manifest.json`; no timestamps or absolute repo paths
  appear in deterministic outputs.
- Existing dirty files and frozen task artifacts are untouched; only this
  new exploration directory is added.

## Limitations

- Tested only the two listed configs (`Secure=0/1`, Depth=2, Width=8, Pass=0,
  OutputZeroIfEmpty=1, NeverClears=0); no parameter-wide proof.
- 2-state formal only; X/Z/4-state behavior is not modeled.
- SBY BMC/cover depth 8 and EQY sat depth 6 are bounded; SBY prove_plain
  induction attempts are inconclusive and not counted as pass; unbounded
  k-induction claim uses `sby_prove_dbg` verification-only observation copies
  and the stated occupancy/storage invariant.
- Upstream gold is parsed by `yosys-slang` `read_slang` because built-in
  Yosys 0.71 rejects upstream `prim_util_pkg` return and unpatched 2-D
  storage; these negative tool results are recorded.
- `prim_util_pkg` vbits check is a textual/numeric check for the used
  function, not a general package equivalence proof; unused upstream
  functions are dropped by the shim.
- Transform checks for `prim_count_pkg`, `prim_flop` rename-only, and
  `prim_count` representation are sabotage-checked text/local evidence;
  formal equivalence covers only the listed configs.
- prove_dbg observation ports and the occupancy invariant are verification-
  only proof transforms, not shipped RTL changes.
- No timing/glitch/metastability, synthesis/gate-level, physical/security,
  new vulnerability, or publication/artifact metadata claim.

