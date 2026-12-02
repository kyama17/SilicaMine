# G0 novelty check: `opentitan-fifo` — external permissive RTL (`prim_fifo_sync`) → `Protocol.SyncFifo`

- **Issue**: [#46](https://github.com/kyama17/SilicaMine/issues/46)
- **Stage-1 survey**: [issue comment 7360079059](https://github.com/kyama17/SilicaMine/issues/46#issuecomment-7360079059)
- **Date**: 2026-12-03
- **Task path**: `research/tasks/opentitan-fifo/`
- **Inputs**: `external/opentitan/` (new pin), `SilicaMine/Protocol/SyncFifo.lean`,
  `SilicaMine/Spec/RtlSyncFifo.lean`, `SilicaMine/Spec/YosysFifoParamLink.lean`,
  `scripts/yosys_to_lean.py`, `docs/external_rtl.md`

---

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (engineering / artifact, translation validation) |
| Duplicate? | **No external duplicate.** The local abstract target `proto_sync_fifo` is already mined and is an **input**, not the claim. |
| Proceed to Stage 3? | **Yes**, for the adapted 49-cell netlist at one instance, with the shim contract below. |
| Claim | The kernel-checked link from the **adapted** OpenTitan `prim_fifo_sync` netlist to `Protocol.SyncFifo` at `N = 1`, plus the transfer of five abstract theorems. |
| Why it is a contribution | Every existing RTL link in the repository targets **own RTL** (`rtl/*.sv`). This is the first link to a pinned, permissive, **external** OpenTitan block, through a documented compatibility shim, and the first statement of exactly how much of the external source the claim depends on. |
| What is not claimed | Byte-identical upstream compilation, `Pass = 1`, `Secure = 1`, symbolic depth/width, the first `under_rst` cycle, the raw `full_o`/`depth_o`/`err_o` outputs, synthesis or timing. |

The local map is deliberately conservative:

```text
python3 scripts/mine_map.py check "OpenTitan prim_fifo_sync external RTL link"
Verdict: SIMILAR_EXISTS (exit 12)      # reusable local targets, no exact task

python3 scripts/mine_map.py check "OpenTitan prim_fifo_sync external RTL link SyncFifo"
Verdict: ALREADY_MINED (exit 10)       # matches proto_sync_fifo
```

The `ALREADY_MINED` hit is `proto_sync_fifo` (`SilicaMine/Protocol/SyncFifo.lean`),
which is the **target** of the link.  The narrow query separates the reused
abstract model from the new external-RTL link.  The mathematical content of the
FIFO is zero new material; the contribution is the link, the pin, the shim and
the transfer.

**Kill criterion.** If the shim changed the *behaviour* of the block, or if the
emitter had to replace the storage/pointer cones by a hand-written model
instead of checking them against the netlist, the claim would collapse into
"our own model again" and this task should be killed.  Section 4.3 argues why the
present shim is representation-only at the claimed instance, and Section 8
states the residual risk.

---

## 2. Query log (2026-12-03)

| Query | Endpoint | Result |
| --- | --- | --- |
| `OpenTitan prim_fifo_sync external RTL link` | local `mine_map.py --external` | `SIMILAR_EXISTS` (exit 12): `proto_sync_fifo`, `spec_rtl_sync_fifo`, `spec_yosys_fifo_param`, `spec_rtl_skid`, `spec_yosys_arbiter`, … |
| `prim_fifo_sync Yosys Lean` | local `mine_map.py --external` | `SIMILAR_EXISTS` (exit 12) |
| `prim_fifo_sync language:Lean` | GitHub code search | **0** |
| `"prim_fifo_sync" language:Lean` | GitHub code search | **0** |
| `OpenTitan language:Lean refinement` | GitHub code search | **0** |
| `sync_fifo language:Lean yosys` | GitHub code search | **0** |
| `all:"prim_fifo_sync"` | arXiv API | **0** |
| `all:"OpenTitan" AND all:"formal verification"` | arXiv API | 3 hits, none a Lean/Coq link (Fuzzing Hardware Like Software; MARVEL; FVEval-adjacent Bayesian coverage) |
| `all:"RTL" AND all:"Lean 4"` | arXiv API | Rtl2lean `2607.16855`, QiMeng-TheoremV `2611.36857`, "AI with Authority" `2608.21356` |
| `all:"translation validation" AND all:"Lean"` | arXiv API | LLVM TV `2609.19583`, Axon `2605.01660`, quantum TV `2611.19618`, … |
| `all:"SystemVerilog" AND all:"refinement" AND all:"proof"` | arXiv API | CktFormalizer `2605.07782`, assertion generation `2604.23100` |
| `OpenTitan formal verification FIFO` | OpenAlex | 32 hits; FVEval `10.23919/date64628.2025.10992720`, OpenTitan secure element `10.1145/3690823` |
| `prim_fifo_sync verification` | OpenAlex | 2 hits, DVBench `10.48550/arxiv.2611.25066` and coverage triage `10.48550/arxiv.2611.26815`; no Lean link |
| `RTL to Lean translation validation` | OpenAlex | Rtl2lean `10.48550/arxiv.2607.16855` first; rest are TV/abstraction, not an external-block link |
| `external RTL refinement theorem prover` | OpenAlex | predicate abstraction 2005/2008; QiMeng-TheoremV `10.48550/arxiv.2611.36857` |

Reproduced local experiments (all under `/tmp/opencode`, no repo build):

```text
/tmp/opencode/oss/oss-cad-suite/bin/yosys -V
Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)

external/opentitan/build.sh
reproduced .../prim_fifo_d2_w8.json
  sha256 7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6
```

The build script fetches the pinned files, applies the patch, and reproduces
the checked-in JSON **byte for byte**.  Section 5 records the 49-cell census.

---

## 3. Prior art and the remaining gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| **Rtl2lean** (2026, `10.48550/arxiv.2607.16855`) | SystemVerilog → Lean execution model, hierarchical theorem generation, lemma reuse; includes a `sync_fifo` case study | The theorems are about the **generated model**.  No abstraction map into an independently proved abstract FIFO, no external OpenTitan block, no shim contract. |
| **CircuitProver** (2026, `10.48550/arxiv.2607.27259`) | Agentic Lean 4 circuit proofs and a reusable library | Circuit-level correctness; no RTL → `fifoCircuit 1` refinement link. |
| **QiMeng-TheoremV** (2026, `10.48550/arxiv.2611.36857`) | Agentic theorem proving over large-scale RTL | Property proving, not a kernel equality to an independent list-based model. |
| **Lutsig** (CPP 2021, `10.1145/3437992.3439916`) | Coq-verified Verilog compiler for a fixed-width fragment | Compiler semantics; no Yosys JSON, no external OpenTitan source, no independent abstract FIFO. |
| **K-CIRCT** (FAC 2026, `10.1145/3849806`) | Layered executable semantics for CIRCT | IR-level semantics; sizes are concrete after elaboration; no ITP link to an abstract queue. |
| **FVEval** (DATE 2025, `10.23919/date64628.2025.10992720`) | LLM benchmark for formal hardware verification | Evaluation of provers, not a refinement artefact. |
| **OpenTitan DV / FPV** | Assertions and model checking of `prim_fifo_sync` in the upstream repository | Same-design assertion/property checking; no Lean/Coq model, no independent abstract FIFO, no kernel link. |
| **Sparkle** `SyncFIFO.lean` / `QueueProps.lean` | Design-side FIFO and queue safety lemmas | Design model, not Yosys JSON; no external RTL; no link to `fifoCircuit`. |
| **Local** `proto_sync_fifo`, `spec_rtl_sync_fifo`, `spec_yosys_fifo_param` | The abstract FIFO, the hand-written RTL link, and the own-`sync_fifo` Yosys link | These are the template and the target.  The external block and the shim are new. |
| **Local** `spec_rtl_skid`, `spec_yosys_arbiter`, `spec_fifo_depth_harness` | Three other link shapes (skid, arbiter, sampled depth) | All own RTL or own generated RTL; none pins an external OpenTitan source. |

**The remaining gap, stated precisely.**  Nobody in the checked sources combines
(i) a **pinned external** permissive RTL block (OpenTitan, a commit and a file
closure with blob/SHA-256 provenance), (ii) a **documented, minimal
compatibility shim** (a representation change and a `vbits` stub, both checked
in), (iii) a Yosys **0.71** image with an exact JSON pin, (iv) a kernel-checked
equality to the **independently proved** `Protocol.SyncFifo` at `N = 1`, and
(v) the transfer of the abstract interface theorems to the external netlist.
The contribution is the *certainty and the boundary* of that link, not a new
FIFO theorem.

---

## 4. Source pin

### 4.1 Commit

| | |
| --- | --- |
| Repository | [`lowRISC/opentitan`](https://github.com/lowRISC/opentitan) |
| Pin | **commit** `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` |
| Date | 2025-05-19T21:03:51Z |
| Subject | *Add a NeverClears parameter to prim_fifo_sync(\_cnt)* |
| License | **Apache-2.0** (`external/opentitan/LICENSE`, SHA-256 `cfc7749b…`) |
| Manifest | `external/opentitan/sources.json` (per-file git blob + SHA-256 + bytes) |

**Why a commit, not `master` or a release tag.**  `master` is a moving branch
and is not a pin.  The last production tag, `Earlgrey-PROD-M6` (2024-10-17),
predates `NeverClears`; its `prim_fifo_sync_cnt.sv` is a different file and,
with the same shim, flattens to **53** cells rather than the 49-cell image that
Stage 1 found.  The pinned commit is the first commit with `NeverClears` and is
the exact source of the 49-cell image.  It is immutable; the manifest records
the git blob of every file, so a later `master` cannot silently change the
claim.

The repository is **not** vendored as a submodule: OpenTitan is large, and the
policy in `external/README.md` is to keep only what the link needs.  The
checked-in artefacts are the manifest, the license, the patch, the shim and the
reference JSON; `fetch.sh` materialises the upstream closure and verifies every
SHA-256, and `build.sh` reproduces the image from it.

### 4.2 Files

| Upstream path | Role | Modified? |
| --- | --- | --- |
| `hw/ip/prim/rtl/prim_fifo_sync.sv` | top module | **patched** |
| `hw/ip/prim/rtl/prim_fifo_sync_cnt.sv` | pointer/count submodule | no |
| `hw/ip/prim/rtl/prim_util_pkg.sv` | `vbits` | **replaced** by the shim |
| `hw/ip/prim/rtl/prim_assert.sv` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_dummy_macros.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_sec_cm.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_standard_macros.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_yosys_macros.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_fifo_assert.svh` | FIFO assertions | no |
| `hw/ip/prim/rtl/prim_flop_macros.sv` | macros | no |

`prim_flop.sv` and `prim_count.sv` are not fetched: they are only reached when
`Secure = 1`, which is out of scope.

### 4.3 The exact shim

The shim is checked in and applied at build time; the upstream files stay
unmodified on disk.

1. **`prim_util_pkg` stub** (`external/opentitan/shim/prim_util_pkg.sv`).
   Upstream uses `return (value == 1) ? 1 : $clog2(value);` inside an automatic
   function.  Yosys 0.71 refuses the `return` (`unexpected '?'`).  The stub
   provides only `vbits`, in assignment form:
   `vbits = (value == 1) ? 1 : $clog2(value);`.  At `Depth = 2` the two calls
   are `vbits(2) = 1` and `vbits(3) = 2`; no other function of the package is
   used by the closure.
2. **Storage flattening** (`external/opentitan/patches/prim_fifo_sync.patch`).
   Upstream declares `logic [Depth-1:0][Width-1:0] storage;` and indexes it as
   `storage[ptr]`.  Yosys 0.71 fails with *Failed to detect width of signal
   access* on the packed 2-D array.  The patch changes the declaration to
   `logic [Depth*Width-1:0] storage;` and the two accesses to
   `storage[ptr*Width +: Width]`.  At `Depth = 2`, `Width = 8` the addresses
   are 0 and 8, i.e. the same two 8-bit words; the change is a representation
   change, not a behavioural one.
3. **No other source change**: `prim_fifo_sync_cnt.sv`, the assertion includes
   and the macros are byte-identical to the pinned commit.
4. **`clr_i` is tied 0** in the Lean step; `rst_ni` is a separate argument;
   `under_rst` is a real state bit and is kept.
5. **`Secure = 0`** means `prim_count` / `prim_flop` are not elaborated;
   `err_o` is the constant 0.
6. **`NeverClears = 0`** keeps the `clr_i` path; at this commit the parameter
   only affects the secure `prim_count` configuration and an assertion.

The shim is exactly these six items, and the contract repeats them as numbered
non-claims.  The claim is about the **adapted** netlist, not upstream
byte-identical.

---

## 5. Yosys pin and reproduction

| | |
| --- | --- |
| Distribution | `oss-cad-suite` **2026-12-01** |
| URL | `https://github.com/YosysHQ/oss-cad-suite-build/releases/download/2026-12-01/oss-cad-suite-linux-x64-20261201.tgz` |
| Tarball SHA-256 | `0c8a46ef2026f4672916534f2c417c55eb378988ad5961bb01b9c09ff7c1bb93` |
| Binary | `<oss-cad-suite>/bin/yosys` |
| Version | `Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)` |
| Local paths | `/tmp/opencode/oss/oss-cad-suite/bin/yosys` (0.71) and `/tmp/opencode/yosys/bin/yosys` (0.33); environment paths, not repo dependencies |

The **old** JSONs stay on Yosys **0.33** (`git sha1 2584903a060`); regenerating
them with 0.71 would change their SHA-256 (the arbiter netlist even changes
from 66 to 73 cells).  This task adds a separate image with its own pin and
`--check`; the two toolchains coexist.

The exact pipeline (see `external/opentitan/build.sh`):

```text
read_verilog -sv -I upstream -I shim \
  shim/prim_util_pkg.sv upstream/prim_fifo_sync_cnt.sv prim_fifo_sync.sv
chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
  -set Secure 0 -set NeverClears 0 prim_fifo_sync
hierarchy -top prim_fifo_sync
proc; opt_clean
flatten; delete t:$scopeinfo; opt_clean
write_json research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json
```

The relative layout is part of the pin: the patched top file is at the working
directory root, the remaining RTL is flat under `upstream/`, and the shim is
under `shim/`, because Yosys records those names in each cell's `src`
attribute.  `build.sh` reproduces the checked-in JSON **byte for byte**
(SHA-256 `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`).

The single flattened module has **49 cells**:

| `$add` | `$adff` | `$and` | `$dff` | `$eq` | `$mul` | `$mux` | `$neg` | `$not` | `$or` | `$shift` | `$shiftx` | `$sub` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 5 | 3 | 7 | 1 | 3 | 2 | 11 | 2 | 9 | 1 | 2 | 1 | 2 |

State: three `$adff` (`wptr_wrap_cnt_q` 2 bits, `rptr_wrap_cnt_q` 2 bits,
`under_rst` 1 bit) and one 16-bit `$dff` (`storage`, i.e. two 8-bit words).
Ports: `clk_i`, `rst_ni`, `clr_i`, `wvalid_i`, `wready_o`, `wdata_i[8]`,
`rvalid_o`, `rready_i`, `rdata_o[8]`, `full_o`, `depth_o[2]`, `err_o`.
The `full_o`, `depth_o` and `err_o` outputs are not part of the claimed
`FifoOutput` interface; `inReady`/`outValid`/`outData` are.

Unflattened, the top has 49 cells plus one `prim_fifo_sync_cnt` submodule;
`flatten` removes the hierarchy, and `delete t:$scopeinfo` removes the generate
scope marker.  The JSON is a single module.

---

## 6. Frozen claim

### 6.1 State and decode

```lean
structure GState where
  wptr : BitVec 2        -- wptr_wrap_cnt_q, the 2-bit wrap pointer
  rptr : BitVec 2        -- rptr_wrap_cnt_q
  underRst : Bool        -- under_rst, 1 for one cycle after reset
  mem : Fin 2 → BitVec 8 -- storage split into two 8-bit words

def toRtl (s : GState) : RtlFifoState (BitVec 8) 1 where
  head := s.rptr.toNat % 2
  tail := s.wptr.toNat % 2
  count := if s.wptr = s.rptr then 0
           else if s.wptr = s.rptr + 2 then 2
           else 1
  mem := s.mem
```

For `Depth = 2` the wrap pointers are counters modulo 4; the physical index is
the low bit.  `full` is `wptr = rptr + 2`, `empty` is `wptr = rptr`.  The
`count` decode is the if-chain above; on the reachable pointer pairs it is
0, 1 or 2.

### 6.2 Headline

```lean
theorem primFifo_one_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i
```

The issue text's `toRtl (gStep s i) = fifoStep 1 (toRtl s) i` is not
well-typed: `fifoStep` acts on `List`, while `toRtl` returns an
`RtlFifoState`.  The frozen headline is the **state equality** above; the
abstract corollary is

```lean
theorem primFifo_abs_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    rtlFifoAbs 1 (toRtl (gStep s true i)) =
      fifoStep 1 (rtlFifoAbs 1 (toRtl s)) i
```

### 6.3 The invariant is needed

```lean
def primFifoInv (s : GState) : Prop :=
  s.underRst = false ∧
  (s.wptr = s.rptr ∨ s.wptr = s.rptr + 1 ∨ s.wptr = s.rptr + 2)
```

Two concrete reasons, both outside the RTL's reachable set:

1. **`underRst = true`.**  The netlist gates `wready_o` and `rvalid_o` with
   `~under_rst`, so it performs no handshake in the first cycle after reset;
   `fifoStep` has no such flag and would push/pop.  Witness:
   `s = {wptr := 0, rptr := 0, underRst := true, mem := 0}`,
   `i = {inValid := true, inData := 0, outReady := false}`; the netlist state
   stays empty, the abstract queue becomes `[0]`.
2. **`wptr = rptr + 3 (mod 4)`.**  This pointer pair is unreachable (it would
   mean a negative occupancy) but is representable in 2 bits.  Witness:
   `s = {wptr := 3, rptr := 0, underRst := false, mem := 0}`; a push moves
   `wptr` to 0, so the decoded count becomes 0 while `fifoStep` from count 1
   becomes 2.  The equality fails.

`primFifoInv` implies `rtlFifoInv 1 (toRtl s)` (the four-clause invariant of
`Spec/RtlSyncFifo`), and it is preserved by every reset-deasserted step.

### 6.4 Reset, warm-up, init, output, trace

```lean
theorem primFifo_reset (s : GState) (i : FifoInput (BitVec 8)) :
    gStep s false i = { wptr := 0, rptr := 0, underRst := true, mem := s.mem }

theorem primFifo_warmup (s : GState) (i : FifoInput (BitVec 8)) :
    gStep { wptr := 0, rptr := 0, underRst := true, mem := s.mem } true i =
      { wptr := 0, rptr := 0, underRst := false, mem := s.mem }

theorem primFifo_init :
    toRtl gPost = rtlFifoInit (α := BitVec 8) 1
```

`gPost = {wptr := 0, rptr := 0, underRst := false, mem := 0}` is the state
after one reset-deasserted clock.  The raw ARST state has `underRst = true` and
is **not** the abstract init; the trajectory `gRun` starts at `gPost`, so the
first `under_rst` cycle is covered by `primFifo_warmup`, not by the trace
theorem.  This is a documented convention, not a netlist fact about the memory
(the memory has no reset and is held).

```lean
theorem primFifo_out (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    gOut s = rtlFifoOut 1 (toRtl s) i

theorem primFifo_run (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    toRtl (gRun inp t) = rtlFifoRun 1 inp t

theorem primFifo_trace (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec 8)).run inp t
```

### 6.5 Which abstract theorems transfer

`Protocol/SyncFifo.lean` has 12 theorem declarations.  **Five** content
theorems transfer as corollaries, plus two definition-level step-list
correspondences:

| Abstract | Generated | Content |
| --- | --- | --- |
| `fifo_inv_holds` | `primFifo_inv` | occupancy never exceeds 2 |
| `fifo_output_stable` | `primFifo_output_stable` | AXI backpressure stability |
| `fifo_data_integrity` | `primFifo_data_integrity` | no loss, duplication or reordering |
| `fifo_bounded_occupancy` | `primFifo_bounded_occupancy` | explicit `length ≤ 2` |
| `fifo_step_queue_eq` | `primFifo_step_queue_eq` | single-cycle conservation |
| `fifoInStep` | `primFifo_inStep_eq` | accepted beat |
| `fifoOutStep` | `primFifo_outStep_eq` | emitted beat |

Not claimed (auxiliary or definitional): `fifoCircuit_next`,
`fifoStep_length_le`, `fifo_inv_init`, `fifo_inv_step`, `fifo_reset_safe`,
`fifoStep_output_stable`, `fifo_outValid_iff`.

### 6.6 Non-claims

1. The claim is about the **adapted** netlist (checked-in patch +
   `prim_util_pkg` shim), not a byte-identical upstream compile.
2. `Pass = 1`, `Secure = 1`, `NeverClears = 1`, `clr_i = 1`, symbolic `Depth`,
   symbolic `Width`, the first `under_rst` cycle, and the raw
   `full_o`/`depth_o`/`err_o` outputs are out of scope.
3. Yosys 0.71+164 and its JSON serialisation are part of the trusted base; the
   kernel proves the **image** of the checked-in JSON, not the translator.
4. The emitter's recognition rules are trusted; the kernel does not verify the
   emitter or the patch.
5. Manual/automatic split: the source pin, patch, shim and emitter laws are
   authored/checked by hand; fetch, build, emission and the Lean proof are
   scripted and kernel-checked.  No synthesis, timing, X/Z or SystemVerilog
   conformance claim.
6. `OutputZeroIfEmpty = 1` is pinned in the netlist but is **not observable**
   through `FifoOutput` when empty (`outData` is `none`); no theorem
   distinguishes it from `OutputZeroIfEmpty = 0`.  The emitter refuses a JSON
   with 0, but this is a tool-level check, not a theorem.
7. The memory init is the zero convention of `init`/`gPost`; the netlist holds
   the memory on reset and does not reset it.
8. Only `Depth = 2`, `Width = 8`, `Pass = 0`, `Secure = 0`, `NeverClears = 0`
   is claimed.  Other parameters are different netlists.
9. No claim about `prim_fifo_sync_cnt` internals beyond the emitted 49-cell
   netlist, and no claim about the assertion macros.
10. The abstract FIFO theorems are not new; the contribution is the
    external-RTL link, the documented shim and the transfer.

---

## 7. Feasibility

### 7.1 Lean probe (outside the repo, `/tmp/opencode/prim_probe.lean`)

The probe defines the generated `GState`/`step`/`out`/`init` exactly as the
emitter will, then proves `primFifo_one_step`, `primFifo_abs_step`,
`primFifo_reset`, `primFifo_warmup`, `primFifo_init`, `primFifo_out`,
`primFifo_run`, `primFifo_trace` and the five transfers.  It compiles with
`lake env lean` on Lean 4 v4.36 + Mathlib.

- The step proof is `fin_cases` on 4 × 4 pointer pairs, `cases` on the two
  input bits, and `simp`; the invalid pointer pair is discharged by
  `primFifoInv`, and the payload stays symbolic (`i.inData` is the same leaf on
  both sides).  The memory fields close by `Function.update` congruence on
  `Fin 2`.  No `decide`, `bv_decide`, `native_decide`, `BitVec.ext` or
  `funext` is used.
- Axioms of the headline and the trace: `[propext, Classical.choice,
  Quot.sound]` — inside the whitelist.
- The proof is small: the probe is ~200 lines including definitions; the real
  link is expected to be ~250–350 lines with docstrings.

The probe is evidence that the frozen definitions are sufficient; it is **not**
the Stage-3 proof and it is not a proof of the SV↔Lean transcription.

### 7.2 The `decide` estimate

The full `GState` is 5 control bits (2 + 2 pointers + 1 `underRst`) and 16
memory bits (2 entries × 8 bits), i.e. **2^21 = 2,097,152 states**.  A `decide`
over all states and all 10 input bits (`inValid`, `outReady`, `inData[8]`)
would be 2^31 ≈ 2.1×10^9 cases.  Even at the measured `fifo-depth-harness`
rate (2,048 states in 27.5 s), 2^21 states for one input is ≈ 7.8 h, and the
full table is far beyond the budget.  **`decide` does not close, and it does
not need to:** the theorem is false on the invalid pointer pairs, so a total
decision procedure cannot be the proof.  The plan is an **invariant-relative
control table**: 12 reachable pointer pairs × 4 input bit pairs = 48 cases,
with `mem` and `inData` symbolic.  The probe closes this table with
`fin_cases`/`simp`; no finite enumeration of the 16 memory bits is needed.

### 7.3 Emitter extension

`scripts/yosys_to_lean.py --prim-fifo-d2` is a new mode.  It must read the
49-cell JSON and emit the structured `GState`/`step`/`out`/`init` above.  The
existing `DepthImage` mode already does the analogous fold for `sync_fifo`
(L8–L12): it evaluates the memory write cone under `push` and each tail value
and refuses a non-canonical cone.  The new mode reuses that idea with two
changes:

- the storage is a **single 16-bit `$dff`**, not two 8-bit `$dff` words; the
  emitter splits the word into `mem 0`/`mem 1` and checks the write cone under
  `wptr % 2 = 0` and `1`;
- the write/read address is `ptr * 8` via `$mul`/`$shift`/`$shiftx`, not a
  one-hot `$pmux`; the emitter evaluates the address/data cone with the 1-bit
  pointer fixed, so the `$mul`/`$shift`/`$neg`/`$or`/`$and` cells reduce to a
  constant mask.  If any cone does not match P5/P6, the emitter exits 2 with
  no output.

This is the main Stage-3 risk and the reason for the 240-minute budget.  The
JSON is regular (`$mul` by 8, `$shiftx` read, a single 16-bit `$dff`), so the
fold is expected to be a small, local extension, not a new generic bit-level
backend.

### 7.4 Vacuity and mutants

Two concrete states are required by the audit: empty and full.  The frozen
witnesses are:

- **empty**: `wptr = 0`, `rptr = 0`, `underRst = false`, `mem 0 = 0x00`,
  `mem 1 = 0x00`; `primFifoInv` holds, `outValid = false`, `inReady = true`;
- **full**: `wptr = 2`, `rptr = 0`, `underRst = false`, `mem 0 = 0xAA`,
  `mem 1 = 0x55`; `primFifoInv` holds, `outValid = true`,
  `outData = some 0xAA`, `inReady = false`.

A non-trivial step (full-state push+pop) and a wrapping state
(`wptr = 0`, `rptr = 3`) are added so the theorem is not vacuous.

Three mutants, each observable through the claimed interface:

1. **`mut_pass`**: the `Pass = 1` pass-through output
   (`outValid = (!empty || inValid) && !underRst`, `outData = some inData` when
   empty and `inValid`).  Killed by `primFifo_out` at the empty state with
   `inValid = true` (the `step` is unchanged, so `primFifo_abs_step` alone would
   not see it).
2. **`mut_full`**: `full` decoded as `wptr == rptr` instead of
   `wptr == rptr + 2`.  Killed by `primFifo_one_step`/`primFifo_out` at the
   empty state (the mutant says `inReady = false`, the abstract says `true`).
3. **`mut_wrap`**: the write pointer does not advance on push.  Killed by
   `primFifo_one_step` at the empty state with `inValid = true`.

**`OutputZeroIfEmpty` is deliberately not a mutant.**  The parameter changes
`rdata_o` when the FIFO is empty, but `FifoOutput.outData` is `none` whenever
`outValid = false`; the difference is unobservable in the claimed interface.
A flipped-`OutputZeroIfEmpty` file would survive, and counting it as a killed
mutant would be dishonest.  The emitter still refuses a JSON whose empty read
is not the constant 0 (P6), so the pinned parameter is checked at build time,
not by the theorem.  This is a scope finding, not a weakness of the link.

### 7.5 Cross-check

`scripts/crosscheck/opentitan-fifo.py` re-implements the 12 reachable pointer
pairs and the 2×8 memory as Python lists, enumerates the four input bit pairs,
and compares the netlist pointer/storage update with `fifoStep 1` on the
decoded queue.  It also checks the empty/full/wrapping vacuity states and the
two invariant counterexamples.  It imports no Lean and uses exact `int`
arithmetic.  The kernel proof is the gate; the cross-check guards the decode
and the queue semantics.

---

## 8. Risks and kill criteria

| Risk | Why it matters | Mitigation / kill |
| --- | --- | --- |
| The emitter cannot fold the `$mul`/`$shiftx` storage cones | The model would have to keep a raw 16-bit `storage` field and the link would need a much harder bit-vector proof | The cones are a single 16-bit `$dff`, `mul` by 8, `shiftx` by 0/8 and a mask write.  If the fold cannot be checked by P5/P6 in the budget, stop and report; do not hand-write the storage model. |
| The shim changes behaviour | The claim would be about our own model | The stub is the same `vbits` branch; the storage flattening is a bijection at every `(Depth, Width)`.  The 49-cell image is Yosys's elaboration of the adapted source, not a hand model.  If a behavioural change is found, kill. |
| The 49-cell image cannot be reproduced | The JSON pin is the claim | `build.sh` reproduces the checked-in JSON byte for byte, including the relative layout and `src` attributes.  A mismatch is a hard failure. |
| `underRst`/pointer invariant makes the theorem vacuous | A vacuous link is not evidence | The vacuity witnesses are non-trivial (empty, full, push+pop, wrap) and the invariant is reachable (12/32 control states); the probe's `primFifoInv_post` and `primFifoInv_step` show it is preserved. |
| The link is only a re-instantiation of `Spec/RtlSyncFifo` | The mathematical content is zero | True; the contract says so.  The contribution is the external source pin, the shim contract and the transfer, not new FIFO theorems. |
| `OutputZeroIfEmpty` is unobservable | A suggested mutant would survive | Documented in §6.6 and §7.4; the mutant set uses three observable bugs instead. |

**Verdict: proceed to Stage 3.**  The claim is a REFORMALIZATION with a
well-defined trusted base; the external block is pinned by commit and SHA-256,
the shim is minimal and checked in, the JSON is reproducible, and the Lean
probe closes the frozen headline with the standard axiom footprint.  The task
should be re-scoped only if the emitter fold of §7.3 fails.

---

## 9. Verdict table

| Question | Answer |
| --- | --- |
| Is the abstract FIFO new? | No; `proto_sync_fifo` is already mined and is the target. |
| Is the external-RTL link new? | Yes in the checked sources: GitHub code search for `prim_fifo_sync` in Lean/Coq is 0; no OpenTitan→Lean refinement link was found. |
| Is the source pinned? | Commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, 10 files, per-file blobs and SHA-256 in `sources.json`. |
| Is the tool pinned? | Yosys `0.71+164` (oss-cad-suite `2026-12-01`); the old 0.33 JSONs are untouched. |
| Is the shim honest? | Yes: two representation changes (`vbits` assignment form, flat storage) + `clr_i = 0`, all numbered in the contract. |
| Is the claim byte-identical upstream? | **No**, and the contract says so. |
| Is `decide` enough? | No: 2^21 states × 2^10 inputs; the proof is a 48-case invariant-relative table with symbolic memory. |
| Stage 3? | **Yes**, `task_id = opentitan-fifo`. |
