# G0 novelty check: `rtl-cost` — cost-indexed property transfer over the RTL link

- **Task id**: `rtl-cost` (issue [#9](https://github.com/kyama17/SilicaMine/issues/9))
- **Date**: 2026-11-29
- **Source**: issue #9 "[theme] RTL からのコストモデル抽出と WCET 証明", re-scoped by the
  [Stage-1 comment](https://github.com/kyama17/SilicaMine/issues/9#issuecomment-7251056595)
- **Model base**: `SilicaMine/Protocol/Axi4Lite.lean`
  (SHA-256 `f748d62683524031ab36dee268ac02dab4539aefebfaf118b860016b5a08ed8c`),
  transcribed from `rtl/axi4_lite_slave.sv`
  (SHA-256 `8b0f4b7d4c9b2ed5929bd3d0daa45f928ac7664ed2edda365b3d1e5a373e2c58`)
- **Relation base**: `SilicaMine/Core/LatencyRefinement.lean` (`StreamSpec`, `LatencyRefines`)
- **RTL pilot (used as machinery, not as the claim)**: `SilicaMine/Spec/RtlSkid.lean`

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (engineering / API contract); not `verified-novel-candidate` |
| Duplicate? | **No direct hit**: no machine-checked RTL→cost→WCET path was found (§3) |
| Mathematical novelty | **None claimed.** The impossible half is the formal counterpart of a folklore latency-insensitive-design fact (stallable/variable-latency channels are not related by a fixed-latency equivalence); the positive half is the existing liveness statement sharpened to an *exact* cost. |
| Artifact / API novelty | (i) a **machine-checked proof that the existing constant-shift relation cannot state the AXI4-Lite write cost at all** — `axi_write_no_const_latency`: for **every** shift `l` and every `ε < 1` the relation fails; (ii) the deadline-indexed relation `CostRefines` (event index + `∃ k ≤ D`) with an embedding lemma showing it subsumes the shift form, and an instance on the RTL-corresponded slave; (iii) the **exact** completion cost `1 + skew` (`axi_write_cost_eq`), hence a certified `WCET = 2` that is a theorem about the transition, with the skew-1 witness showing `D = 1` is not a bound |
| Proceed to Stage 3? | **Yes**, with the non-claims of §7 and the kill criterion of §8 |
| `mine_map.py check` | `SIMILAR_EXISTS` (exit 12) but the only related target is the repository's own `core_circuit`; no external duplicate |

The Stage-1 finding was that the obvious formulation of issue #9 collapses: the
skid pilot's link is *same-index* (`rtlSkid_trace`), so a cost `fun _ _ => 1`
makes the transfer a corollary, and a per-cycle `fsm_cycles` is step counting of
a hand-written FSM.  This G0 records which candidates were rejected for exactly
that reason (§4) and freezes the one that survives: a **cost-indexed transfer
whose cost is data-dependent and whose necessity is proved**, on the AXI4-Lite
write channel.

## 2. Query log (2026-11-29)

| # | Source | Query | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check --external` | `RTL cost model extraction WCET machine-checked` | `SIMILAR_EXISTS` (exit 12); the only related target is `core_circuit` (our own `SeqCircuit`) — no external duplicate, no MINE lock |
| 2 | arXiv API | `abs:"cost refinement" AND abs:hardware` | **0** hits |
| 3 | arXiv API | `id_list=2607.16855` (Rtl2lean) | abstract contains `cost` 0, `latency` 0, `cycle count` 0, `timing` 0, `throughput` 0 — RTL→Lean **functional** translation only |
| 4 | arXiv API | `id_list=2607.27259` (CircuitProver) | same counts all **0** — circuit proof library, no cost |
| 5 | arXiv API | `id_list=2607.23715` (ARCH HDL) | `timing` 1 (physical frequency), no cycle/cost notion |
| 6 | arXiv API | `all:"latency-insensitive"` | 12 hits; closest `2102.06326` (model checking of invalid consumption / deadlock) — qualitative, no cost bound |
| 7 | Crossref | `10.23919/date69613.2026.11539546` | resolves: DATE 2026, SpecHLS timing-model extraction ("faithful by construction") — no proof assistant |
| 8 | Crossref / DOI | `10.22028/d291-26417` (Schlickling 2012) | "Resource not found" at Crossref (Saarland repository DOI, not registered there); it is still the closest prior art: **sound timing-model derivation from HDL by abstract interpretation**, but not a refinement against an independent abstract model and no composition rule |
| 9 | GitHub code search | `CostRefines language:Lean`, `costRefines language:Lean` | **0** hits (relation not present in any public Lean code) |
| 10 | GitHub code search | `LatencyRefines` | **0** hits (also for `repo:kyama17/SilicaMine LatencyRefines`; indexing of this young repository lags, so this row is *not* evidence of absence) |
| 11 | GitHub code search | `repo:Verilean/sparkle cost` | 121 textual hits; Stage-1 inspection of the theorem lists found no cost/latency theorem (Sparkle proves safety: occupancy, rollback, index isolation) |
| 12 | GitHub code search | further queries | **rate-limited (HTTP 403)** after row 11; recorded rather than retried |
| 13 | OpenAlex | `RTL cost model WCET formal verification`, `hardware WCET refinement proof` | **API budget exhausted** for this IP (`$0 remaining`, resets midnight UTC); OpenAlex is therefore unverified in this G0 and the Stage-1 readings stand |

The one negative result that matters is row 2/3/4: the Lean 4 RTL papers that
make RTL→Lean cheap **do not mention cost, latency, cycles or timing at all**.

## 3. Prior art and the exact gap

| Work | id | What it establishes | What is still missing for #9 |
| --- | --- | --- | --- |
| Rtl2lean | arXiv 2607.16855 | SystemVerilog→Lean 4, 403 theorems, four layers (combinational / sequential / one-cycle / invariant) | no cost index anywhere in the abstract; no quantitative refinement |
| CircuitProver | arXiv 2607.27259 | parametric circuit proofs + lemma reuse, 63 benchmarks | functional specifications only |
| Sparkle | `Verilean/sparkle` | Lean 4 HDL, SV parser, Verilog generation, safety proofs | design-side; no cost field, no timing theorem |
| ARCH HDL | arXiv 2607.23715 | one IR → SV / SMT / Lean, printer agreement via Yosys miter | numerical correctness; time appears only as a physical frequency |
| K-CIRCT | `10.1145/3849806` | layered, composable formal semantics for `hw/comb/seq/sv` | IR semantics; no cost index |
| Schlickling | `10.22028/d291-26417` (2012) | **derives a sound timing model from HDL** by abstract interpretation, proves the analysis sound | derivation is into an analysis, not a refinement of an independent abstract model; no composition rule, no proof assistant artefact |
| DATE 2026 (SpecHLS) | `10.23919/date69613.2026.11539546` | automatic WCET timing-model extraction from HLS IR, "faithful by construction", 0.48 % error | no proof; IR start point; no transfer of an abstract specification |
| ECRTS 2026 | `10.4230/lipics.ecrts.2026.14` | abstract interpretation WCET for HLS-generated processors | analysis, not refinement |
| CoqDRAM | `10.70675/5a9cee0b…`, `10.1007/s11241-023-09411-3` | Coq timing specification of a DRAM device + controller | specification→circuit verification, not RTL→cost extraction |
| Kami / Kôika | `10.1145/3110268`, `10.1145/3385412.3385965` | Coq functional refinement of HDL | no cost column |
| WCET in provers | `10.4230/OASIcs.WCET.2014.11`, `10.1007/978-3-642-54108-7_15`, `10.1145/3486169` | machine-checked cost models + loop bounds | software; not connected to hardware transitions |
| LID (Carloni et al.) | `10.1007/3-540-48683-6_13` | latency-insensitive equivalence: stalling preserves *values*, not latency | the folklore reason why a fixed shift fails; no quantitative cost contract |

**Exact gap.** The literature can (a) translate RTL into a proof assistant and
prove functional properties, and (b) derive/measure timing models from HDL or
HLS IR without a machine-checked link to an abstract specification.  It does not
contain a **machine-checked cost/deadline contract carried across an
RTL-corresponded transition system, nor a proof that the obvious constant-shift
relation is insufficient for such a contract**.  That second, negative half is
what makes the claim more than "we also wrote a cost function": without it, the
extension could be dismissed as taste.

## 4. Candidates that were evaluated and rejected

This is the core of the Stage-2 decision, so it is recorded explicitly.

| Candidate | Why it was rejected |
| --- | --- |
| `fsm_cycles` (issue's own first lemma: 3-state FSM, cycles = path length) | **Killed by the issue's own criterion**: one RTL cycle = one abstract step, so the transfer is `rfl`-shaped. |
| Skid buffer, cost `fun _ _ => 1` | `rtlSkid_trace` (`SilicaMine/Spec/RtlSkid.lean:112`) is **same-index**: `abs (run t) = run t`, so any per-cycle cost of 1 transfers by rewriting. No cost content. |
| Skid buffer, drain/throughput under backpressure (`2P − 1` for a 2-slot buffer under "one ready per `P` cycles") | True and provable, but it is `depth·P − 1`, i.e. **the same inequality as `cdc_delay_bound` of task `cdc-latency` (#7)** on a simpler module: a duplicate of our own result. Deliberately excluded from this contract. |
| ONFI: replace `OnfiProfile.cyclePerByte` (`SilicaMine/Spec/OnfiTiming.lean:104`) by an RTL theorem | **Impossible with the current repo**: there is no NAND-controller RTL under `rtl/`, so `read_poll_wcet` (`:233`) would still rest on the handwritten `cyclePerByte`. A `❌` on the original issue's goal, recorded as a non-claim. |
| AXI4-Lite "B is eventually asserted" | Already present: `axi_slave_b_liveness` (`SilicaMine/Protocol/Axi4Lite.lean:466`) proves B at `t+1` **once `writeAvailable` holds**. As a cost statement it is trivial (`D = 1`) and it does not price the AW/W skew. |
| **AXI4-Lite write completion priced from the AW issue** | **Survives** (§5): the cost is `1 + skew`, data-dependent, sharp, and the constant-shift relation provably cannot express it. |

## 5. The surviving claim

Let `C` be `axi4LiteSlaveCircuit AddrW DataW`, whose register updates are a
direct transcription of `rtl/axi4_lite_slave.sv`
(`s_awready = ~awpend_q & ~bvalid_q`, `s_wready = ~wpend_q & ~bvalid_q`,
`write_commit = write_avail & ~bvalid_q`, `bvalid_q <= 1` on commit and cleared
on `bvalid_q & s_bready`).  Let `bObs` be the pointwise response observation
`o ↦ if o.b.valid then 1 else 0`, and let `axiWriteSpec` be the cycle-local
request specification "the response is due in the cycle in which AW **and** W
are offered".

1. **Exact cost (`axi_write_cost_eq`).**  For every `u c`, on the stream that
   offers AW only at cycle `u`, W only at cycle `u + c`, with `bready` high and
   no reads, the B-valid bit of the trajectory is true in **exactly one** cycle,
   `u + c + 1`.  Hence the transaction issued at `u` costs `1 + c` cycles.
   Quantifiers: `∀ AddrW DataW (a d) u c j`.
2. **Sharp WCET (`axi_write_wcet`).**  If the W beat is at most `S` cycles late,
   the response is observed with cost `k ≤ S + 1`; at `c = S` the response is not
   observed one cycle earlier (`axi_write_cost_two_attained` for `S = 1`).  For
   the AXI4-Lite obligation "W within one cycle of AW" this is `WCET = 2`.
3. **Impossibility (`axi_write_no_const_latency`).**  For every `l : Nat` and
   every `ε < 1`, `¬ LatencyRefines bObs ε l C axiWriteSpec`.  Witness: AW at 3,
   W at `3 + l`, compare at cycle `t = 4` (the specification's cycle 4 is empty
   because only W can be present there); the response of a skew-`l` write is on
   the wire exactly at `4 + l`, so the observation differs by 1.
4. **The relation that does work (`CostRefines`).**  `CostRefines obs D C evt
   goal` = for every cycle `t` with `evt inp t`, some `k ≤ D` has
   `obs (C.eval inp (t + k)) = goal inp t`.  Lemmas: `costRefines_mono` and
   `costRefines_of_latencyRefines` (the shift form embeds at `D = l`), plus the
   AXI instance `axi_write_costRefines` with `D = S + 1`.  So the contract is
   **not expressible** in the existing relation (3) and **is expressible and
   provable** in the deadline relation (4) — that pair is the surviving claim.

What is explicitly **not** claimed: that a cost is *extracted from SystemVerilog*
(the transcription is trusted, as in `rtl-skid-link`); that `LatencyRefines` is
useless (it is the right relation for stall-free pipelines); that the
impossibility covers coarse observations; that the ONFI `cyclePerByte` is now
derived.  See §7.

## 6. Feasibility (verified, not estimated)

Typechecked skeleton: `research/tasks/rtl-cost/sketches/Skeleton.lean`
(`lake env lean` → only `sorry` warnings; the two `CostRefines` lemmas are
already proved).  Constants verified numerically with `#eval` on
`axi4LiteSlaveCircuit 4 8`:

| Experiment | Result |
| --- | --- |
| `u=3, c=1`, B-valid over cycles 0..7 | `[F,F,F,F,F,T,F,F]` → only cycle 5 = `u+c+1` |
| `u=0, c=0`, cycles 0..5 | `[F,T,F,F,F,F]` → only cycle 1 |
| `u=3, c=3`, cycles 0..7 | only cycle 7 = `u+c+1` |
| impossibility witness, `l = 0..4`: `impl(4+l)` vs `spec(4)` | `(true,false)` for **all** five `l` |

Exact names and the minimal API addition:

- `SilicaMine/Core/Circuit.lean:4` `SeqCircuit` — has **no** cost field.  The
  contract does **not** extend it (that would break every existing structure and
  hash); `CostRefines` is an external relation over `SeqCircuit`.
- `SilicaMine/Core/LatencyRefinement.lean:44` `StreamSpec`, `:52`
  `LatencyRefines` (constant `l`, `ε`-band, no stutter accumulation).
- `SilicaMine/Protocol/Axi4Lite.lean:77` `AxiSlaveOutput`, `:118` `awready`,
  `:122` `wready`, `:129` `out`, `:138` `writeAvailable`, `:143` `writeCommit`,
  `:173` `bvalidNext`, `:251` `axiStep`, `:266` `axi4LiteSlaveCircuit`, `:321`
  `axi_slave_inv_holds`, `:466` `axi_slave_b_liveness`.
- New: `SilicaMine/Core/CostRefinement.lean` (`CostRefines`, 2 lemmas);
  `SilicaMine/Spec/RtlCost.lean` (`bObs`, `axiWriteSpec`, `awFirstStream`, the 5
  theorems above).  No frozen file changes.

## 7. Non-claims

- **No mathematical novelty.** The positive constants are `1 + skew`; the
  negative result formalises the LID folklore that a fixed-latency equivalence
  does not survive stallable/variable-latency channels.  The contribution is the
  machine-checked API separation and its instance.
- The impossibility is stated for the **cycle-local** specification
  `axiWriteSpec` and the **pointwise** observation `bObs`.  It does *not* claim
  that no `StreamSpec` whatsoever can be shifted: the trivial `F :=` implementation
  is shiftable by 0.  Nor does it claim anything for coarse observations
  (cumulative response counts, final memory contents), where a constant shift
  may well exist.
- **No RTL cost extraction.** `rtl/axi4_lite_slave.sv` ↔ `axiStep` is a trusted
  hand transcription; `scripts/rtl_cosim.py` is evidence against transcription
  errors, not a proof.  The cost theorem is about the Lean transition system.
- **No ONFI/NAND bridge.** `OnfiProfile.cyclePerByte` stays handwritten; there is
  no NAND-controller RTL in `rtl/`, so the original issue's ONFI goal is not met
  (recorded as such rather than approximated).
- No multi-outstanding writes, no AXI ordering/interleaving, no read-channel
  cost (R has the same shape and is left out of the contract), no backpressure
  effect on B (`bready` is high in the cost streams; the persistence case is a
  companion witness only).
- `CostRefines` as frozen is exact (`ε = 0`); an `ε`-band version is not claimed.
- The skid-buffer backpressure WCET is **not** part of this contract (duplicate
  of #7's `depth·P − 1`).

## 8. Falsifier and kill criterion

**Falsifier** (what would make this not new): a machine-checked statement, in
Lean/Coq/Isabelle, of an AXI4-Lite (or comparable valid/ready) transaction cost
derived from the transition system **together with** a proof that a
constant-latency relation cannot express it; or an existing `CostRefines`-style
deadline relation over an RTL-corresponded model in any proof assistant.

**Kill criterion** (checked at G0, and re-checked at G4):

| # | Condition | G0 status |
| --- | --- | --- |
| K1 | For the frozen `axiWriteSpec`/`bObs` some `l` makes `LatencyRefines` hold — then the impossibility is false and the extension is unnecessary | **Not triggered**: witness `(AW@3, W@3+l, t=4)` gives error 1 for every `l`; verified by `#eval` for `l ≤ 4` |
| K2 | `axi_write_cost_eq` collapses to a constant (`u+1` regardless of `c`) — then it is step counting | **Not triggered**: cycles are `u+c+1` for `c = 0,1,3` |
| K3 | The cost theorem is a one-line corollary of `axi_slave_b_liveness` | **Not triggered**: the existing theorem starts from `writeAvailable` (both beats present); the new one starts at the AW issue and must prove the pending flag survives `c` cycles |
| K4 | At Stage 3 the impossibility needs an extra hypothesis that makes the witness stream illegal | Open; if it fires, kill |

## 9. Why Stage 3 and not another re-scope

The claim is small but it is *closed*: the model exists, is RTL-corresponded, the
constants are verified, the API addition is two definitions and two lemmas, and
the negative half cannot be obtained by adding hypotheses to the positive half.
The alternative (a variable-latency RTL block with a derived cost function, e.g.
a leading-zero normalizer) would close the "RTL→cost extraction" gap more
honestly, but it requires new RTL, a testbench and a new pilot — a separate
issue, not a Stage-3 step of #9.  This is recorded as the recommended successor
if #9's claim is judged too thin at review.
