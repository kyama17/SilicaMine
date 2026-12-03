# G0 — Novelty / prior-art gate: curiosity-driven specification blind-spot mining

- **Task:** `curiosity-blindspot`
- **Date (UTC):** 2026-12-03
- **Role:** Geologist (G0), read-only except this file and `/tmp/opencode/curiosity-issue.md`
- **Topic:** automatically mutate a Yosys RTL netlist, keep mutants that are functionally
  different from the original yet survive the current Lean 4 specification, rank survivors
  by surprise/impact/novelty, synthesize new protocol theorems from the counterexamples,
  and prove them in Lean 4 (reversing the human-authored-mutant audit loop).

---

## 1. Local `mine_map.py` verdict (step 1)

Command:

```
python3 scripts/mine_map.py check "curiosity-driven specification blind spot mining through RTL netlist mutation and Lean theorem synthesis" --external
```

**Verdict: `SIMILAR_EXISTS`, exit code 12** — *not* `ALREADY_MINED` (10) and *not*
`IN_PROGRESS` (11).  Per `scripts/mine_map.py:754-770`, exit 12 means there are
keyword/token overlaps with existing targets but no exact verified target and no
verified theorem hit.  The related targets are all in the RTL/spec vein:
`spec_yosys_prim_fifo`, `spec_yosys_fifo_param`, `spec_yosys_skid`, `spec_yosys_arbiter`,
`spec_rtl_sync_fifo`, `spec_fifo_depth_harness`, `proto_valid_ready`, `spec_rtl_cost`.
No external-package hit.  **G0 is not blocked by the local registry**, but the overlap
confirms the claim must be scoped against papers 4 and 7 (§5).

---

## 2. Classification

**REFORMALIZATION (automation / benchmark / artifact), with a narrow NEW integration core.**

- **Not DUPLICATE.** No located prior work closes the full loop: *netlist mutant →
  functional-difference filter → survivor w.r.t. a Lean 4 spec → surprise ranking →
  new protocol theorem synthesized from the counterexample → kernel-checked proof →
  spec updated*.  The closest works each implement one or two edges of this loop.
- **Not pure NEW.** Every individual mechanism has published prior art (§4): netlist
  mutation with formal equivalence filtering (MCY, GateTruth), surviving-mutant ⇒
  weak-spec (MutDafny, Specmut, Gambit), counterexample-guided assertion/invariant
  synthesis (SMART, CEGIS), curiosity-driven exploration (CureFuzz, Matar et al.), and
  kernel-checked LLM theorem proving with lemma reuse (CircuitProver, Rtl2lean).
- Per the G0 rule (`docs/survey_research_agents.md` §4.4; `papers/agent-audit/main.tex`
  G0 paragraph), a `REFORMALIZATION` claim **must be written as a workflow/artifact/
  benchmark contribution**, not as a new mathematical theorem or as autonomous
  mathematical discovery.  Following that rule, the intended venue framing is a
  methods/tool paper (audit + research-agent workflow), not an ITP theorem paper.

### Precise novelty claim (the thing we would actually claim)

> Given a pinned Yosys netlist and a pinned Lean 4 protocol spec, an automated loop can
> (i) generate syntactic netlist mutants, (ii) discard mutants that are functionally
> equivalent to the original (formal equivalence check), (iii) identify the survivors —
> mutants that are functionally different yet still satisfy every theorem in the current
> spec, i.e. **spec blind spots**, (iv) rank them by surprise/impact/novelty, (v) turn
> the distinguishing trace into a *new protocol theorem* about the abstract model, and
> (vi) obtain a kernel-checked proof of it, extending the spec.  The contribution is the
> **closed, reversible loop with the Lean kernel as acceptance criterion**; the abstract
> theorems it produces are not new mathematics.

The reversal is the crux: paper 4's Auditor writes mutants *by hand* to test a *fixed*
spec; here the spec is the thing being attacked and *repairing it with new theorems* is
the output.

### Falsifier — what kills the claim

Any of the following is a hard stop and must be reported as a negative result:

1. **Empty blind-spot set:** over the pinned mutant operator set and the pinned modules,
   every functionally different mutant is already killed by the current Lean spec
   (zero survivors).  Then there is nothing to mine and the premise is vacuous.
2. **Artifacts, not blind spots:** all survivors differ from the original only on states
   excluded by the reachability invariant (e.g. `underRst = true ∧ !empty` in
   `Gen/PrimFifoD2.lean:28-30`), or are only detectable under an input/reset regime the
   spec explicitly declares out of scope.  Equivalence-for-all-reachable-states mutants
   are *not* counterexamples to the spec and must be filtered out.
3. **The synthesis step fails systematically:** for the surviving mutants, no new theorem
   can be found that is simultaneously (a) non-vacuous, (b) false for the mutant and
   (c) provable in Lean 4 within the tactic/round budget — unless it requires weakening
   the original spec.  Weakening to escape is a failure, not a success.
4. **Already mined:** `mine_map.py check` on each newly synthesized theorem returns
   `ALREADY_MINED` / an exact Mathlib hit at Stage G0 for that theorem.
5. **Prior-art kill:** a reviewer identifies a single prior work performing all six
   steps above (in particular steps ii+iii+v+vi together); classification escalates to
   `DUPLICATE` and the theme is closed.

### Boundary / non-claims

- **No claim that LLMs prove hard theorems autonomously.**  The Miner works inside the
  existing contract/blueprint/skeleton protocol; every candidate theorem is accepted or
  rejected by the Lean kernel, and "surprise" is a ranking heuristic, not a correctness
  signal.
- **No completeness claim.**  The mutant operator set is finite and syntactic; surviving
  zero mutants does *not* imply the spec is correct, and a found blind spot does not
  estimate the residual blind-spot population (same caveat as paper 4's mutant taxonomy).
- **Pinned generator:** the netlist image, Yosys version, OpenTitan commit, emitter rules
  and Lean toolchain are pinned (`PrimFifoD2.lean:1-31`): Yosys 0.71 JSON
  `7be1fd1f…`, commit `d1ab82d…`, `Depth = 2`, `Width = 8`.  No claim about arbitrary
  RTL, symbolic `Depth`/`Width`, `Pass/Secure/NeverClears = 1`, or `clr_i = 1`.
- **Trusted base unchanged:** Yosys, its front end, JSON serialization and emitter
  recognition rules remain trusted, exactly as in paper 7; the loop adds no new axiom
  and no `bv_decide`/`native_decide` dependency.
- **No new abstract-FIFO mathematics:** `Protocol.SyncFifo` theorems stay the same; the
  deliverable is the *discovered missing instance-level fact* plus the automation.
- **No claim of external faithfulness:** a killed mutant shows the spec distinguishes
  that bug, not that the spec matches the natural-language requirement (claimcheck gap,
  paper 4 §Threats).
- **Ranking is heuristic:** "surprise/impact/novelty" scores are for triage; they are
  not evidence and are not fed to the kernel.

---

## 3. Search record (live APIs, 2026-12-03)

- `mine_map.py check … --external` (local registry + `.lake/packages`).
- arXiv API: `all:"mutation testing" AND all:"formal specification"` → MutDafny.
- arXiv API: `all:CEGIS AND all:invariant` → Neider et al., Wu et al., Unno et al.,
  ConVer, Verified LLM-Driven Synthesis.
- arXiv API: `all:mutation AND all:"theorem proving"` → Alchemy, EasyProver/Aegis.
- arXiv API: `all:"lemma synthesis" AND all:counterexample` → 0 hits (supports the
  narrowness of the "synthesize *new protocol theorems* from counterexamples" step).
- OpenAlex: `curiosity driven formal verification mutation` → CureFuzz, Matar et al.
- Web search: `mutation testing formal specification compiler`,
  `mutant survives formal specification RTL Lean`,
  `mutation testing RTL Verilog Yosys netlist formal specification machine-checked Lean`,
  `machine-checked mutation testing hardware`.
- GitHub REST: `search/repositories?q=mutation+testing+formal+specification+Lean`
  → Specmut (and one irrelevant hit).
- Local cross-check: `docs/positioning.md`, `docs/survey_research_agents.md`,
  `papers/agent-audit/main.tex`, `papers/rtl-link/main.tex`, `README.md`,
  `SilicaMine/Spec/YosysPrimFifo.lean`, `SilicaMine/Spec/Gen/PrimFifoD2.lean`.

---

## 4. Related-work table

Categories: **(a)** mutation testing / spec blind spots, **(b)** CEGIS / invariant and
assertion synthesis, **(c)** curiosity-driven formalization, **(d)** LLM theorem proving.

| Cat. | Work (title, authors, year) | URL | Overlap / delta |
| --- | --- | --- | --- |
| (a) | *MutDafny: A Mutation-Based Approach to Assess Dafny Specifications*, I. Amaral, A. Mendes, J. Campos, ICSE 2026 | https://arxiv.org/abs/2511.15403 | Mutate the program, keep mutants that **verify** against the spec ⇒ weak spec; 40 operators, 794 programs, 5 weak specs found. Closest conceptual match to "survivor = blind spot". Delta: Dafny, no netlist, no ranking, no new theorem synthesized or proved. |
| (a) | *Mutation Cover with Yosys* (MCY tool, YosysHQ, 2019–) and *GateTruth: Auditing the Rigor of RTL Design Benchmarks via Mutation Testing*, M. Bhadra, 2026 | https://github.com/YosysHQ/mcy · https://arxiv.org/abs/2608.12635 | Already do "mutate a Yosys netlist, filter by formal equivalence, keep functionally different mutants". Delta: oracle is a **testbench**, not a Lean spec; survivors are coverage holes in tests, never turned into kernel-checked theorems. |
| (a) | *Specmut* (specification mutation testing, semantic-tightness metric τ over first-order logic and Lean, plus mutation-guided repair of LLM-generated specs), T. Rector, 2026 | https://github.com/TylerRector/Specmut | Lean + "surviving mutant ⇒ weak spec" + repair. Delta: first-order/LLM specs only, no RTL netlist, no functional-difference filter, no surprise ranking, no proof of a newly generated protocol theorem. |
| (b) | *Invariant Synthesis for Incomplete Verification Engines*, D. Neider, P. Garg, P. Madhusudan, S. Saha, D. Park, 2018; and *Unlocking Hardware Verification with Oracle Guided Synthesis* (SMART), Ye et al., FMCAD 2025 | https://arxiv.org/abs/1712.05581 · https://www.research.ed.ac.uk/files/564404482/YeEtalFMCAD2025UnlockingHardwareVerification.pdf | CEGIS/non-provability and counterexample-guided synthesis of hardware assertions, assessed by mutation score. Delta: assertions checked by SMT/mutation coverage, not by a Lean kernel; synthesis is driven by a target property, not by an automatically discovered spec blind spot. |
| (c) | *Curiosity-Driven Testing for Sequential Decision-Making Process (CureFuzz)*, J. He, Z. Yang, J. Shi, C. Yang, K. Kim, B. Xu, X. Zhou, D. Lo, ICSE Companion 2024; and *Application of curiosity driven exploration methods for hardware interference identification*, L. Matar, C. Moulin-Frier, C. Marabotto, É. Jenn, P.-Y. Oudeyer, 2026 | https://doi.org/10.1145/3597503.3639149 · https://arxiv.org/abs/2609.08729 | Curiosity/randomness-guided exploration of behaviour space, including hardware. Delta: exploration for coverage/fault finding; no formal spec, no mutants-vs-spec, no theorem generation. |
| (d) | *CircuitProver*, Z. Yang, W. Fang, C. Chen, Z. Xie, H. Zhang, 2026; *Rtl2lean*, H. Lyu, J. Dong, Y. Wang, Z. Chao, T. Wang, H. Li, 2026; *claimcheck*, M. Amster et al., 2026; *Alchemy*, S. Wu, S. Lu, Y. Gong, N. Duan, P. Wei, 2024 | https://arxiv.org/abs/2607.27259 · https://arxiv.org/abs/2607.16855 · https://arxiv.org/abs/2610.17358 · https://arxiv.org/abs/2410.15748 | Parametric HW→Lean + lemma reuse; RTL→Lean + kernel-accepted lemma pool; reverse-translation faithfulness audit; symbolic **theorem** mutation for data synthesis. Delta: none couples a netlist mutant's surviving trace to a newly proved protocol theorem; Alchemy mutates theorem statements, not RTL. |

**Component classification:** (a) `DUPLICATE`-adjacent but not identical (spec-mutation
crowded); (b) `REFORMALIZATION` (CEGIS is decades old); (c) `REFORMALIZATION`
(curiosity borrowed from fuzzing); (d) `REFORMALIZATION` (kernel checking and lemma
reuse are established).  The **integration** — (ii)+(iii)+(v)+(vi) with the Lean kernel
as judge — is the only candidate `NEW` element, and it is an engineering novelty.

---

## 5. Overlap check with papers 4 (audit) and 7 (RTL link)

- **Paper 4** (`papers/agent-audit/main.tex`, *Kernel Acceptance Is Not Enough*):
  audits **human-authored** mutants against a **frozen** spec; G4 requires every mutant
  to die; its own abstract says a killed mutant shows only that the spec distinguishes
  that bug; faithfulness and generalization are "specified but not automated".  This
  theme is the *converse*: mutants are **generated**, and a **survivor is the discovery
  event**, not a test failure; the spec is **updated with a new theorem**.  No overlap in
  claims, but the audit runner (`scripts/audit_runner.py`) and `proof_log.jsonl` are
  reused infrastructure; must not re-claim its 127-mutant/31-task result.
- **Paper 7** (`papers/rtl-link/main.tex`, *From Verilog to Protocols*): owns the nine
  machine-checked links, including `prim_fifo_sync` through the pinned shim, and the
  cycle-cost layer.  This theme **consumes** `SilicaMine/Spec/YosysPrimFifo.lean` as a
  pinned input; it adds no new link, no new transcription, no WCET result.  The link's
  documented non-claims (`full_o`/`depth_o`/`err_o` raw outputs and the first
  `under_rst` cycle are out of scope; `underRst = true ∧ !empty` unreachable) are
  precisely where blind spots are searched — so state the dependency explicitly and
  do **not** claim to strengthen paper 7's theorem set unless the new lemma is actually
  proved.
- `docs/positioning.md`: consistent with the "verified against the RTL only with the
  trusted base named" rule — the loop must name Yosys 0.71 / the emitter as trusted and
  must not upgrade surviving-mutant evidence to a proof about shipped RTL.

---

## 6. First lemma (concrete theorem shape the loop could discover)

**Target:** `prim_fifo_sync`, `Depth = 2`, `Width = 8`, `Pass = 0`, at `N = 1` in
`Protocol.SyncFifo` (abstract depth `fifoDepth 1 = 2`).

**Blind spot:** the generated `gOut : GState → FifoOutput (BitVec 8)` exposes only
`outValid / outData / inReady` (`Gen/PrimFifoD2.lean:73-78`).  Raw `full_o` is named in
`YosysPrimFifo.lean:42-43` as **out of scope**, so *every* current theorem
(`primFifo_one_step`, `primFifo_out`, `primFifo_run`, `primFifo_data_integrity`,
`primFifo_bounded_occupancy`, …) is silent about it.  A syntactic mutant of the
`full_o` comparator (e.g. `wptr == rptr` instead of `wptr == rptr + 2`) is **functionally
different** — a Yosys miter over the raw port finds a distinguishing trace from `gPost`
— yet **survives** the entire current Lean specification, because the spec cannot see
that port.

**Synthesized theorem shape** (where `gFull : GState → Bool` is the raw-`full_o` decoder
that the loop adds to the emitter; this is a *candidate to prove*, not an existing
theorem):

```lean
set_option autoImplicit false

/-- Blind-spot lemma: the raw full_o port agrees with the N=1 abstract FIFO being full. -/
theorem primFifo_full_o_iff_count_eq_two
    (s : GState) (h : primFifoInv s) :
    gFull s = true ↔ (toRtl s).count = 2 := by
  -- unfold gFull, toRtl; split the three reachable wrap-pointer pairs from h;
  -- simp on BitVec 2 equality and close the arithmetic side-goals with omega
```

Concrete corollary tying it to `Protocol.SyncFifo` at `N = 1`:

```lean
theorem primFifo_full_o_iff_abstract_full
    (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    gFull (gRun inp t) = true ↔
      ((fifoCircuit 1 (BitVec 8)).run inp t).length = fifoDepth 1 := by
  rw [primFifo_full_o_iff_count_eq_two _ (primFifoInv_run inp t)]
  rw [primFifo_trace]
  -- rtlFifoAbs length = count at N = 1 (RtlSyncFifo.lean:196)
```

**Why this is a good first target:** it is a single-port extension of a *frozen* link,
provable by a finite case split over `BitVec 2` (the same 12-pointer-pair × 4-input table
already used for `primFifo_one_step`), requires no new trust axiom, is false for the
mutant and true for the original, and is a genuine `Protocol.SyncFifo` fullness fact at
`N = 1`.  It also demonstrates the loop's value without touching the abstract theorems.

**Backup blind spot** (recorded, not used as the first lemma): `!underRst` in `outValid`
differs from raw `rvalid_o` only on `underRst = true ∧ !empty` states.  These are
unreachable from `gPost`, so a functional-difference filter over reset-reachable states
correctly discards such mutants; they are **not** valid blind spots and must not be
reported as wins.

---

## 7. Gate decision

**G0: PASS with scope restriction.**  Verdict `SIMILAR_EXISTS` (exit 12) is not a block;
classification is `REFORMALIZATION` with a narrow integration-level novelty claim.
Conditions attached:

1. Issue body and any future paper must say "workflow / artifact / benchmark", never
   "new mathematical theorem" or "LLM discovers new mathematics".
2. The first deliverable is the single lemma of §6 on the pinned `PrimFifoD2` image;
   no expansion to other modules until that loop closes.
3. G0 must be re-run per synthesized theorem; any `ALREADY_MINED` result closes that
   lemma individually.
4. The falsifiers in §2 are hard stop conditions and belong in the issue's acceptance
   criteria.
