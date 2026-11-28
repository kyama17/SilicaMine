# Survey: verified timing / WCET models for hardware controllers (and what a "NAND cycle-count proof" is worth)

- **Date**: 2026-11-29
- **Question**: does research already exist that (a) assigns cycle counts to
  hardware operations, (b) composes them into sequence / loop / retry costs, and
  (c) proves worst-case bounds in a proof assistant — for NAND flash or any other
  controller?
- **Method**: live Crossref / OpenAlex / arXiv queries on 2026-11-29, plus the
  local registry (`python3 scripts/mine_map.py check ... --external`).  DOIs and
  arXiv ids below were resolved through those APIs, not from memory.
- **Local prior check**: the registry answers `SIMILAR_EXISTS` for
  "worst-case execution time cycle-accurate timing verification hardware
  controller Lean" and lists `core_latency_refinement`, `proto_cdc_fifo` and
  `spec_bv_decide_bridge` as reusable neighbours.

---

## 1. Verdict in one table

| Layer of the proposal | Does it already exist? | Strongest prior art |
| --- | --- | --- |
| `inductive Op` + `cycleCost : Op → Nat` + `List.sum` + `simp; omega` | **Yes, trivially.** This is cost accounting; it is textbook, and in Lean it is a few lines. Not a research contribution. | any cost-model formalization; the `simp`/`omega` proof is a `List.sum` computation |
| Worst-case bounds of a **program** with branches, loops and retries, machine-checked | **Yes, mature** (Coq, Isabelle/HOL, EasyCrypt, and since 2026 Lean 4) | Maroneze et al. 2014 (Coq); Blazy et al. 2014; Haslbeck 2022 (Isabelle); CrossCheck I 2026 (Lean 4); 2022 EasyCrypt |
| Worst-case bounds of a **hardware controller**, machine-checked | **Yes for DRAM**, no NAND instance found | CoqDRAM 2024; Malaquias et al. 2023 (two papers); Sahoo et al. 2018; Steiner et al. 2022 |
| **NAND device/FTL functional** models | **Yes** | Tripathy et al. ICCD 2019 (LTL model checking, ONFI 3.2); Qiao et al. 2019; CertiFlash 2026 (Rocq); Butterfield et al. 2009; Flashix; FSCQ |
| **NAND / FTL timing and WCET** | **Yes, but not machine-checked** | Yoo, Lee, Hong, IEEE TC 2012 (Petri-net FTL, parametric WCET) |
| Timing-aware **hardware modelling frameworks** | **Yes** (functional refinement, mostly no costs) | Kami 2017; Kôika 2020; LID line (Carloni 1999, Suhaib 2005, 2021 model checking) |
| Cycle-accurate **industrial performance verification** | **Yes, but simulation** | AmpereOne PV 2026; FireBridge 2026; Copycat NAND simulator 2016 |
| **Lean 4 + NAND controller + parametric WCET + retry/GC + RTL link** | **No direct hit** — the only apparent gap, and a narrow engineering one | combination of the rows above |

So: the *idea* is not new, and the *simple* version is not publishable.  The
only open niche is a machine-checked, **parametric** cost model of a NAND
controller command sequence (including retries and, optionally, garbage
collection) tied to a refinement relation — and it would be an artifact /
engineering claim, not new theory.

---

## 2. Cost and WCET verification for programs

| Work | Tool | What it does | Why it matters here |
| --- | --- | --- | --- |
| Wilhelm et al., *The Worst-Case Execution Time Problem*, ACM TECS 2008, `10.1145/1347375.1347389` | survey | Taxonomy of WCET: flow analysis, micro-architecture, path analysis | The problem is 20+ years old; "cost per operation + composition" is its trivial special case |
| Maroneze, Blazy, Pichardie, Puaut, *A Formally Verified WCET Estimation Tool*, WCET 2014, `10.4230/OASIcs.WCET.2014.11` | Coq | Verified WCET estimator built on CompCert's cost model | A cycle/instruction cost model **inside a proof assistant**, with a verified pipeline |
| Blazy, Maroneze, Pichardie, *Formal Verification of Loop Bound Estimation for WCET Analysis*, VSTTE 2014, `10.1007/978-3-642-54108-7_15` | Coq | Loop-bound certificates checked by a verified checker | **Loops/retries** are exactly where naive `List.sum` stops working |
| Haslbeck, *For a Few Dollars More: Verified Fine-Grained Algorithm Analysis Down to LLVM*, TOPLAS 2022, `10.1145/3486169` | Isabelle/HOL | Resource currencies, cost model at LLVM, amortized/worst-case | Shows how to make cost analysis **compositional across refinement steps** |
| *Execution Time Program Verification With Tight Bounds*, arXiv `2210.11105` (2022) | EasyCrypt | Hoare logic for WCET, exact time and amortized analysis | A program logic whose judgments are cost bounds; close to "cost-indexed refinement" |
| *CrossCheck I: Cost Bounds of Imperative Programs as Constrained Optimization*, arXiv `2611.31430` (2026) | **Lean 4** | Sound cost logic + verified certificate checker for upper bounds | Proves that "WCET reasoning in Lean 4" already exists as of 2026 |
| Cerqueira, Stutz, Brandenburg, *PROSA*, ECRTS 2016, `10.1109/ECRTS.2016.28` | Isabelle/HOL | Verified schedulability analysis, WCET as a parameter | The system-level consumer of a WCET bound; also a model of "verified real-time reasoning" |
| Guo et al., *Integrating Formal Schedulability Analysis into a Verified OS Kernel*, CAV 2019, `10.1007/978-3-030-25543-5_28` | Coq | Prosa-style analysis connected to CertiKOS | End-to-end: cost model → scheduler proof |
| Liu et al., *Virtual Timeline*, OOPSLA 2019, `10.1145/3371088` | Coq | Verified preemptive schedulers with temporal isolation | Timing abstraction for concurrent components |
| Ringler, *Static WCET Analysis of Synchronous Programs*, 2000, `10.1007/10722060_8` | analysis | WCET for synchronous (clocked) programs | The closest classical relative of "clocked hardware operation costs" |

Take-away: assigning a cost to an operation and summing along a straight-line
sequence is the *base case* of this literature, not a contribution.  The
research content is in loops, data-dependent bounds, compositionality and
micro-architectural faithfulness.

## 3. Verified timing for hardware controllers

| Work | Tool | What it does | Gap relative to NAND |
| --- | --- | --- | --- |
| Malaquias, *CoqDRAM — A Foundation for Designing Formally Proven Memory Controllers*, 2024, `10.70675/5a9cee0bz162ez41ebz9f00z288fb5fd7460` | Coq | Models DRAM devices and **real-time controllers** and their expected behaviour as specifications | DRAM command/timing protocol, not ONFI/NAND; no flash-specific operations |
| Malaquias, Asăvoae, Brandner, *A formal framework to design and prove trustworthy memory controllers*, Real-Time Systems 2023, `10.1007/s11241-023-09411-3` | Coq | Timing-constrained controller correctness | Same: DRAM/JEDEC, not NAND |
| Malaquias, Asăvoae, Brandner, *From the Standards to Silicon: Formally Proved Memory Controllers*, 2023, `10.1007/978-3-031-33170-1_18` | Coq | Standards → proved controller | Methodologically the closest template for an ONFI instantiation |
| Sahoo, Sha, Satpathy, Mutyam, *Formal Modeling and Verification of Controllers for a Family of DRAM Caches*, TCAD 2018, `10.1109/TCAD.2018.2857318` | model checking | Controller families, functional/timing properties | Model checking, not parametric cost theorems |
| Steiner, Sudarshan, Jung, Stoffel, Wehn, *A Framework for Formal Verification of DRAM Controllers*, MEMSYS 2022, `10.1145/3565053.3565059` | framework | Formal verification harness for DRAM controllers | Same |
| *Variation-Conscious Formal Timing Verification in RTL*, VLSID 2011, `10.1109/VLSID.2011.48` | SHARPE | Statistical timing verification at RTL under process variation | Delay distributions, not functional cost bounds |
| AmpereOne PV, arXiv `2608.19300` (2026) | simulation | Cycle-accurate RTL vs. performance-model correlation | Industrial practice: measurement, not proof |
| FireBridge, arXiv `2603.25969` (2026) | simulation | Cycle-accurate HW+FW co-verification | Same |
| Carloni, McMillan, Sangiovanni-Vincentelli, *Latency Insensitive Protocols*, CAV 1999, `10.1007/3-540-48683-6_13`; Suhaib et al. 2005; Boucaron et al. 2006, `10.1016/j.entcs.2005.05.035`; *Verifying High-Level Latency-Insensitive Designs with Formal Model Checking*, arXiv `2102.06326` | various | Latency/throughput abstractions and their verification | Timing **composition** without numeric costs; SilicaMine's `LatencyRefines` is in this family |
| Kami, PACMPL 2017, `10.1145/3110268`; Kôika, PLDI 2020, `10.1145/3385412.3385965` | Coq | Verified hardware description and refinement | Functional refinement; no cost index |

Take-away: "controller + timing + proof assistant" already exists for DRAM,
including real-time controllers.  A NAND version is a **protocol
re-instantiation**, not a new method.

## 4. NAND flash: what is verified, and what is not

| Work | Tool | Verified property | Timing? |
| --- | --- | --- | --- |
| Tripathy, Sahoo, Satpathy, Pinisetty, *Formal Modeling and Verification of NAND Flash Memory Supporting Advanced Operations*, ICCD 2019, `10.1109/ICCD46524.2019.00048` | LTL + symbolic model checking | ONFI 3.2 device model with advanced operations | No (functional requirements) |
| Qiao, Li, Yang, Yang, *A Formal Modeling and Verification Framework for FTL Algorithms*, LNCS 2019, `10.1007/978-3-030-35540-1_5` | formal framework | FTL algorithm correctness | No |
| Gupta et al., *CertiFlash*, arXiv `2609.10347` (2026) | **Rocq** | FTL functional correctness + isolation/integrity/ownership | No |
| Butterfield, Freitas, Woodcock, *Mechanising a formal model of flash memory*, SCP 2009, `10.1016/j.scico.2008.09.014` | mechanised model | Device-level flash model | No |
| Bodenmüller, Schellhorn, Bitterlich, Reif, *Flashix*, 2021, `10.1007/978-3-030-76020-5_14` | KIV | Concurrent, crash-safe flash file system | No |
| Chen et al., *FSCQ*, SOSP 2015, `10.1145/2815400.2815402` | Coq | Crash-safe file system | No |
| Yoo, Lee, Hong, *Petri Net-Based FTL Architecture for Parametric WCET Estimation*, IEEE TC 2012, `10.1109/TC.2012.114` | Petri nets (not a proof assistant) | **Parametric WCET of FTL operation sequences** | **Yes**, but analysed, not proved |
| *A Real-Time Dependable Flash Storage System*, IEEE Access 2019, `10.1109/ACCESS.2019.2944764` | systems | Real-time flash storage design | Engineering, no proofs |
| *Copycat: A High Precision Real Time NAND Simulator*, arXiv `1612.04277` (2016) | simulator | Timing-accurate NAND simulation | Measurement, not proof |

Take-away: NAND has verified **functional** device and FTL models, and it has
**WCET analysis** of FTL sequences — but the two have not been combined into a
machine-checked timing model, and no Lean 4 NAND timing model was found.

## 5. So what is actually new?

A cost function plus `List.sum` is arithmetic.  The following are the
non-trivial obligations that a real "NAND timing proof" would have to discharge,
and where the state of the art already is:

1. **State-dependent worst case.**  The cost of a NAND command sequence depends
   on device state (busy/before-ready, plane interleaving, ECC retry count,
   valid-page counts under GC).  `cycleCost : Op → Nat` cannot express this;
   a cost function `Op → State → Nat` plus an invariant can.  Prior art:
   Petri-net FTL parametric WCET (2012), CoqDRAM's timing specifications.
2. **Loops with certified bounds.**  Polling `while busy` and retry loops need
   an invariant and a bound derived from the specification (`≤ maxRetry`), not
   `maxRetry * singleTryCost` by definition.  Prior art: Blazy et al. 2014,
   Haslbeck 2022, CrossCheck 2026.
3. **Compositionality.**  Sequential composition adds costs, parallel/plane
   composition takes a max (max-plus algebra), and the rule must be proved
   once, not re-derived per command.  Prior art: resource currencies (Haslbeck),
   cost Hoare logics (EasyCrypt 2022, CrossCheck 2026), LID for the
   latency-only view.
4. **Timing anomalies / non-compositionality.**  If commands share a bus or a
   bank, the worst case is not the sum of per-command worst cases.  This is the
   classic WCET micro-architecture problem and is exactly what CoqDRAM models
   for DRAM.
5. **Link to RTL.**  Without a refinement from the RTL/cycle-level model to the
   cost model, the bound is about an abstract machine.  SilicaMine's
   `LatencyRefines` is one step in this direction; the protocol library already
   has the RTL correspondence discipline (`docs/rtl_correspondence.md`).

## 6. G0-style verdict for SilicaMine

If this were submitted as a task:

| Scope | Classification | Recommendation |
| --- | --- | --- |
| `cycleCost` + `List.sum` + `simp; omega` (as in the sketch) | **ALREADY_MINED / textbook** | Do not make it a target. At most a `docs/` example or a 20-line `Examples` file. |
| `CostRefines` monoid extending `LatencyRefines`, NAND straight-line command sequences, datasheet parameters, monotonicity in the parameters | **REFORMALIZATION** (engineering) | Plausible small task, but close to `core_latency_refinement`; must state the extension clearly. |
| Above **plus** certified polling/retry loop bounds and a state-dependent GC/busy cost | **REFORMALIZATION with a novelty candidate** | The interesting version. Risk: CoqDRAM and the FTL-WCET paper cover the two halves separately; the contribution is the machine-checked combination, which is an artifact claim. |
| Above **plus** an RTL-derived cost model (one-step co-simulation) | strongest, but large | Needs an RTL controller and a timing harness; a 1–2 month task, not a 1-week one. |

**Honest venue fit**: a NAND timing proof is a tool/artifact paper (FMCAD,
MEMSYS, DATE, ICCAD) or a workshop note, not a new-theory paper.  The
"specification changes in one place" benefit (the sketch's selling point) is
parametricity; it is real engineering value but it is not a theorem about
hardware.

**Recommended next step if the theme is pursued**: extend
`SilicaMine.Core.LatencyRefinement` to a cost-indexed refinement
`CostRefines (c : Cost) ...` with a cost monoid (`Nat` for cycles, `Nat × Nat`
for cycles × energy, max-plus for parallel banks), prove the composition rules,
and instantiate on an ONFI command sequence with a **certified retry bound**.
That keeps the task inside the existing library and gives a defensible claim:
"a machine-checked, parametric worst-case cost model for a NAND command
sequence, including retries".  G0 would be `REFORMALIZATION`, not
`verified-novel-candidate`.

---

## 7. Reference list (all resolved on 2026-11-29)

1. Wilhelm et al., *The Worst-Case Execution Time Problem*, ACM TECS 2008. `10.1145/1347375.1347389`
2. Maroneze, Blazy, Pichardie, Puaut, *A Formally Verified WCET Estimation Tool*, WCET 2014. `10.4230/OASIcs.WCET.2014.11`
3. Blazy, Maroneze, Pichardie, *Formal Verification of Loop Bound Estimation for WCET Analysis*, VSTTE 2014. `10.1007/978-3-642-54108-7_15`
4. Haslbeck, *For a Few Dollars More: Verified Fine-Grained Algorithm Analysis Down to LLVM*, TOPLAS 2022. `10.1145/3486169`
5. *Execution Time Program Verification With Tight Bounds*, arXiv 2022. `2210.11105`
6. *CrossCheck I: Cost Bounds of Imperative Programs as Constrained Optimization*, arXiv 2026. `2611.31430`
7. Cerqueira, Stutz, Brandenburg, *PROSA*, ECRTS 2016. `10.1109/ECRTS.2016.28`
8. Guo et al., *Integrating Formal Schedulability Analysis into a Verified OS Kernel*, CAV 2019. `10.1007/978-3-030-25543-5_28`
9. Liu et al., *Virtual Timeline*, OOPSLA 2019. `10.1145/3371088`
10. Ringler, *Static WCET Analysis of Synchronous Programs*, 2000. `10.1007/10722060_8`
11. Malaquias, *CoqDRAM*, 2024. `10.70675/5a9cee0bz162ez41ebz9f00z288fb5fd7460`
12. Malaquias, Asăvoae, Brandner, *A formal framework to design and prove trustworthy memory controllers*, Real-Time Systems 2023. `10.1007/s11241-023-09411-3`
13. Malaquias, Asăvoae, Brandner, *From the Standards to Silicon: Formally Proved Memory Controllers*, 2023. `10.1007/978-3-031-33170-1_18`
14. Sahoo, Sha, Satpathy, Mutyam, *Formal Modeling and Verification of Controllers for a Family of DRAM Caches*, TCAD 2018. `10.1109/TCAD.2018.2857318`
15. Steiner, Sudarshan, Jung, Stoffel, Wehn, *A Framework for Formal Verification of DRAM Controllers*, MEMSYS 2022. `10.1145/3565053.3565059`
16. *Variation-Conscious Formal Timing Verification in RTL*, VLSID 2011. `10.1109/VLSID.2011.48`
17. *Performance Verification of the AmpereOne CPU Core*, arXiv 2026. `2608.19300`
18. *FireBridge: Cycle-Accurate Hardware + Firmware Co-Verification*, arXiv 2026. `2603.25969`
19. Carloni, McMillan, Sangiovanni-Vincentelli, *Latency Insensitive Protocols*, CAV 1999. `10.1007/3-540-48683-6_13`
20. Suhaib, Berner, Mathaikutty, Talpin, Shukla, *Presentation and Formal Verification of a Family of Protocols for Latency Insensitive Design*, 2005.
21. Boucaron, Millo, de Simone, *Another Glance at Relay Stations in Latency-Insensitive Design*, ENTCS 2006. `10.1016/j.entcs.2005.05.035`
22. *Verifying High-Level Latency-Insensitive Designs with Formal Model Checking*, arXiv 2021. `2102.06326`
23. Choi et al., *Kami*, PACMPL 2017. `10.1145/3110268`
24. Bourgeat, Pit-Claudel, Chlipala, Arvind, *Kôika*, PLDI 2020. `10.1145/3385412.3385965`
25. Tripathy, Sahoo, Satpathy, Pinisetty, *Formal Modeling and Verification of NAND Flash Memory Supporting Advanced Operations*, ICCD 2019. `10.1109/ICCD46524.2019.00048`
26. Qiao, Li, Yang, Yang, *A Formal Modeling and Verification Framework for FTL Algorithms*, LNCS 2019. `10.1007/978-3-030-35540-1_5`
27. Gupta et al., *CertiFlash*, arXiv 2026. `2609.10347`
28. Butterfield, Freitas, Woodcock, *Mechanising a formal model of flash memory*, SCP 2009. `10.1016/j.scico.2008.09.014`
29. Bodenmüller, Schellhorn, Bitterlich, Reif, *Flashix*, 2021. `10.1007/978-3-030-76020-5_14`
30. Chen et al., *FSCQ*, SOSP 2015. `10.1145/2815400.2815402`
31. Yoo, Lee, Hong, *Petri Net-Based FTL Architecture for Parametric WCET Estimation*, IEEE TC 2012. `10.1109/TC.2012.114`
32. *A Real-Time Dependable Flash Storage System*, IEEE Access 2019. `10.1109/ACCESS.2019.2944764`
33. *Copycat: A High Precision Real Time NAND Simulator*, arXiv 2016. `1612.04277`

## 8. Query log (abridged)

```
mine_map.py check "worst-case execution time cycle-accurate timing verification hardware controller Lean" --external
  -> SIMILAR_EXISTS (exit 12)
arXiv: "worst-case execution time" AND verification; WCET AND Coq;
       "NAND flash" AND verification; "flash translation layer" AND verification;
       "cycle-accurate" AND verification; Kôika; "Lean 4" AND hardware AND verification
OpenAlex: formally verified WCET; NAND flash formal verification;
          hardware timing verification proof assistant; cycle-accurate model proof assistant;
          latency-insensitive design formal; Prosa; CoqDRAM; Petri-net FTL WCET
Crossref: verified WCET analysis Coq; formal verification NAND flash controller;
          formal timing verification hardware RTL; DRAM controller frameworks
```
