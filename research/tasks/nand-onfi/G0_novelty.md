# G0 novelty check: `nand-onfi` — ONFI 6.0 timing contract with verified worst-case bounds

- **Task id**: `nand-onfi`
- **Date**: 2026-11-29
- **Source**: user request following `docs/survey_timing_verification.md`
  (C15 candidate: verified timing/WCET for a storage controller)
- **Specification basis**: ONFI 6.0, *Open NAND Flash Interface Specification*,
  final revision dated 2025-12-18 (309 pages).  Relevant sections:
  Table 6-1 (conventional command set), §6.13 (status field), Table 4-29
  (array timing parameter descriptions), §6.9 (block erase), §6.14 (read),
  §6.16 (page program).

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (engineering / artifact), with one small `verified-novel-candidate` sub-claim |
| Duplicate? | **No** — local check `CLEAR_TO_MINE`; no Lean 4 ONFI timing contract found |
| Proceed to G1? | **Yes**, with the scope in §5 |
| Why not "new theory" | The arithmetic (`pollWait`, retry sums) is elementary; the contribution is a specification-anchored model and the fact that the bounds are machine-checked and monotone in the datasheet parameters |

## 2. Query log

```
python3 scripts/mine_map.py check "ONFI NAND timing contract tR tPROG polling verified latency" --external
Verdict: CLEAR_TO_MINE (exit 0)
```

Live sources (2026-11-29), full log in `docs/survey_timing_verification.md`:

| Source | Query | Result |
| --- | --- | --- |
| arXiv | `"NAND flash" AND verification` | no proof-assistant timing model; IoT security papers only |
| arXiv | `"flash translation layer" AND verification` | CertiFlash (Rocq, FTL functional/security) |
| OpenAlex | NAND flash formal verification | Tripathy et al. ICCD 2019 (ONFI 3.2, LTL model checking); Qiao et al. 2019 (FTL framework) |
| OpenAlex | WCET analysis NAND flash storage | Yoo/Lee/Hong, IEEE TC 2012 (Petri-net FTL, parametric WCET, not machine-checked) |
| OpenAlex | hardware timing verification proof assistant | CoqDRAM 2024; Malaquias et al. 2023 (DRAM controllers in Coq) |
| Crossref | formal verification NAND flash controller | RTL formal timing verification (VLSID 2011), no ONFI timing theorem |
| ONFI | `onfi.org/files/ONFI_6_0_Final.pdf` | ONFI 6.0, 2025-12-18, 309 pages: command set, array timing, status field |

## 3. Prior art and the gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| Tripathy, Sahoo, Satpathy, Pinisetty, ICCD 2019 (`10.1109/ICCD46524.2019.00048`) | ONFI 3.2 device model with advanced operations, properties in LTL, symbolic model checking | Functional properties only; no cycle counts, no worst-case latency theorem |
| Qiao et al., LNCS 2019 (`10.1007/978-3-030-35540-1_5`) | Formal modelling/verification framework for FTL algorithms | FTL software correctness, no device timing |
| Gupta et al., CertiFlash, arXiv 2026 (`2609.10347`) | Rocq verification of FTL functional correctness and isolation/integrity | No timing model |
| Yoo, Lee, Hong, IEEE TC 2012 (`10.1109/TC.2012.114`) | Petri-net FTL architecture, **parametric WCET** of FTL operation sequences | Analysis, not a proof assistant; FTL sequence, not the ONFI controller handshake |
| Malaquias, CoqDRAM 2024 (`10.70675/5a9cee0bz162ez41ebz9f00z288fb5fd7460`); Malaquias et al., RTS 2023 (`10.1007/s11241-023-09411-3`) | Coq models of DRAM devices and **real-time controllers** with timing specifications | DRAM/JEDEC, not ONFI; method would be re-instantiated, so no new theory |
| Maroneze et al., WCET 2014 (`10.4230/OASIcs.WCET.2014.11`); Blazy et al., VSTTE 2014 (`10.1007/978-3-642-54108-7_15`) | Verified WCET estimation and loop-bound checking in Coq | Software WCET; no device/controller model |
| Haslbeck, TOPLAS 2022 (`10.1145/3486169`); CrossCheck I, arXiv 2026 (`2611.31430`) | Verified fine-grained cost analysis (Isabelle, Lean 4) | Program cost logics; no storage-protocol instantiation |
| Copycat, arXiv 2016 (`1612.04277`) | Timing-accurate NAND simulator | Simulation, not proof |

**Gap**: no machine-checked ONFI timing contract that (i) keeps the datasheet
array times symbolic, (ii) proves the polling quantisation bound, (iii) covers
polling, fixed-timer and timeout policies, and (iv) bounds the retry loop.
The gap is narrow and the contribution is engineering: the value is a reusable,
datasheet-parametric bound, not a new decision procedure.

## 4. Why the analogue/digital split is sound

The user's observation is correct in the following precise sense.  The
controller never sees `tR`/`tPROG`/`tERS`; it sees a busy indication and chooses
when to sample.  Therefore:

- the **digital side** determines the observed completion instant
  (`pollWait`, `timerWait`, `timeoutWait`);
- the **datasheet** determines the hypothesis (`busy ≤ tR`, etc.);
- the theorem is a bound for *every* busy window satisfying the hypothesis,
  so a faster or slower device only changes the hypothesis, never the proof.

What cannot be derived from the digital model is the analogue array time
itself; it enters as a parameter.  That is exactly the datasheet-driven design
flow, and the module states it as such.

## 5. Frozen claim

`SilicaMine/Spec/OnfiTiming.lean`, contract theorem `read_poll_wcet`:

> For any device profile `p`, any poll period `poll > 0` and any busy window
> `b ≤ p.tR`, a polling read finishes within
> `issueCycles p + p.tR + (poll - 1) + dataCycles p` cycles.

Supporting results: `pollWait_ge` (no early completion), `pollWait_lt`
(overshoot < one period), `pollWait_least` (earliest safe instant),
`read_timer_wcet` + `not_premature_iff` (open-loop timer), `timeout_safe` /
`timeout_bounded`, `erase_poll_wcet`, `program_poll_wcet`,
`program_retry_wcet`, and monotonicity in `tR`/`tPROG`.

## 6. Explicit non-claims

- Not a model of the analogue array: `busy ≤ tR` is an assumption, and the
  datasheet values themselves are device dependent.
- No multi-plane, cache-program, SCA (separate command address) or ECC-retry
  policy modelling in v1; retries are bounded but their *cause* is not modelled.
- No RTL is claimed or synthesised.  A future RTL controller can be connected
  by one-step co-simulation, but this task deliberately uses the public ONFI
  specification instead of a fabricated RTL to keep the model auditable.
- No claim that any particular commercial device meets its datasheet; the
  theorem is conditional on the profile.
