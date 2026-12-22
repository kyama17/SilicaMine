# papers/silicon-boundary-x

Paper 9 of 9: four-state X at silicon boundaries, with kernel-checked blind
spots for two-state latency refinement.

**alphaXiv preprint (five-boundary version):** [Four-State Uncertainty at Silicon Boundaries](https://www.alphaxiv.org/abs/2612.four-state-silicon-latency-refinement).
The local manuscript is a nine-boundary catalog update covering all seven
regions of the repository's boundary taxonomy; it has not been externally
republished.

## Summary

Two-state latency proofs fail at hardware boundaries that generate four-state
`X`.  This paper isolates nine boundary mechanisms as separate Lean 4 state
machines and proves each one breaks `LatencyRefines` for every error budget
`epsilon < 1` with an observation gap of exactly one cycle:

- **Timing**: a sticky X injected into a frozen width-indexed `xStepW`
  circuit persists to the evaluation cycle (`xSticky_blocks_latencyRefines`);
  the candidate repair premise is shown unsatisfiable instead of being
  claimed vacuously.
- **Async-reset release**: a reset-seeded register stays `.x` for every
  input stream after the reset flag clears
  (`xResetInit_eval_reg_x_all`,
  `xResetRelease_blocks_latencyRefines`).
- **SRAM read-write collision**: a sparse array step taints only the target
  cell and preserves clean neighbours
  (`memCollision_taints_only_target`,
  `memCollision_blocks_latencyRefines`).
- **Uninitialised SRAM**: per-cell uninitialised flags are cleared only by
  sparse target writes; unwritten cells persist for every stream and
  duration and initialised flags are monotone
  (`memUninit_unwritten_persists`, `memUninit_initialized_monotone`,
  `memUninit_blocks_latencyRefines`).
- **Power-domain retention**: a multi-phase save/off/restore FSM separates
  mode, retention-valid flag, per-cell mask, live cells, and shadow; off
  taints a known non-retained cell to `.x` while preserving retained
  neighbours, and a 16-branch mode invariant proves persistence
  (`powerOff_taints_known_to_x`, `power_x_sticky_persistence`,
  `powerRetention_blocks_latencyRefines`).
- **Bus arbitration and backpressure**: a round-robin arbiter FSM separates
  pending request latches from the in-flight grant vector; backpressure
  holds the grant while `reqLatch` updates, and a stalled withdrawn known
  grant is tainted to `.x` (`bus_backpressure_holds_grant`,
  `bus_request_withdrawal_taints_inflight`, `bus_x_sticky_persistence`,
  `busArbiter_blocks_latencyRefines`).
- **DFT scan boundary**: a registered scan-enable mode `seQ` is separated
  from the scan chain `chain`; an unknown mode merges functional and shift
  branches into target-only `X`, and an `X` cell bleeds along the shift chain
  (`dft_x_scan_enable_taint`, `dft_x_shift_bleeds_next_cell`,
  `dft_x_mode_separation`, `dft_x_sticky_persistence`,
  `dftScan_blocks_latencyRefines`).
- **Clock-gating and glitch boundary**: an ICG state machine separates the
  enable latch `enQ`, previous gated-clock level `clkQ`, and gated-domain
  data; low-phase masking and unknown-phase or glitch old/new `mux4` merges
  taint only differing lanes (`clock_x_low_phase_masks_unknown_enable`,
  `clock_x_glitch_taints_known_data`,
  `clock_x_merge_taints_only_differing_lane`,
  `clock_x_sticky_persistence`, `clockGate_blocks_latencyRefines`).
- **Reset-synchronizer recovery/removal boundary**: an
  async-assert/sync-deassert FSM separates pending/released flags, an
  S-stage synchronizer chain, and downstream live registers; a pending
  recovery/removal window and unknown release taint known lanes to `.x`
  (`resetSync_window_taints_sync0`,
  `resetSync_window_requires_pending`,
  `resetSync_unknown_release_taints_live`,
  `resetSync_clean_release_known`, `reset_x_sticky_persistence`,
  `resetSync_blocks_latencyRefines`).

All nine are additive artifact extensions classified as **REFORMALIZATION**
(no mathematical novelty claim).  They cover all seven taxonomy regions
(timing, reset, memory, power, bus, DFT, clock), with timing, reset, and
memory each represented by two distinct mechanisms.

## Counts and audit

This paper owns **9 modules, 116 theorems and 214 declarations** (plus 21
helper `lemma` declarations in `XBusArbiter`, for 137 theorem-plus-lemma
entries in the dashboard):

| Module | Theorems | Lemmas | Declarations |
| --- | ---: | ---: | ---: |
| `SilicaMine.Spec.XStickyLatency` | 9 | 0 | 15 |
| `SilicaMine.Spec.XResetSticky` | 7 | 0 | 8 |
| `SilicaMine.Spec.XSramCollision` | 7 | 0 | 13 |
| `SilicaMine.Spec.XSramUninit` | 9 | 0 | 12 |
| `SilicaMine.Spec.XPowerRetention` | 15 | 0 | 27 |
| `SilicaMine.Spec.XBusArbiter` | 9 | 21 | 46 |
| `SilicaMine.Spec.XDftScan` | 12 | 0 | 21 |
| `SilicaMine.Spec.XClockGate` | 15 | 0 | 28 |
| `SilicaMine.Spec.XResetSync` | 33 | 0 | 44 |
| **Total** | **116** | **21** | **214** |

The corpus snapshot is **1283 theorems among 2109 declarations over 102 Lean
modules** (87 registry targets).  `bash scripts/verify.sh` exits 0 with no
`sorry`, `admit`, or custom axiom.  Each task's G4 audit compiles a vacuity
witness, kills all implementer and independent reviewer mutants, passes its
exact-arithmetic cross-check, and stays inside
`[propext, Classical.choice, Quot.sound]`:

| Task | Module | Mutants | Independent | Cross-check |
| --- | --- | ---: | ---: | ---: |
| `x-timing-latency` | `XStickyLatency` | 4/4 | 1/1 | 74 checks |
| `x-reset-sticky` | `XResetSticky` | 4/4 | 1/1 | 983 checks |
| `x-sram-collision` | `XSramCollision` | 4/4 | 1/1 | 75 checks |
| `x-sram-uninit` | `XSramUninit` | 4/4 | 1/1 | 103 checks |
| `x-power-retention` | `XPowerRetention` | 4/4 | 1/1 | 192 checks |
| `x-bus-arbiter` | `XBusArbiter` | 6/6 | 2/2 | 5,544 checks |
| `x-dft-scan` | `XDftScan` | 6/6 | 2/2 | 1,028 checks |
| `x-clock-gate` | `XClockGate` | 7/7 | 3/3 | 1,038 checks |
| `x-reset-sync` | `XResetSync` | 6/6 | 2/2 | 715 checks |
| **Total** | **9 tasks** | **45/45** | **14/14** | **9,752 checks** |

## Consistency check

From the repository root:

```bash
python3 papers/check_papers.py silicon-boundary-x
python3 scripts/check_counts.py --strict
python3 scripts/claims.py check
```

The checker verifies citations against `references.bib`, cross-reference
labels, balanced environments, ASCII-only source, absence of placeholders,
every `\lean{...}` identifier against `research/memory/lemma_index.json`, and
the per-module theorem counts
(9 + 7 + 7 + 9 + 15 + 9 + 12 + 15 + 33 = 116).

## Build

TeX Live is not required for the consistency checker; the PDF is built in CI
by `.github/workflows/paper.yml`.

```bash
cd papers/silicon-boundary-x
make                # latexmk: pdflatex + bibtex + reruns
make quick          # one pdflatex pass
make clean          # remove auxiliary files
```

## Scope and non-claims

- The models are small discrete four-state abstractions, not an
  IEEE-conformant Verilog semantics; no `Z` strength, multiple drivers,
  delays, event scheduling, or parser.
- No electrical SRAM timing, memory read-data path, multi-port arbitration,
  UPF/IEEE-1801 parser, leakage, IR drop, or retention-time physics; no bus
  fairness/starvation/liveness, DFT ATPG/compaction, ICG pulse width, or
  analog reset recovery/removal slack.
- All nine headline results are impossibility statements; no general repair
  theorem is claimed.  The failed timing repair premise is recorded as
  unsatisfiable, not as a vacuous theorem.  Positive recovery (Scoped
  Recovery) is a separate RFC track and is not claimed here.
- R-W collision ownership stays with the collision task; the uninitialised
  task does not re-claim collision.
- The nine-boundary catalog is a local update over the five-boundary alphaXiv
  preprint; no new arXiv/Zenodo/alphaXiv publication, release tag, or DOI is
  produced by this artifact change.
