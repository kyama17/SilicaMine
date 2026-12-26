# papers/silicon-boundary-x

Paper 9 of 9: four-state X at silicon boundaries, with kernel-checked blind
spots and protocol-scoped recovery conditions for two-state latency
refinement.

**alphaXiv preprint (five-boundary version):** [Four-State Uncertainty at Silicon Boundaries](https://www.alphaxiv.org/abs/2612.four-state-silicon-latency-refinement).
The local manuscript is a twelve-module catalog update covering the nine
obstruction boundaries across all seven regions of the repository's boundary
taxonomy plus three Scoped Recovery modules; it is archived in `artifact-v1.7`
and has not been republished on alphaXiv or arXiv.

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

The same frozen models are extended additively by **Scoped Recovery** for
three representative boundaries (`ScopedLatencyRefines`,
`ScopedSramExclusive`, `ScopedPowerRetained`; also **REFORMALIZATION**):

- **Scoped interface** (`ScopedLatencyRefines`): `ScopedLatencyRefines P obs
  epsilon l C F` restricts the frozen universal input quantifier to protocol
  streams `P`; conservativity `scopedLatencyRefines_unrestricted_iff`,
  transport `latencyRefines_to_scopedLatencyRefines`, contravariant protocol
  monotonicity `scopedLatencyRefines_mono_protocol` (`P subset Q` implies
  `Scoped Q -> Scoped P`; reversed orientation is refuted by concrete
  counterexamples in the SRAM and power modules), and error monotonicity
  `scopedLatencyRefines_mono_error`.
- **Reset-synchronizer clean release** (`ScopedLatencyRefines`):
  `resetSync_scoped_clean_release_latencyRefines` gives positive zero-error
  recovery under `ResetSyncCleanProtocol` (`arstN = .one`, `nearEdge =
  false`, known `din`); the nearEdge-only, arstN-only, and din-only witness
  streams give clause-wise necessity
  (`resetSync_drops_nearEdge_counterexample`,
  `resetSync_drops_arst_counterexample`,
  `resetSync_drops_din_counterexample`) and the headline
  `resetSync_scoped_clean_release_and_nearEdge_sharpness` pairs recovery with
  nearEdge sharpness.
- **SRAM R/W-exclusive recovery** (`ScopedSramExclusive`):
  `mem_scoped_exclusive_latencyRefines` proves positive zero-error recovery
  under `SramExclusiveKnownProtocol` (no same-address read/write collision and
  known write data), with multi-cycle invariant
  `mem_scoped_exclusive_run_invariant`; dropping exclusivity admits the frozen
  `memCollisionStream` and dropping known data admits `memUnknownDinStream`
  (`mem_scoped_drops_exclusivity_counterexample`,
  `mem_scoped_drops_known_din_counterexample`).
- **Power-retention retained-only recovery** (`ScopedPowerRetained`):
  `power_scoped_retained_latencyRefines` proves positive zero-error recovery
  under `PowerRetainedReadProtocol` (`save` keeps target cell `j`, known
  `din`), with target invariant `PowerTargetInv` and multi-cycle
  `powerScoped_retained_run_invariant`; dropping the keep clause admits
  `powerLostStream` and dropping known data admits `powerUnknownDinStream`
  (`power_scoped_drops_keep_counterexample`,
  `power_scoped_drops_known_din_counterexample`).

The frozen observer caveat applies to all three: `xTopObs` checks `.top`
absence (detector `.top` vs known/flag-clear), **not** equality of known 0/1
data values.  Both sides observe 0 under every positive theorem, so the
latency shift `l` is arbitrary but observationally degenerate; concrete
witnesses `mem_scoped_observer_value_mismatch` and
`power_scoped_observer_value_mismatch` exhibit known-value disagreement with
both observations 0.

## Counts and audit

This paper owns **12 modules, 194 theorems and 335 declarations** (plus 27
helper `lemma` declarations: 21 in `XBusArbiter`, 2 in `ScopedSramExclusive`,
and 4 in `ScopedPowerRetained`).  The raw index theorem count includes 10
private helper theorem declarations in `ScopedLatencyRefines`, and its 25
`theorem` entries for `ScopedPowerRetained` include one pre-existing
block-comment regex match (the contracts expose 24 theorem statements); the
dashboard parser strips comments and reports 220 theorem-plus-lemma entries
for this paper:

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
| `SilicaMine.Spec.ScopedLatencyRefines` | 29 | 0 | 43 |
| `SilicaMine.Spec.ScopedSramExclusive` | 24 | 2 | 36 |
| `SilicaMine.Spec.ScopedPowerRetained` | 25 | 4 | 42 |
| **Total** | **194** | **27** | **335** |

The corpus snapshot is **1365 theorems among 2220 declarations over 105 Lean
modules** (94 registry targets).  `bash scripts/verify.sh` exits 0 with no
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
| `scoped-reset-sync` | `ScopedLatencyRefines` | 11/11 | 3/3 | 22,126 checks |
| `scoped-sram-exclusive` | `ScopedSramExclusive` | 9/9 | 2/2 | 560 checks |
| `scoped-power-retained` | `ScopedPowerRetained` | 10/10 | 2/2 | 694 checks |
| **Total** | **12 tasks** | **75/75** | **21/21** | **33,132 checks** |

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
(9 + 7 + 7 + 9 + 15 + 9 + 12 + 15 + 33 + 29 + 24 + 25 = 194).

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
- All nine catalog headline results are impossibility statements; no general
  repair theorem is claimed.  The failed timing repair premise is recorded as
  unsatisfiable, not as a vacuous theorem.  The three Scoped Recovery modules
  add positive zero-error recovery only for three representative boundaries
  (reset-synchronizer clean release, SRAM R/W exclusion with known write
  data, and power-domain retained-only operation with known data) under their
  explicit protocols, with clause-wise necessity witnesses; recovery for the
  other six catalog boundaries is not claimed.
- The frozen observer `xTopObs` checks `.top` absence rather than equality of
  known 0/1 data values; no new observer, real pipeline latency equality,
  cycle-cost equality, or analog retention/timing physics is claimed.
- R-W collision ownership stays with the collision task; the uninitialised
  task does not re-claim collision.  The scoped SRAM and power modules keep the
  frozen uninitialised-SRAM and reset-seeded boundaries distinct via
  separation witnesses.
- The twelve-module catalog (nine obstruction boundaries plus three Scoped
  Recovery modules) is archived in `artifact-v1.7` (DOI
  `10.5281/zenodo.25613983`), while the five-boundary alphaXiv preprint
  remains as published and has not been republished on alphaXiv or arXiv.
  The archived `artifact-v1.6` snapshot remains the earlier five-boundary
  release.
