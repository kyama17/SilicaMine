# papers/silicon-boundary-x

Paper 9 of 9: four-state X at silicon boundaries, with kernel-checked blind
spots for two-state latency refinement.

**alphaXiv preprint:** [Four-State Uncertainty at Silicon Boundaries](https://www.alphaxiv.org/abs/2612.four-state-silicon-latency-refinement)

## Summary

Two-state latency proofs fail at hardware boundaries that generate four-state
`X`.  This paper isolates five boundary mechanisms as separate Lean 4 state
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

All five are additive artifact extensions classified as **REFORMALIZATION**
(no mathematical novelty claim).

## Counts and audit

This paper owns **5 modules, 47 theorems and 75 declarations**:

| Module | Theorems | Declarations |
| --- | ---: | ---: |
| `SilicaMine.Spec.XStickyLatency` | 9 | 15 |
| `SilicaMine.Spec.XResetSticky` | 7 | 8 |
| `SilicaMine.Spec.XSramCollision` | 7 | 13 |
| `SilicaMine.Spec.XSramUninit` | 9 | 12 |
| `SilicaMine.Spec.XPowerRetention` | 15 | 27 |
| **Total** | **47** | **75** |

The corpus snapshot is **972 theorems among 1,629 declarations over 90 Lean
modules**.  `bash scripts/verify.sh` exits 0 with no `sorry`, `admit`, or
custom axiom.  Each task's G4 audit compiles a vacuity witness, kills all
implementer and independent reviewer mutants, passes its exact-arithmetic
cross-check, and stays inside `[propext, Classical.choice, Quot.sound]`:

| Task | Module | Mutants | Independent | Cross-check |
| --- | --- | ---: | ---: | ---: |
| `x-timing-latency` | `XStickyLatency` | 4/4 | 1/1 | 74 checks |
| `x-reset-sticky` | `XResetSticky` | 4/4 | 1/1 | 983 checks |
| `x-sram-collision` | `XSramCollision` | 4/4 | 1/1 | 75 checks |
| `x-sram-uninit` | `XSramUninit` | 4/4 | 1/1 | 103 checks |
| `x-power-retention` | `XPowerRetention` | 4/4 | 1/1 | 192 checks |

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
the per-module theorem counts (9 + 7 + 7 + 9 + 15 = 47).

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
  UPF/IEEE-1801 parser, leakage, IR drop, or retention-time physics.
- The five headline results are impossibility statements; no general repair
  theorem is claimed.  The failed timing repair premise is recorded as
  unsatisfiable, not as a vacuous theorem.
- R-W collision ownership stays with the collision task; the uninitialised
  task does not re-claim collision.
- No arXiv/Zenodo submission or new journal version is produced by this
  artifact change.
