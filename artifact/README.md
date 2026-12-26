# Artifact

SilicaMine is a Lean 4 / Mathlib development: **1365 theorems over 2220
declarations in 105 modules**, nine manuscripts under `papers/`, and an
adversarial audit for every task under `research/tasks/`.

This directory is the evaluation entry point. It does not contain a copy of the
code; it contains the two scripts, the container recipe and the checklist that
tell you what to run and what to expect.

## Requirements

- Linux or macOS, `bash`, `git`, `curl`, Python 3.11+
- ~20 GB of disk (the Mathlib cache is about 7 GB) and 8 GB of RAM
  (16 GB if you also run the sampled-depth checks)
- Network access for the first build (Lean toolchain, Mathlib cache, FloatLib)

The toolchain is pinned in `lean-toolchain` (Lean `v4.36.0`), Mathlib and
FloatLib are pinned in `lake-manifest.json`.

## Two tiers

```bash
bash artifact/quick.sh     # ~10 min cold: cache, three modules, three vacuities, all cross-checks
bash artifact/full.sh      # ~30-60 min: the whole library and every check
```

`quick.sh` fetches the prebuilt Mathlib cache, builds three representative
modules (the RTL-linked FIFO, the FP8 bridge, the softmax sensitivity), runs the
vacuity witnesses of three tasks and all independent cross-checks.  It answers
"is this artifact alive and are the claims what they say they are?".

`full.sh` runs `scripts/verify.sh` (build, `sorry`/`admit` scan, axiom audit),
the paper-count checks, the claims ledger, the wording guard, every cross-check
and one end-to-end adversarial audit (vacuity + mutants).  It answers "is the
whole thing green?".

## Docker

```bash
docker build -f artifact/Dockerfile -t silicamine .
docker run --rm silicamine              # quick tier
docker run --rm silicamine bash artifact/full.sh
```

The image builds the quick tier at image-build time, so `docker run` is fast.

## DOI

This artifact is archived on Zenodo: the `artifact-v1.7` release has DOI
[`10.5281/zenodo.25613983`](https://doi.org/10.5281/zenodo.25613983);
`artifact-v1.7` adds the expanded nine-boundary Paper 9 catalog and three
Scoped Recovery modules (`ScopedLatencyRefines`, `ScopedSramExclusive`,
`ScopedPowerRetained`), the pinned Yosys netlist X-shadows (`YosysNetlistXShadow`,
`PrimFifoXShadow`, `PrimArbiterPpcXShadow`; including the approved #137 W=2
pin-metadata erratum) to Paper 8, the open-drain/asynchronous-handshake/
parametric-crossbar protocol models and the crossbar liveness companion
(`Axi4LiteCrossbarLiveness`) to Paper 3, and the deadline-window
closure-soundness module to Paper 2.  Earlier versions added the
`spec_blindspot` mutation loop, the OpenTitan `prim_fifo_sync` /
`prim_arbiter_ppc` (liveness) / `prim_fifo_async` (CDC) links, the TCB-free
`model_reduce` tactic, the stateful X detector and the final paper-7 text
under the same concept DOI.  Zenodo mints the DOI from the GitHub release, not
from the repository; `.zenodo.json` supplies the metadata and a later release
gets a new version DOI under the same concept.  The archived `artifact-v1.6`
snapshot remains the five-boundary Paper 9 snapshot (972 theorems over 1629
declarations in 90 modules).

## What to look at first

| Question | File |
| --- | --- |
| What is actually proved, and what is not? | `docs/positioning.md` |
| Which theorem belongs to which paper? | `papers/README.md`, `mine_registry.json` |
| What did each task freeze, and how was it audited? | `research/tasks/<task>/{contract.json,G0_novelty.md,audit/}` |
| How is each claim traced to an issue/PR/commit? | `research/memory/claims.jsonl` |
| Where are the papers? | `papers/*/main.tex`, `papers/*/main.pdf` in the release |

## Known limits (read before judging)

- The RTL links are about **models**. For the skid buffer and the FIFO the model
  is a manual transcription (co-simulation is evidence, not proof); the
  Yosys-generated link covers one module at a symbolic width and two more at
  sampled depths. `docs/positioning.md` states this in full.
- Two tasks (`fifo-depth-harness`) use `decide` tables at sampled depths; they
  are labelled as such and never presented as symbolic results.
- The build of `SilicaMine.Spec.FifoDepthLink` peaks at ~4.7 GB; on an 8 GB host
  build it alone before `verify.sh` if the full run is killed.
