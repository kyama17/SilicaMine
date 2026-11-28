# SilicaMineBench

`SilicaMineBench` turns compact JSON specifications of quantitative-error
theorems into two executable checks per spec:

1. **Vacuity** - a witness file must compile with `lake env lean` (exit 0),
   showing the hypotheses are satisfiable and the theorem instantiates to a
   non-trivial fact.
2. **Mutation adequacy** - each semantic mutant (a plausible broken version of
   the datapath or of the specification) must be *rejected* by Lean
   (exit != 0).  A mutant that still typechecks means the specification is too
   weak to distinguish the real implementation from the bug.

Every spec is also bound to `research/memory/lemma_index.json`: the declared
`theorem` must exist there with `kind: "theorem"` and the declared `module`
must match the indexed module, so a spec cannot silently point at a theorem
that was renamed or moved.

The harness generalizes `scripts/audit_runner.py` (Phase 4 / Gate G4) from one
hand-written `research/tasks/<id>/audit/` directory to an arbitrary corpus of
JSON specs.

## Gate

From the repository root:

```bash
cd /home/yamamoto/SilicaMine
export PATH="$HOME/.elan/bin:$PATH"
python3 bench/run_bench.py
```

Expected tail (wall times are machine-dependent):

```
spec              vacuity  mutants  index  wall    result
----------------  -------  -------  -----  ------  ------
arith-multiplier  OK       3/3      ok     11.69s  PASS
bv-decide-bridge  OK       2/2      ok     8.78s   PASS
mxfp8-block-dot   OK       1/1      ok     11.71s  PASS

specs: 3/3 PASS  vacuity: 3/3  mutants: 6/6 killed
summary: bench/results/summary.json
```

Exit code is `0` only when every vacuity witness compiles and every mutant is
killed.

## Corpus

| spec | module | theorem | vacuity | mutants |
| --- | --- | --- | :---: | :---: |
| `mxfp8-block-dot` | `SilicaMine.Approx.MXFP8` | `mxBlockDot_eq_factored` | 2 (1 copied, 1 inline) | 1/1 |
| `bv-decide-bridge` | `SilicaMine.Spec.BVDecideBridge` | `rca_bv_decide_16` | 1 (copied) | 2/2 |
| `arith-multiplier` | `SilicaMine.Arithmetic.Multiplier` | `mul_toNat` | 1 (copied) | 3/3 |

The corpus reproduces the artifact's G4 results: `mxfp8-block-dot` 1/1,
`bv-decide-bridge` 2/2, `arith-multiplier` 3/3 mutants killed, with all
vacuity witnesses compiling.

## Usage

```bash
python3 bench/run_bench.py                 # all specs, table, summary.json
python3 bench/run_bench.py --spec mxfp8-block-dot
python3 bench/run_bench.py --json          # print only the summary object
python3 bench/run_bench.py --verbose       # per-case pass/kill lines
python3 bench/run_bench.py --keep          # keep bench/results/<spec>/*.lean
python3 bench/run_bench.py --timeout 900   # per-file Lean timeout (seconds)
```

Paths are resolved from `run_bench.py` (`Path(__file__).resolve().parent`), and
`lake env lean` always runs with the repository root as its working directory,
so the harness can be called from anywhere.  Only the Python standard library
is used.

## Layout

```
bench/
  README.md
  run_bench.py
  specs/
    mxfp8-block-dot.json
    bv-decide-bridge.json
    arith-multiplier.json
  results/                     # generated (Lean witnesses ignored, sample summary kept)
    summary.json
  .gitignore
```

Each run creates `bench/results/<spec-id>/` for the generated `.lean` files and
deletes them afterwards unless `--keep` is given.  `bench/results/summary.json`
is always (re)written: it holds per-case exit codes, wall times, the exact
`lake env lean` command, a bounded output tail, and the indexed signature.

## Spec schema

Required keys: `id`, `module`, `theorem`, `nl_spec`, `vacuity`, `mutants`.
`nl_spec` must be a non-empty natural-language statement (at least 30
characters), mirroring the contract lint in `scripts/audit_runner.py`.

### Vacuity cases

Each entry is either an inline `snippet` or a `source` file:

```json
"vacuity": [
  {
    "name": "concrete_product",
    "snippet": "open SilicaMine.Arithmetic\n\nexample : (mul 4 3#4 5#4).toNat = 15 := by decide"
  },
  {
    "name": "artifact_witness",
    "source": "research/tasks/arith-multiplier/audit/vacuity.lean"
  }
]
```

* `snippet` is raw Lean code placed after `import <module>`; it should contain
  one or more `example` proofs.
* `source` is a path to a fragment file.  Relative paths are resolved against
  the repository root first, then `bench/specs/`, then
  `bench/specs/<spec-id>/`.  The file text is copied verbatim after an
  `import <module>` header (a duplicate import of the same module is legal).

### Mutants

Each entry needs an `id`, a short `claim` (documentation, or the Lean
proposition for the claim+tactic form), and one body.  The three supported
forms are:

1. **Copied fragment** (what the initial corpus uses):

   ```json
   {"id": "mutant_dropped_scale", "claim": "Human-readable bug summary.",
    "source": "research/tasks/mxfp8-block-dot/audit/mutants/mutant_dropped_scale.lean"}
   ```

2. **Inline fragment** - the exact Lean code of the broken definition plus the
   claim to refute:

   ```json
   {"id": "inline_halved", "claim": "Rejected by `decide`.",
    "fragment": "open SilicaMine.Arithmetic\n\ndef buggyMul ...\n\ntheorem mutant_inline_halved : ... := by\n  decide"}
   ```

3. **Claim + tactic** - the harness synthesizes
   `theorem mutant_<id> : <claim> := by <tactic>`, with an optional `prelude`
   (for `open` / helper definitions):

   ```json
   {"id": "inline_halved",
    "claim": "mul 4 3#4 5#4 = BitVec.ofNat 8 (3 * (5 / 2))",
    "tactic": "decide",
    "prelude": "open SilicaMine.Arithmetic"}
   ```

The `claim` string on source/fragment mutants is documentation only; the Lean
claim being refuted is whatever the fragment states.  For claim+tactic mutants,
`claim` is the Lean proposition itself.

### Minimal new spec (no hand-written directory)

Create `bench/specs/my-spec.json`; nothing else is needed:

```json
{
  "id": "my-spec",
  "module": "SilicaMine.Arithmetic.Multiplier",
  "theorem": "mul_toNat",
  "nl_spec": "For all widths W the 2W-bit shift-add product reads back exactly as a.toNat * b.toNat.",
  "vacuity": [
    {"name": "concrete", "snippet": "open SilicaMine.Arithmetic\n\nexample : (mul 4 3#4 5#4).toNat = 15 := by decide"}
  ],
  "mutants": [
    {"id": "halved", "claim": "mul 4 3#4 5#4 = BitVec.ofNat 8 (3 * (5 / 2))",
     "tactic": "decide", "prelude": "open SilicaMine.Arithmetic"}
  ]
}
```

## How cases are judged

* **Vacuity passes** when the generated file's `lake env lean` exit code is 0.
  Timeouts and missing/unreadable sources count as failures.
* **A mutant is killed** when the generated file's exit code is non-zero.
  Timeouts are *not* counted as killed (they are reported with a note and make
  the gate fail); a hang is not evidence that the specification rejects the
  bug.
* **Index binding fails** when the theorem is absent from
  `research/memory/lemma_index.json`, is not a theorem, or its module differs
  from the spec's `module`.
* Any lint error (missing key, too-short `nl_spec`, malformed case) fails the
  spec before Lean is invoked.

## Notes and limitations

* Generated files live under `bench/results/`, never under `SilicaMine/`, so no
  build artifacts or unfinished proofs can leak into the package.
* Each case is a fresh `lake env lean` process; import/olean loading costs
  roughly 3 s per case on the reference machine and dominates these wall
  times.  The measured time is reported, not asserted.
* "Killed" is exit-code based: a mutant that fails to parse is also rejected,
  which is not evidence of semantic discrimination.  Always read
  `first_error` / `output_tail` in `bench/results/summary.json` for a new
  mutant, and write mutants that elaborate up to the intended refutation.
* The harness reuses the audited artifacts under `research/tasks/<id>/audit/`
  by reference.  Copying the same fragments into `bench/specs/<id>/` is
  supported if a self-contained corpus is preferred.
* See [`docs/silicamine_bench.md`](../docs/silicamine_bench.md) for the design
  rationale and the full result summary.
