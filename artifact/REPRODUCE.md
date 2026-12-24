# Reproducing the artifact

Every command below is what the evaluation scripts run. Timings are from a
4-vCPU / 7.6 GB Linux host and a 2-vCPU Colab CPU runtime; a 16 GB host is
faster because it does not swap.

## 0. Pin

```bash
git clone https://github.com/kyama17/SilicaMine
cd SilicaMine
git checkout <artifact-tag>        # e.g. artifact-v1.7
cat lean-toolchain                 # leanprover/lean4:v4.36.0
python3 - <<'EOF'
import json
m = json.load(open("lake-manifest.json"))
for p in m["packages"]:
    if p.get("name") in ("mathlib", "floatlib"):
        print(p["name"], p.get("rev"))
EOF
```

Expected: `mathlib fc4f59e5…`, `floatlib 9770340…` (FloatLib v4.2.0, MIT).
`artifact/manifest.json` records the commit whose content it hashes (the commit
just before the tag), the counts and the hashes of the index, the ledger, the
registry and the manifest itself.

## 1. Quick tier (~10 min cold, ~1 min warm)

```bash
bash artifact/quick.sh
```

Expected last line:

```
PASS: quick tier (3 modules, 3 vacuities, 40 cross-checks)
```

It fetches the Mathlib cache (`lake exe cache get`, ~7 GB), builds
`SilicaMine.Spec.RtlSyncFifo`, `SilicaMine.Approx.FP8Bridge`,
`SilicaMine.Approx.SoftmaxSensitivity`, elaborates three vacuity witnesses, and
runs every independent cross-check (the exact-rational re-implementations of the
numeric claims).

## 2. Full tier (~30-60 min)

```bash
bash artifact/full.sh
```

Expected last line: `PASS: full tier`. It runs the whole build, the
`sorry`/`admit` scan, the axiom audit, the paper counts, the claims ledger, the
wording guard, all cross-checks, and one end-to-end adversarial audit
(`research/tasks/softmax-l1`: vacuity plus five mutants, two of them written by
a reviewer from the contract alone).

## 3. What "green" means

| Check | Command | What a failure means |
| --- | --- | --- |
| Build | `lake build` | a proof does not compile |
| No holes | `grep -rnE '\b(sorry\|admit)\b' SilicaMine/` | a proof is unfinished |
| Axioms | `lake env lean scripts/check_axioms.lean` | a theorem depends on something outside `[propext, Classical.choice, Quot.sound]` |
| Counts | `papers/check_papers.py`, `scripts/check_counts.py --strict` | a paper quotes a stale number |
| Claims | `scripts/claims.py check` | the ledger disagrees with the tasks |
| Wording | `scripts/claim_guard.py scan --strict` | an over-claim in prose |
| Cross-checks | `scripts/crosscheck/*.py` | the numeric model and the proof disagree |
| Audit | `scripts/audit_runner.py research/tasks/<task>` | the statement is vacuous or a mutant survives |

## Troubleshooting

- **`lake exe cache get` fails**: check network access to the Mathlib cache; a
  full from-source Mathlib build is possible but takes hours.
- **FloatLib fetch fails**: the rev is pinned in `lake-manifest.json`; fetch it
  from <https://github.com/lean-dojo/FloatLib> at `9770340…`. Do not transcribe
  its definitions into `SilicaMine/` — the bridge must stay a proof about the
  external definition.
- **The full build is killed (OOM)**: `SilicaMine.Spec.FifoDepthLink` peaks at
  ~4.7 GB (`decide` over 2048 states). Build it alone first
  (`lake build SilicaMine.Spec.FifoDepthLink`), then rerun `verify.sh`.
- **A cross-check fails**: it is a *second* implementation; a disagreement means
  either the Lean model or the prose claim is wrong. Do not "fix" the
  cross-check without reading both.
