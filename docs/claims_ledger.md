# Claims ledger

`research/memory/claims.jsonl` is the machine-readable provenance record for
every task: one JSON object per task, derived from the frozen contract, the G4
audit log, the registry and git, with a few manual fields preserved across
`sync`.

It complements, rather than replaces:

- `research/logs/proof_log.jsonl` — raw audit telemetry;
- `docs/novelty_ledger.md` — human narrative of what is taken vs open;
- `mine_registry.json` — target/module/paper assignment and theorem counts.

## Record

```json
{
  "id": "softmax-l1",
  "issue": 2,
  "novelty": "REFORMALIZATION",
  "module": "SilicaMine.Approx.SoftmaxSensitivity",
  "theorem": "softmax_l1_lipschitz",
  "status": "merged",
  "commit": "24f4736",
  "registry_target": "approx_softmax_l1",
  "paper": "approx-refinement",
  "checks": {"g0": true, "g1": true, "g2": true, "g3": true, "g4": true, "registry": true},
  "g4": {"pass": true, "vacuity_ok": true, "mutants": "3/3"},
  "prior_art": ["rlib/MDP/SoftmaxSmoothness.lean (constant 2)"],
  "tcb": ["real-valued, single-row softmax"],
  "paths": {"g0": "research/tasks/softmax-l1/G0_novelty.md", "contract": "...", "...": "..."}
}
```

Status:

| Status | Meaning |
| --- | --- |
| `in-progress` | contract exists, module not on main |
| `implemented` | module on main, no registry target |
| `merged` | module on main and registered; G4 pass required |
| `killed` | contract records `KILL`/`DUPLICATE` |

`g4` also records the two newer audit channels:

```json
"g4": {"pass": true, "vacuity_ok": true, "mutants": "3/3",
       "independent_mutants": "2/2",
       "crosscheck": {"pass": true, "checks": 52,
                      "script": "scripts/crosscheck/softmax-l1.py"}}
```

`checks.crosscheck` is `null` when the task has no cross-check script; `check`
then only requires that any existing script passed in the latest G4 run.

## Commands

```bash
python3 scripts/claims.py sync          # refresh derived fields, keep manual ones
python3 scripts/claims.py list          # table
python3 scripts/claims.py show <id>     # one record
python3 scripts/claims.py check         # consistency (CI)
python3 scripts/claims.py annotate <id> --issue 2 \
    --prior-art "rlib constant 2" --tcb "real-valued softmax"
```

`sync` is a Scribe step at G5; `annotate` is how a human adds the issue link,
prior art and TCB summary.  CI runs `check`; it does not auto-rewrite the
ledger.

## Wording guard

`scripts/claim_guard.py` is the prose counterpart: it flags RTL over-claims
without a skid/TCB qualifier, "no sorry" claims without an audit reference,
placeholders, and unescaped `\\lean{...}` identifiers.

```bash
python3 scripts/claim_guard.py scan              # warnings, exit 0
python3 scripts/claim_guard.py scan --strict     # CI / review gate
python3 scripts/claim_guard.py pr 12             # PR body + added diff lines
```

Stage 4 reviewers run `claim_guard.py pr <n>`; CI runs `scan --strict`.
