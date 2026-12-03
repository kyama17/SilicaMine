# Blueprint — curiosity-blindspot (issue #48)

## Claim

A closed, reproducible loop detects specification blind spots of the pinned
OpenTitan `prim_fifo_sync` Lean spec and repairs them with kernel-checked
abstract theorems.  REFORMALIZATION of a workflow/artifact, with a narrow NEW
integration (no prior work closes all six edges).

## Frozen inputs

| Item | Pin |
| --- | --- |
| RTL | OpenTitan `d1ab82dc…`, `Depth=2 Width=8 Pass=0 Secure=0 NeverClears=0` |
| JSON | Yosys 0.71+164, SHA `7be1fd1f…`, 49 cells |
| Lean | `Gen.PrimFifoD2`, `YosysPrimFifo`, `RtlSyncFifo` (hashes in contract) |
| Toolchain | Lean v4.36.0, Mathlib `fc4f59e5…` |

## Lemma DAG (leaf first)

```
B0  baseline netlist satisfies the frozen spec mirror
 ├── B1  deterministic mutant catalogue (17 operators) + SHA manifest
 ├── B2  differential filter: (m, tau) with Sim(R) != Sim(m)
 │    └── B3  survival filter: m still satisfies every exposed theorem
 │         ├── B4  curiosity score (mutant) + ranking
 │         │    └── B5  candidate theorem templates + C_spec
 │         │         └── B6  cone definition gFull / gDepth
 │         │              ├── B7  primFifo_full_o_iff_count_eq_two
 │         │              ├── B8  primFifo_depth_o_eq_count
 │         │              └── B9  primFifo_full_o_iff_abstract_full
 │         └── B10 audit: mutant killed by new theorem, vacuity at empty/full
 └── B11 crosscheck: independent score arithmetic + ranking order
```

## Phases and exits

| Phase | Exit |
| --- | --- |
| P0 mutate | 17 valid mutant JSONs, manifest SHA-256 recorded |
| P1 filter | baseline mirror holds; every survivor has a reachable witness |
| P2 score | exact rational scores, ranking reproducible twice |
| P3 synthesize | candidate theorem statement + witness + complexity, no weakening |
| P4 prove | `lake env lean` 0, axioms within whitelist, no `sorry`/`admit` |
| P5 audit | `audit_runner` PASS, 3/3 mutants killed (≥1 independent), crosscheck PASS |
| P6 integrate | import in `SilicaMine.lean`, registry target, index, claims, paper section |

## Failure modes / fallbacks

- Mutant JSON unevaluable → drop from manifest with reason; never count as survivor.
- Survivor only on unreachable states (`underRst=1` or `w=r+3`) → tag `unreachable_only`, not a win.
- Survivor only in documented raw ports → tag `known`; still emitted, novelty halved.
- Candidate theorem not provable within budget → record negative result in `notes.md`; do not weaken.
- Emitter cone law changes → freeze new JSON and re-run P0 from scratch.
