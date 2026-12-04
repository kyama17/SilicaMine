# A/B benchmark and F2 decision (model-reduce-bench, issue #52)

Same four kernel-checked theorem statements, same oleans, same host, three runs per arm, `/usr/bin/time -v`; both arms use the same kernel terminal (`decide +revert`), so the comparison isolates `model_reduce`. Raw data: `data/timing-raw.jsonl`.

| Arm | min user time (s) | min max RSS (KB) |
| --- | ---: | ---: |
| simp+decide | 85.46 | 4824076 |
| model_reduce+cone_eq | 87.49 | 4825236 |

F2 ratio (simp / model_reduce) = **0.977**; run-to-run spread in the simp arm = 4.540 s.

**F2 verdict**: F2 FIRED: no clear gain; contribution downgraded to 'implementation cleanup / 実装上の整理'. Mathlib import dominates each run; this measurement is evidence only and is not a performance claim.
