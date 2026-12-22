# Pre-submission review -- Paper 9 (`silicon-boundary-x`)

This is an **anticipated-review triage**, not a response to actual peer
reviews.  No real reviews or scores have been received.  It applies the
`academic-rebuttal` skill (TobiasLee/Rebuttal-Skill) in pre-submission mode:
surface likely reviewer concerns, separate decision-critical issues from minor
ones, and make concrete manuscript changes before submission.

## A. Scope and claim map

- Target venue: FMCAD / ICCAD / DATE (venue policy on generative assistance
  would need to be checked before any actual rebuttal use).
- Claimed problem: two-state latency refinement misses four-state `X` at
  silicon boundaries.
- Main contribution: nine kernel-checked boundary models covering all seven
  taxonomy regions (timing, reset release, SRAM collision, SRAM uninitialised,
  power retention, bus arbitration/backpressure, DFT scan, clock
  gating/glitch, reset synchronizer) with boundary-specific persistence
  invariants and sub-unity `LatencyRefines` obstructions, plus Scoped Recovery
  for three representative boundaries (reset-synchronizer clean release,
  SRAM R/W-exclusive plus known write data, and power retention retained-only
  plus known din) with clause-wise necessity witnesses (194 theorems, 12
  modules).  The frozen `xTopObs` checks `.top` absence, not known 0/1 data
  equality.
- Claimed novelty: REFORMALIZATION artifact/library extension; no mathematical
  novelty claim.
- Acceptance-critical claim: the boundary mechanisms are genuinely distinct
  proof obligations, not one template with renamed variables, and the artifact
  is reproducible and honestly scoped.

## B. Anticipated concern matrix

| ID | Likely reviewer surface comment | Underlying concern | Severity | Evidence already available | Response mode |
| --- | --- | --- | --- | --- | --- |
| C1 | "All nine results are the same gap-one impossibility pattern." | Is the contribution more than a template? | MAJOR | Nine distinct state machines and persistence proofs plus three scoped recovery protocols; state-separation comparison tables in Sec. IV-VI; distinct independent mutants (75 mutants, 21 reviewer-authored) and twelve cross-checks | CLARIFICATION + MANUSCRIPT_REVISION |
| C2 | "This is only a proof artifact; where is the evaluation against related tools?" | Significance and empirical grounding | MAJOR | Artifact-only scope is explicit; G4 audit, vacuity, mutants, exact cross-checks, and reproducible checks are documented | CLAIM_NARROWING + LIMITATION |
| C3 | "Related-work search appears bounded, not a systematic survey." | Completeness of prior-art positioning | MODERATE | G0 query logs with live APIs; explicit bounded-negative caveat; cited non-Lean SRAM/power work | EXISTING_EVIDENCE + CLARIFICATION |
| C4 | "Do the impossibility theorems really rule out arbitrary two-state refinement?" | Scope of the negative claim | MAJOR | Theorems are stated against frozen `LatencyRefines`, `xTopObs`, and transported ideals | CLAIM_NARROWING |
| C5 | "Some bibliographic metadata or proof-purity wording looks imprecise." | Artifact integrity / overclaim | MODERATE | Live Crossref/arXiv checks; `check_papers.py`, `claims.py check`, `verify.sh` | CORRECTION |
| C6 | "Can the results be reproduced without the author's laptop?" | Reproducibility | MINOR | CI paper build and verify, repository commands, committed lemma index and proof log | CLARIFICATION |
| C7 | "The alphaXiv preprint only has five boundaries; is this a new external publication?" | Version and scope honesty | MODERATE | Local manuscript is a twelve-module catalog update (nine boundaries plus three Scoped Recovery modules); preprint link is labelled five-boundary; Limitations states it is not externally republished and artifact-v1.6 remains the archived release | CLAIM_NARROWING |

## C. Concern-to-evidence map

- **C1**: `papers/silicon-boundary-x/main.tex` Sec. IV and the per-boundary
  definitions in `SilicaMine/Spec/{XStickyLatency,XResetSticky,XSramCollision,XSramUninit,XPowerRetention,XBusArbiter,XDftScan,XClockGate,XResetSync}.lean`;
  distinct G4 mutants/cross-checks in each task directory (75 mutants, 33,132
  exact-arithmetic assertions including the three scoped tasks).
- **C2**: `research/logs/proof_log.jsonl`, `papers/silicon-boundary-x/README.md`,
  and the explicit artifact-only scope in Sec. VII.
- **C3**: `research/tasks/*/G0_novelty.md` and the bounded-negative caveat in
  the manuscript; this is a library artifact, not a survey paper.
- **C4**: frozen contract statements and `scripts/check_axioms.lean`; already
  scoped in Sec. I and Sec. VII.
- **C5**: all cited DOIs and page data were checked against Crossref/arXiv;
  no `sorry`/`admit`/`native_decide`/`bv_decide` or custom axiom is present;
  finite kernel `decide` is limited to the `powerLostStream` and
  `grantUnknownB` definitions and three fixed-size `Fin 2` witness steps in
  `bus_x_nonvacuous` and `resetSync_nonvacuous`.
- **C6**: `.github/workflows/paper.yml` and `ci.yml`; consistency commands
  pass locally.

## D. Prioritized revision plan

| Priority | Concern | Action | Status |
| --- | --- | --- | --- |
| P0 | C1 | Keep the comparison section and explicitly list the distinct persistence mechanism per boundary; avoid claiming one universal impossibility theorem | already present; expanded to nine-boundary state-separation and audit tables |
| P0 | C7 | Keep the five-boundary preprint link labelled and state that the twelve-module catalog is not externally republished | **implemented** in Sec. VII and the READMEs |
| P0 | C4 | State that results are relative to frozen `LatencyRefines`, `xTopObs`, and ideal stream specifications | **implemented** in Sec. VII |
| P0 | C5 | Correct Crossref page/author metadata and state the finite kernel `decide` uses precisely | **implemented** in `references.bib` and Sec. V (overbroad no-`decide` wording replaced by explicit enumeration) |
| P0 | C2 | Explicitly state no benchmark comparison and bounded prior-art screening | **implemented** in Sec. VII |
| P1 | C3 | Add more related-work rows if a real reviewer requests them; keep bounded-negative caveat | deferred until actual reviews |
| P2 | C6 | Add a local PDF artifact link if a venue-facing artifact link is needed | deferred; CI artifact already exists |
| P3 | -- | New positive recovery (Scoped Recovery) theorems | **implemented** for three representative boundaries in Sec. VI with clause-wise necessity witnesses; no general repair theorem or known-value observer claimed |

## E. Integrity checklist

- No real reviewer quote, score, or intent is fabricated here; all concerns are
  explicitly labeled as anticipated.
- No experimental value, citation, or manuscript location was invented: fixed
  bibliographic entries come from live Crossref metadata.
- Venue policy on generative assistance was not bypassed; this file is
  pre-submission author-review material, not a rebuttal.
