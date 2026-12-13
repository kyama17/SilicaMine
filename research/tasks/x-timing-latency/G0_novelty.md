# G0 novelty check: `x-timing-latency` — stateful X × timing / cycle-cost (issue #73, candidate 4)

- **Task id**: `x-timing-latency` (issue [#73](https://github.com/kyama17/SilicaMine/issues/73), candidate 4)
- **Date**: 2026-12-12 (Stage 1 survey 2026-12-12; Stage 0 candidates 2026-12-11/12)
- **Source**: full `gh issue view 73 --comments` — Stage 0 four-candidate scan + Stage 1 PASS survey.
- **Public claim (one sentence)**: connect the already-verified reset-free, width-generic **stateful X carrier** to the frozen `LatencyRefines` / `CostRefines` relations and prove a kernel-checked **blind-spot ∧ repair pair** — sticky X makes a sub-unity (`ε < 1`) latency claim impossible on an adversarial stream, and an explicit **X-default** premise recovers it — as an additive Lean artifact, **not** full Verilog X semantics.
- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, no external tools. New module (Stage 3): `SilicaMine/Spec/XStickyLatency.lean`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE.** The nine prior-art abs checks and 17 queries found X-carriers, WCET gates and liveness certificates separately, but **no mechanised `X × timing/cycle-cost` blind-spot ∧ repair theorem**. The exact target `xSticky_blocks_latencyRefines` does not exist locally or externally. |
| **Classification** | **REFORMALIZATION / artifact extension** (of `spec_stateful_x_detector`, `x-stateful-width`, `deadline-policy`/`rtl-cost`, `yosys-netlist-xshadow`). **No mathematical novelty claimed.** |
| **Value statement** | Value is the *certainty* that the pair closes additively over frozen definitions — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Sticky X carrier + X-free ideal `StreamSpec` refutes `LatencyRefines` for every `ε < 1`; an explicit X-default premise restores it — kernel-checked, with no new pin and no full Verilog semantics." |
| **`mine_map.py check "xSticky_blocks_latencyRefines" --external`** | **`CLEAR_TO_MINE` (exit 0)**, measured 2026-12-12 in this session: "No existing proof or active worktree conflict found. Clear to mine!" NL-family names return `SIMILAR_EXISTS` (12) for reusable targets only; no `ALREADY_MINED` / `IN_PROGRESS`. |
| **Proceed to stage 3?** | **Yes** for the impossibility core. The repair half is **CONDITIONAL** (§8 feasibility decision node) and carries a kill branch. |

**Abort-as-DUPLICATE rule:** abort only if a live re-check finds the *exact* blind-spot∧repair theorem (sticky-X carrier + X-free spec + ε<1 impossibility + explicit X-default recovery, mechanised). None was found.

## 2. Exact query log (verbatim counts from Stage 0 / Stage 1, dates 2026-12-11 → 2026-12-12)

| # | Query / source | Surface | Hits | Status |
| --- | --- | --- | --- | --- |
| 1 | `hw` | OpenAlex keyword prefix (Stage 0) | 20 | VERIFIED (count recorded) |
| 2 | `rtlv` | OpenAlex keyword prefix | 20 | VERIFIED |
| 3 | `timing` | OpenAlex keyword prefix | 20 | VERIFIED |
| 4 | `rtl` | OpenAlex keyword prefix | 3 | VERIFIED |
| 5 | `x` | OpenAlex keyword prefix | 0 | VERIFIED (bounded zero-hit) |
| 6 | `audit` | OpenAlex keyword prefix | 2 | VERIFIED |
| 7 | `agent` | OpenAlex keyword prefix | 3 | VERIFIED |
| 8 | `liveness verification` | added Stage 0 query | 20 | VERIFIED |
| 9 | `cycle cost verification` | added Stage 0 query | 20 | VERIFIED |
| 10 | `formal specification hardware` | added Stage 0 query | 20 | VERIFIED |
| 11 | `mutation hardware` | added Stage 0 query | 20 | VERIFIED |
| 12 | `X propagation timing` | added Stage 1 query | 20 | VERIFIED |
| 13 | `four state latency` | added Stage 1 query | 20 | VERIFIED |
| 14 | `unknown bit timing verification` | added Stage 1 query | 3 | VERIFIED |
| 15 | `X default verification` | added Stage 1 query | 20 | VERIFIED |
| 16 | `stateful X latency` | added Stage 1 query | 20 | VERIFIED |
| 17 | `X sticky timing` | added Stage 1 query | 11 | VERIFIED |

Skip / fallback record: OpenAlex `agent_search` → `E_NO_RESULTS` / 429 (quota `0.0937/0.1 USD`), so each candidate was checked on arXiv abs pages via `arxiv_helper`; Semantic Scholar primary → `E_CONFIG` (**no API key**), no cross-check. OpenAlex 429 later resolved via batch DOI filter **7/7**. **Total 17 queries → zero X×timing formal handle in the queried scope.** Zero-hit is bounded evidence, not a completeness proof (§8).

Abs URLs verified 2026-12-11/12:
`https://arxiv.org/abs/2612.05161`, `https://arxiv.org/abs/2612.16515`, `https://arxiv.org/abs/2612.16181`, `https://arxiv.org/abs/2612.15219`, `https://arxiv.org/abs/2608.12635`, `https://arxiv.org/abs/2612.14358`, `https://arxiv.org/abs/2612.17179`, plus Crossref DOI batch for the seven DOI-bearing records.

## 3. API-verified prior-art table (Stage 1, 2026-12-12)

| Work | Date / authors | Relation to X × timing | Status |
| --- | --- | --- | --- |
| InFormal `2612.05161` | v1 12/03, v2 12/06; Mayur Kubavat | 4-state verdict contract (proven/cex/vacuous/not-modeled); HTML §III-A uses **2-state semantics** with X/Z read as new inputs; X-propagation app is "follow-up work". **No timing theorem.** | VERIFIED (abs + HTML + OpenAlex DOI batch) |
| OptiLean `2612.16515` | 12/10; Arnold, Girelli, Amaudruz, Andri, Cavigelli | Trusted Lean gate + hierarchical contracts, completion-time bounds `Bc`/`Bs`; C2 is a register **bit flip — no X carrier**; variable memory latency is future work. | VERIFIED |
| Vigil `2612.16181` | 12/10; Ke / Liang / Li / Li | Certificate calculus + bit-vector ranking + one-step SMT for liveness. **Neither X nor a cost index.** | VERIFIED |
| Diffo `2612.15219` | 12/09 | External faithfulness / transfer problem; audit rationale only. | VERIFIED |
| GateTruth `2608.12635` | 2026-08 | Mutation-kill gate; no X-timing object. | VERIFIED |
| Closure soundness `2612.14358` | 12/09; Veni Mohan | Revealing-bin rate / 2QBF robust-kill; simulation/post-training. | VERIFIED |
| CheckmateRTL `2612.17179` | 12/10; DATE 2027 | Netlist mutant checking; **now OpenAlex-indexed `W7250368044`**, radar `exists:false` is stale. No kernel-checked X×timing. | VERIFIED (abs) / radar marker corrected |

Local prior art (all API-verified, all reused as **inputs**, none is the target):

| Local item | What it supplies | Why not the target |
| --- | --- | --- |
| #53 `stateful-x-detector` | 1-bit `xStep`/`xRun`/`xDet` + 10 theorems | No time-indexed refinement relation |
| #67 `x-stateful-width` | `xSticky_until_clear_width`, `xTaintCountW_pos_of_x`, `∀ W` detector | No `LatencyRefines` / cost gap |
| #70 `yosys-netlist-xshadow` | pinned netlist X-shadow, cell-level taint | No timing/cycle-cost claim; netlist-specific |
| #27 `deadline-policy` / `rtl-cost` | `LatencyRefines`, `CostRefines`, `axi_write_no_const_latency`, `axi_write_costRefines` | No X carrier / X-default premise |
| #72 external faithfulness | reverse-translation audit rationale | External, not kernel-checked X×timing |

## 4. Classification and one-sentence public claim

**REFORMALIZATION (artifact extension), NOT DUPLICATE.** The contribution is a checked *pair* in a new module: a gap-1 impossibility derived from the sticky-X carrier against an X-free ideal spec, and a recovery theorem under an explicit X-default premise. Public claim: *"A reset-free sticky X carrier refutes every `ε < 1` `LatencyRefines` claim against an X-free ideal, and an explicit X-default premise restores sub-unity refinement — proved additively in Lean over the frozen detector and refinement APIs."*

## 5. Falsifier / kill criteria (frozen at Stage 1)

- **Primary:** `xDet_sound` alone already yields the cost claim, or the pair reduces to a 2-line rewrite of `axi_write_no_const_latency` / `latencyRefines_weaken` with no X-specific definition → kill.
- **Repair weakening:** the only "recovery" is setting `ε ≥ 1` (trivially true since observations are bounded) → kill the repair half.
- **Vacuous premise:** `XDefaultAt` is unused in the recovery proof (closes by `simp` without it) → kill the repair half.
- **Scope:** Z strength, multiple drivers or gate/transport delay become necessary → kill or shrink scope.
- **Budget:** no progress in 3 consecutive compile retries on one lemma → `STUCK: <file> <lemma> <error>`; keep closed prefix, drop unproved layer, never weaken a frozen signature.
- **Prior art:** live re-check finds the exact mechanised blind-spot∧repair theorem → abort as `DUPLICATE`.

## 6. Boundary against neighbouring tasks

- **vs #67 / #70:** the X detector (`xSticky_until_clear_width`, `xDet_sound`, `xTaintCountW_pos_of_x`) and the pinned netlist X-shadow are **inputs**, imported and reused verbatim; this task adds the timing relation and the X-default premise, never re-proves the detector or edits the netlist pin.
- **vs #27:** `LatencyRefines` / `CostRefines` / `axi_write_no_const_latency` / `axi_write_costRefines` are the cost API taken verbatim from `SilicaMine/Core/` and `SilicaMine/Spec/RtlCost.lean`; the X-specific adversarial stream and observation are new. The relation itself is not restated or weakened.
- **vs #72:** #72 audits *external* faithfulness of Lean models to RTL; this task is an *internal* kernel theorem about the frozen model. No RTL↔Lean transcription claim, no crosscheck of an external tool.
- **Overlap guard:** if a theorem names only `xRunW` and `LatencyRefines` with no `xSticky_until_clear_width`-derived witness and no `XDefaultAt`, it is not this task.

## 7. Out of scope / non-claims

- No full Verilog X semantics: no Z strength, tri-state resolution, multiple drivers, gate/transport delay, event scheduling, IEEE-1800 conformance, RTL parser or emitter.
- No new pin, no Yosys re-run, no external tool, no `bv_decide`/`native_decide`.
- No new cost API: `CostRefines` is imported, not modified; cost-side follow-up is via `costRefines_of_latencyRefines` only.
- No publication: no arXiv/Zenodo version, no external posting without explicit user approval.
- No change to any frozen definition, theorem statement or proof; all new declarations are additive in one new module.

## 8. Feasibility note (actual signatures read this session)

### 8.1 Frozen signatures, verbatim

- `SilicaMine/Core/LatencyRefinement.lean`:
  `def LatencyRefines {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat) (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop := ∀ (inp : Nat → I) (t : Nat), |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε`
  plus `latencyRefines_mono`, `latencyRefines_weaken`, `latencyRefines_register`, `latencyRefines_seq`.
- `SilicaMine/Core/CostRefinement.lean`:
  `def CostRefines {S I O : Type} (obs : O → ℝ) (D : Nat) (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop) (goal : (Nat → I) → Nat → ℝ) : Prop := ∀ (inp) (t), evt inp t → ∃ k, k ≤ D ∧ obs (C.eval inp (t+k)) = goal inp t`; embedding `costRefines_of_latencyRefines` at `D = l`, `D = 0` error.
- `SilicaMine/Spec/RtlCost.lean` — **exact type of the impossibility template**:
  `theorem axi_write_no_const_latency (AddrW DataW : Nat) (l : Nat) {ε : ℝ} (hε : ε < 1) : ¬ LatencyRefines (bObs (AddrW := AddrW) (DataW := DataW)) ε l (axi4LiteSlaveCircuit AddrW DataW) (axiWriteSpec (AddrW := AddrW) (DataW := DataW))`.
  Proof shape: fix `l`, pick the adversarial stream `awFirstStream a d 3 l` (W beat skewed by exactly `l`) and cycle `t = 4`; circuit observation at `4 + l` is `1`, spec observation at `4` is `0`; `rw [hb, hs] at hle; norm_num at hle; linarith` closes against `hε : ε < 1`.
- `SilicaMine/Core/Circuit.lean`: `SeqCircuit` fields `init / next / out`, `eval c inp t = c.out (c.run inp t)`, `run 0 = init`, `run (t+1) = c.next (c.run inp t) (inp t)`.
- `SilicaMine/Spec/StatefulXDetectorWidth.lean`:
  `theorem xSticky_until_clear_width (W : Nat) [NeZero W] (inp : Nat → Fin W → SkidInput4) (j : Fin W) (t k : Nat) (h : ((xRunW inp t) j).reg = .x) : ((xRunW inp (t + k)) j).reg = .x`.
  `xRunW inp t j := xRun (fun n => inp n j) t`; `xTaintCountW_pos_of_x` proves an X component contributes ≥1 to the taint count.
- `SilicaMine/Spec/StatefulXDetector.lean`: `xStep s i` has `reg := if s.reg = .x then .x else i.inData`. **Important caveat:** despite the name `xSticky_until_clear_width`, there is **no clear path** in the frozen model — `.x` is absorbing for every sampled input. This *strengthens* the impossibility witness but means a recovery theorem cannot be obtained from `xRunW` alone.
- `SilicaMine/Spec/XFreeRefinement.lean` / `XOptimismCheck.lean`: `FourState`, `SkidInput4`, `Dom = {cst Bool, taint, top}`, `xDet : XState → Dom` (`.x` → `.top`), `xDet_sound : Dom.gamma (xDet s) s.reg`.

### 8.2 Does the impossibility transfer? — **YES (FEASIBLE)**

Construct in the new module: `xShadowCircuit W : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W)` with `init := fun _ => {reg := .zero, underRst := false, muxX := false}`, `next s i j := xStepW s i j`, `out := id`; observation `xTopObs j s := if xDet (s j) = .top then 1 else 0`; X-free ideal spec `xFreeStreamSpec j d inp t k` returning a known `.one`/`.zero` at `k = j` (X/Z defaulted to `d`). Adversarial stream `inpX` feeds `inData = .x` at component `j` at cycle `0` and `.one` elsewhere. Then:

1. `(xShadowCircuit W).eval inpX 1 j).reg = .x` by one `xStep` (register was known, input is `.x`).
2. `xSticky_until_clear_width` gives `.x` at every `1 + k`, in particular at the `LatencyRefines` evaluation cycle `t + l = 1 + l` (choose `t = 1`, works for every `l` including `l = 0`). An additive bridge lemma `xShadow_eval_eq_xRunW` (induction/`change`) is needed to connect `SeqCircuit.eval` and `xRunW`.
3. `xTopObs j (eval inpX (1+l)) = 1`, `xTopObs j (xFreeStreamSpec j false inpX 1) = 0`; the `LatencyRefines` inequality becomes `1 ≤ ε`, contradicting `hε : ε < 1` by `norm_num` + `linarith` — exactly the `axi_write_no_const_latency` shape with the handshake-skew stream replaced by the sticky-X stream.

So the novelty core is **not** fabricated and **not** a 2-line rewrite of an existing theorem: it needs the new circuit/observation/spec defs and the `xSticky_until_clear_width` transfer. Verdict: **impossibility transfers; no STUCK for the G0 core.**

### 8.3 Does the repair transfer? — **CONDITIONAL / AT-RISK**

The frozen `xStep` never clears `.x`, so recovery is **not** derivable from `xRunW` alone. What must be frozen newly: `xShadowCircuit`, `XDefaultAt` (plus the supporting `xTopObs`, `xDefObs`, `xFreeStreamSpec`, `xShadow_eval_eq_xRunW`, and a vacuity witness). The intended recovery interprets `.top` as an explicit default `d` (`xDefObs j d`) and premises `XDefaultAt inp j (t+l) d` — so that the interpreted circuit observation matches the X-free ideal spec at `ε < 1`. This is a **genuine new definition**, but Stage 3 must verify that:
- `hdef` is actually used (a proof closing by `simp` without it fires the vacuous-premise kill);
- recovery stays at `ε < 1` (bumping `ε ≥ 1` fires the repair-weakening kill);
- no frozen definition is edited to make X clearable.

If all three checks fail, report **STUCK for the recovery half only**, keep the closed impossibility, drop the repair from the headline, and record the task as a one-sided blind-spot artifact extension. Do not fabricate a recovery proof at G0.

### 8.4 Reuse vs new, verbatim

- **Reuse verbatim (import only):** `StreamSpec`, `LatencyRefines`, `CostRefines`, `latencyRefines_mono`, `latencyRefines_weaken`, `latencyRefines_register`, `latencyRefines_seq`, `costRefines_of_latencyRefines`, `SeqCircuit`/`eval`/`run`, `bObs`, `axiWriteSpec`, `awFirstStream`, `axi_write_cost_eq`, `axi_write_no_const_latency`, `axi_write_costRefines`, `FourState`, `SkidInput4`, `XState`, `xStep`, `xStepW`, `xRunW`, `xDet`, `xDet_sound`, `xSticky_until_clear_width`, `xTaintCountW_pos_of_x`, `Dom`.
- **New, frozen at G1 (new module only):** `xShadowCircuit`, `xTopObs`, `xFreeStreamSpec`, `xDefObs`, `XDefaultAt`, `xShadow_eval_eq_xRunW`, the two target theorems and the vacuity witness.

## 9. Evidence caveats (mandatory)

- **Crossref UNVERIFIED** for the arXiv preprints (they are DataCite-registered; DOI batch did not resolve them in Crossref). Abs + HTML + OpenAlex DOI batch carry the verification.
- **Semantic Scholar no key** → `E_CONFIG`; the primary source was not cross-checked there.
- **CheckmateRTL radar `exists:false` is stale**: now OpenAlex-indexed `W7250368044`; corrected by one line in `docs/paper_radar.md` (2026-12-11 section) without touching the four-paper table or the search procedure.
- **Zero-hit = bounded evidence only**: 17 queries over the stated surfaces do not prove absence; a live re-check at Stage 3/4 can still fire the prior-art kill.

## 10. Decision

**G0 PASS — NOT DUPLICATE, REFORMALIZATION (artifact extension).** Impossibility core FEASIBLE and ready for Stage 3; recovery half CONDITIONAL with explicit STUCK/kill branch (§8.3). Ledger row is controller-owned and was **not** written by this agent.

## 11. Stage 3 outcome (controller record, 2026-12-13)

The §8.3 kill branch fired, with a sharper reason than "STUCK": the frozen
repair premise `∀ inp t, XDefaultAt inp j (t + l) d` is **unsatisfiable** because
it quantifies over *every* input stream (it would force a known bit at component
`j` from cycle `l` on in all streams). `xDefault_recovers_latency` is therefore
vacuous and is not declared; two kernel-checked unsatisfiability facts replace
it. The impossibility core `xSticky_blocks_latencyRefines` is proved and the
headline is **one-sided blind spot only** — no recovery claim survives. G3/G4
evidence is recorded in `contract.json` (`stage3_outcome`) and the blueprint.
