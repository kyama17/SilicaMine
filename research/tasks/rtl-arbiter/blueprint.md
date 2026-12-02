# Blueprint: `rtl-arbiter`

## Goal

Link the reference RTL `rtl/rr_arbiter.sv` at `N_REQ = 4` to the frozen
abstract model `Protocol.RoundRobinArbiter` at Lean `N = 3`, and transport the
four headline interface properties to the RTL trajectory via a one-step
simulation theorem.

The contribution is the **link and its property-transfer surface**, not the
abstract theorems.  The abstract `arbiterCircuit 3` development already exists;
`N_REQ = 4` re-instantiates it.  The new content is:

1. `rtlArbiter_one_step` — a total (no-invariant) translation equality on all
   64 states and 16 inputs;
2. `rtlArbiter_trace` / `rtlArbiter_output` — the trajectory and output links;
3. `rtlArbiterInv` — the RTL grant-shape invariant and its transfer to
   `GrantShape`;
4. exactly four RTL-level corollaries: `rtlArbiter_onehot0`,
   `rtlArbiter_grant_implies_req`, `rtlArbiter_work_conserving`,
   `rtlArbiter_starvation_free`.

The SystemVerilog-to-model transcription is the trusted base and is separated
from the Lean theorem in the paper.

## Frozen definitions (`SilicaMine/Spec/RtlArbiter.lean`)

```lean
structure RtlArbiterState where
  ptr : Fin 4
  grant : Fin 4 → Bool

def rtlArbiterInit : RtlArbiterState := ⟨0, fun _ => false⟩

def rtlArbiterScan (p : Nat) (req : Nat → Bool) : Option Nat :=
  if req (p % 4) then some (p % 4)
  else if req ((p + 1) % 4) then some ((p + 1) % 4)
  else if req ((p + 1 + 1) % 4) then some ((p + 1 + 1) % 4)
  else if req ((p + 1 + 1 + 1) % 4) then some ((p + 1 + 1 + 1) % 4)
  else none

def rtlArbiterGrant (o : Option Nat) : Fin 4 → Bool :=
  fun k => decide (o = some k.val)

def rtlArbiterNextPtr (p : Fin 4) (req : Nat → Bool) : Fin 4

def rtlArbiterStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState where
  ptr := rtlArbiterNextPtr s.ptr i.req
  grant := rtlArbiterGrant (rtlArbiterScan s.ptr.val i.req)

def rtlArbiterOut (s : RtlArbiterState) : ArbOutput where
  grant := fun i => if h : i < 4 then s.grant ⟨i, h⟩ else false

def rtlArbiterAbs (s : RtlArbiterState) : ArbState where
  ptr := s.ptr.val
  grant := (rtlArbiterOut s).grant

def rtlArbiterInv (s : RtlArbiterState) : Prop :=
  s.grant = (fun _ => false) ∨
    ∃ j : Fin 4, s.grant = fun k => decide (k = j)

def rtlArbiterCircuit : Rtl RtlArbiterState ArbInput ArbOutput where
  init := rtlArbiterInit
  step := rtlArbiterStep
  out := fun s _ => rtlArbiterOut s
  inv := rtlArbiterInv

def rtlArbiterRun (inp : Nat → ArbInput) : Nat → RtlArbiterState :=
  rtlArbiterCircuit.run inp
```

`rtlArbiterNextPtr` is `⟨arbNextPtr 3 p.val req, _⟩`; the bound proof splits on
`findGrant 4 p req` (`some j` gives `(j+1) % 4 < 4`, `none` gives `p < 4`).

The RTL state is 6 bits: 2 pointer bits (`Fin 4`) and 4 grant bits
(`Fin 4 → Bool`).  `ArbInput.req` is a 4-bit word.  The state space is 64, the
input space 16.

## Lemma DAG

Leaf-first order.  `L*` are link lemmas, `T*` are the four claimed corollaries.

### L0 — arithmetic / scan

- **L0.1 `rtlArbiterScan_eq`**:
  `rtlArbiterScan p req = findGrant 4 p req`.
  Definitional (`rfl`): unfold `findGrant`/`scanFrom` four times.  This is the
  loop-expansion obligation: the SV `for m = 0..3` is exactly the four-branch
  `if`.
- **L0.2 `findGrant_lt`**: if `findGrant n p req = some j` and `0 < n`, then
  `j < n`.  Reuse `scanFrom_some_spec` from `Protocol.RoundRobinArbiter`.
  Needed to build the `Fin 4` witness for the pointer update and the grant
  word.
- **L0.3 `grantFun_abs_eq`**:
  if `∀ j, o = some j → j < 4`, then
  `(fun i => if h : i < 4 then rtlArbiterGrant o ⟨i,h⟩ else false) = mkGrant o`.
  Case split on `i < 4` and on `o`; the `i ≥ 4` branch uses the bound to show
  the index cannot be selected.  This is the abstraction of the 4-bit grant
  vector into `Nat → Bool`.

### L1 — reset and one-step

- **L1.1 `rtlArbiterAbs_init`**:
  `rtlArbiterAbs rtlArbiterInit = (arbiterCircuit 3).init`.
  `simp [rtlArbiterInit, rtlArbiterAbs, rtlArbiterOut, arbiterCircuit]`, then
  `funext i` and case split on `i < 4`; `mkGrant none` is all-false.
- **L1.2 `rtlArbiter_one_step`** (headline):
  `rtlArbiterAbs (rtlArbiterStep s i) = arbStep 3 (rtlArbiterAbs s) i`.
  Destructure `s = ⟨p, g⟩`; unfold `rtlArbiterStep`, `rtlArbiterAbs`,
  `rtlArbiterOut`, `arbStep`; rewrite `rtlArbiterScan_eq`; rewrite
  `grantFun_abs_eq` with `findGrant_lt`; the pointer components are the same
  `arbNextPtr 3 p.val i.req`, so `rfl`.
  **No `inv` hypothesis.**  The register update overwrites both fields from the
  old pointer and the current request.

### L2 — trace and output

- **L2.1 `rtlArbiter_trace`**:
  `∀ t, rtlArbiterAbs (rtlArbiterRun inp t) = (arbiterCircuit 3).run inp t`.
  Induction on `t`; base `rtlArbiterAbs_init`; step `rtlArbiter_one_step`.
  Use `show` to expose
  `rtlArbiterAbs (rtlArbiterStep (rtlArbiterRun inp t) (inp t)) =
   arbStep 3 ((arbiterCircuit 3).run inp t) (inp t)`,
  then `rw [rtlArbiter_one_step, ih]`.
- **L2.2 `rtlArbiter_out_eq`**:
  `rtlArbiterOut s = arbOut (rtlArbiterAbs s)`.  `rfl` by the definition of
  `rtlArbiterAbs`.
- **L2.3 `rtlArbiter_output`**:
  `rtlArbiterOut (rtlArbiterRun inp t) = (arbiterCircuit 3).eval inp t`.
  `rw [SeqCircuit.eval, rtlArbiter_out_eq, rtlArbiter_trace]`, then `rfl`.

### L3 — invariant

- **L3.1 `rtlArbiterInv_init`**: `Or.inl rfl`.
- **L3.2 `rtlArbiterInv_step`**:
  `rtlArbiterInv (rtlArbiterStep s i)` for **every** `s`, not only invariant
  states.  Case on `rtlArbiterScan s.ptr.val i.req`:
  `none` → all-false (`Or.inl rfl`);
  `some j` → `Or.inr` with the `Fin 4` witness `⟨j, findGrant_lt …⟩`; the grant
  is `rtlArbiterGrant (some j)`, which is the one-hot word at `j`.
- **L3.3 `rtlArbiterInv_holds`**:
  `Rtl.inv_holds` from L3.1/L3.2 on `rtlArbiterCircuit`.
- **L3.4 `rtlArbiterInv_iff_grantShape`**:
  `rtlArbiterInv s ↔ GrantShape (rtlArbiterAbs s)`.
  Forward: all-false → `none`; one-hot at `j` → `some j.val`.
  Backward: if the abstraction is `mkGrant o`, restrict to `Fin 4`; for
  `o = some j`, evaluate the function equality at the natural `j` to show
  `j < 4`, then use `⟨j, _⟩`.  This is the only lemma that needs
  function extensionality on both the RTL and natural-index sides.
- **L3.5 `rtlArbiter_inv`**:
  `rtlArbiterInv (rtlArbiterRun inp t)`; either L3.3 directly or
  `L3.4` + `grantShape_holds 3`.  The contract freezes the direct form.

### T — the four RTL corollaries

All four are transported through `rtlArbiter_output`/`rtlArbiter_trace`; none
is an independent mathematical result.

- **T1 `rtlArbiter_onehot0`**:
  given two true grant bits at `i.val`, `j.val`, rewrite both with
  `← rtlArbiter_output`, apply `arbiter_onehot0 3`, and close with `Fin.ext`.
- **T2 `rtlArbiter_grant_implies_req`**:
  rewrite the hypothesis with `← rtlArbiter_output inp (t+1)`; apply
  `arbiter_grant_implies_req 3`.  The `t+1` index is the point: the grant is
  registered, so it refers to the request sampled at `t`.
- **T3 `rtlArbiter_work_conserving`**:
  turn the `Fin 4` request witness into `i.val < 4`; apply
  `arbiter_work_conserving 3`; turn the resulting `j < 4` into a `Fin 4`; rewrite
  with `rtlArbiter_output inp (t+1)`.
- **T4 `rtlArbiter_starvation_free`**:
  apply `arbiter_starvation_free 3` to `i.val`; the bound is `N + 2 = 5`;
  rewrite the final grant with `rtlArbiter_output`.

The exact statements are in `contract.json` (`formal.transferred`).  Do not add
any other abstract declaration to this list.

## Stage-3 proof hints (validated Stage-2 probe)

The Stage-2 probe at `/tmp/opencode/rr_contract_probe.lean` compiled with the
frozen names and the following axiom profile:

```
rtlArbiter_one_step          [propext, Quot.sound]
rtlArbiter_trace             [propext, Quot.sound]
rtlArbiterInv_iff_grantShape [propext, Classical.choice, Quot.sound]
rtlArbiter_onehot0           [propext, Quot.sound]
rtlArbiter_grant_implies_req [propext, Quot.sound]
rtlArbiter_work_conserving   [propext, Quot.sound]
rtlArbiter_starvation_free   [propext, Quot.sound]
```

The probe is not checked into the repository and is not a production module.
It is the reference for G2/G3.  The only non-whitelisted-looking dependency is
`Classical.choice`, which is in the whitelist; no `sorryAx`.

## G2 skeleton

`research/tasks/rtl-arbiter/sketches/Skeleton.lean` should contain the frozen
signatures with `:= by sorry` bodies (outside `SilicaMine/`, so production
builds stay clean).  Typecheck with:

```bash
lake env lean research/tasks/rtl-arbiter/sketches/Skeleton.lean
```

The target types must elaborate with `set_option autoImplicit false`.  No
`inv` hypothesis on `rtlArbiter_one_step`.

## G3 mining plan

1. Create `SilicaMine/Spec/RtlArbiter.lean` with the definitions and L0–L3.
2. Prove the one-step equality first.  If it fails, stop and report the exact
   counterexample; do not silently add an `inv` hypothesis.
3. Prove `rtlArbiterInv_iff_grantShape`; this is the only lemma likely to need
   manual `funext`/`Fin.ext` work.
4. Prove T1–T4 by transport.  Each should be ≤ 10 lines.
5. Wire the module into `SilicaMine.lean` and `scripts/check_axioms.lean`.
6. `lake build` and `bash scripts/verify.sh` must exit 0; zero `sorry`/`admit`/
   custom `axiom`.

## G4 audit plan

- **Vacuity** (`audit/vacuity.lean`): concrete states including
  `ptr = 3` and `req = 0000`; show init, one-hot grants, all-zero grant, and a
  non-invariant two-bit grant.  Instantiate all four corollaries at a concrete
  stream.  `decide` is acceptable for these finite witnesses (they are
  examples, not the headline proof).
- **Mutants** (3, each must fail `lake env lean`):
  1. `bad_scan_start`: scan starts at `ptr + 1`.
  2. `bad_ptr_no_wrap`: pointer stays at 3 instead of wrapping to 0.
  3. `bad_grant_prefix`: grant sets all bits `0..idx` instead of one-hot.
  Witnesses are in `contract.json`.
- **Independent mutants** (2, Stage 4 reviewer, `indep_*.lean`): e.g. grant
  from `req` rather than the scan; pointer advanced by `idx` rather than
  `idx+1`.
- **Cross-check** (`scripts/crosscheck/rtl-arbiter.py`): exact Python model of
  the scan, pointer wrap and one-hot grant over all 64×16 pairs; compare with
  an independent `findGrant 4`/`arbNextPtr 3`/`mkGrant`; count 20 invariant
  states; check preservation.  No Lean import.
- **Co-simulation**: `python3 scripts/rtl_cosim.py --case rr_arbiter` must
  remain 22/22 PASS.  This is evidence, not a proof.

## Acceptance

- Contract lint passes (`python3 scripts/audit_runner.py research/tasks/rtl-arbiter`).
- `lake build` and `bash scripts/verify.sh` exit 0.
- `#print axioms` for the headline, trace, output, invariant transfer and T1–T4
  shows only `{propext, Classical.choice, Quot.sound}`.
- Vacuity compiles; 3/3 mutants killed; cross-check passes; co-sim 22/22.
- The four corollaries are exactly the four in `contract.json`; no other
  abstract theorem is claimed.

## Honest scope / TCB

- Shallow one-clock semantics, 2-state, reset deasserted, no X/Z, no delays, no
  hierarchy, no synthesis or timing claim.
- `SV ↔ Lean` is a hand transcription and stays trusted.  Co-simulation checks
  it but does not prove it.  The paper must say this in the same paragraph as
  the co-sim count.
- `N_REQ = 4` only.  The generated Yosys route is out of scope: the checked-in
  RTL does not parse in Yosys 0.33, and the value-equivalent patch still has
  28/73 cells outside the accepted set.
- The abstract `arbiterCircuit 3` theorems are re-instantiations; only the four
  RTL corollaries are claimed.

## Risks and mitigations

| Risk | Mitigation |
| --- | --- |
| The one-step equality needs an `inv` after all | Stop, exhibit the reachable counterexample, and re-scope the headline explicitly; do not add `inv` silently. |
| `rtlArbiterInv_iff_grantShape` is fiddly | Prove it by extensionality on `Fin 4` and on `Nat`; the Stage-2 probe already closes it. |
| The four corollaries are dismissed as restatements | State them as RTL-level interface theorems (registered-output timing and `Fin 4` indexing) and say plainly that the mathematics is old. |
| The co-sim is mistaken for a proof | Keep the TCB paragraph in the paper and the contract non-claims. |
| A prior-art hit appears at Stage 4 | Re-scope to a re-instance/artifact note or kill; the link is the only claim. |
