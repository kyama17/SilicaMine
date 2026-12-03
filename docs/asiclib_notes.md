# ASIClib: related implementation notes (non-integrated)

Source checked 2026-12-04: <https://github.com/brentius/asiclib> (Apache-2.0),
commit `09e586d` ("Prepare ASIClib 0.1.0 preview", 2026-12-03). **No ASIClib
code is vendored into SilicaMine**; these are notes for future RTL scaling.

## `model_reduce` (`lean/ASIClib/Equiv.lean`, ~80 lines of MetaM)

Plain `simp` on a large `next` function expands the whole `let` chain for every
one-register proof (quadratic). ASIClib avoids that by:

1. **Projection-first delayed head reduction** — only expand a structure at an
   `Expr.proj`, then take just the requested field from the constructor; nodes
   outside the dependency cone stay untouched.
2. **Linear let telescoping** — collect nested lets into an array and replace
   them in one `instantiateRev` instead of instantiating one at a time.
3. **Goal-local hash memoization** — `IO.Ref (Std.HashMap Expr Expr)` caches
   reduced subexpressions, so repeated field extraction from chunked models is
   shared.
4. **Kernel-checked rewrite** — after reducing goal type `t`, call
   `g.replaceTargetDefEq t`; the tactic is not in the TCB because the kernel
   rechecks definitional equality.
5. **Three-stage terminal tactic (`cone_eq`)** — `with_reducible rfl` first;
   on difference, `cells_simp` then `bv_decide`; unfold `Nat.fold` only when
   `$pmux` is present.

## `pono` (`frontend/asiclib/invariant.py`, `lean/ASIClib/Invariant.lean`)

An external model checker is an **untrusted invariant oracle**:

- The same IR emits BTOR2; input-dependent assertions are delayed into a
  one-bit register `asiclib__ok` with `bad = !ok`, and assumptions become
  constraints.
- Two engines, two timeouts: `pono -e mbic3 --show-invar` then `ic3bits`, each
  with a short 10 s probe before a full-timeout retry (engine speed depends
  heavily on the design).
- SMT-LIB output is parsed iteratively (thousands of nested `let`s; 64 MB stack
  thread), `asiclib__ok` is replaced by `1#1`, and `def inv (s : State) : Bool`
  is generated. Invariants that promote input variables to state are rejected
  as `Unsupported` and retried with the other engine.
- Lean re-proves `inv_init`, `inv_step`, `inv_prop` with `model_reduce` +
  `inv_decide` (`cells_simp` + `bv_decide`), then feeds
  `Machine.always_of_inv` (or `always_of_inv_under`) to obtain the all-cycles
  theorem.

## Possible application here (not implemented)

- `prim_arbiter_ppc` and other larger netlists: projection-first reduction and
  memoization should keep per-register proofs linear in the dependency cone.
- `spec_blindspot`: after a survivor yields a candidate theorem whose proof
  needs an inductive invariant, `pono` could propose a candidate that Lean then
  re-proves; the kernel remains the only acceptance gate. The oracle stays
  untrusted, matching our treatment of Yosys and the Python evaluator.

See the Paper 7 Related Work paragraph for the precise novelty boundary.
