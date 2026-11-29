# Blueprint: `rtl-skid-link`

## Goal

Link the reference RTL `rtl/skid_buffer.sv` to the frozen abstract model
`Protocol.SkidBuffer`, and transfer the abstract safety, data-integrity,
occupancy and latency properties to the RTL trajectory via a one-step
simulation theorem.

The contribution is the **link and the property-transfer template**, not the
abstract theorems (they already exist).  The SystemVerilog-to-model
transcription is a trusted base and is clearly separated from the Lean theorem.

## Frozen definitions (`SilicaMine/Spec/RtlSkid.lean`)

```lean
structure RtlSkidState (α : Type) where
  mainValid : Bool
  mainData : α
  skidValid : Bool
  skidData : α

def rtlSkidInit [Inhabited α] : RtlSkidState α
def rtlSkidStep [Inhabited α] (s : RtlSkidState α) (i : SkidInput α) : RtlSkidState α
def rtlSkidAbs (s : RtlSkidState α) : SkidState α
def rtlSkidOut (s : RtlSkidState α) : SkidOutput α
def rtlSkidRun [Inhabited α] (inp : Nat → SkidInput α) : Nat → RtlSkidState α
```

The RTL state includes the unreachable `main = 0, skid = 1` pattern; the RTL
`default` branch moves `skid` into `main`, which is exactly the corresponding
branch of `skidStep`.

## Lemma DAG

- **L1 `rtlSkidAbs_init`**: the reset state abstracts to `SkidState.init`.
- **L2 `rtlSkid_one_step`**: `abs (step s i) = skidStep (abs s) i` for all `s`, `i`.
  - case split on the two valid bits and on `inValid` / `outReady`.
- **L3 `rtlSkid_trace`**: induction on `t` using L1 and L2.
- **L4 `rtlSkid_out_eq`**: `rtlSkidOut s = SkidState.out (abs s)`.
- **L5 `rtlSkid_inv`**: the structural invariant transfers.
- **L6 `rtlSkid_output`**: the RTL output at `t` equals the abstract `eval`.
- **L7 `rtlInStepList` / `rtlOutStepList` + equalities**: RTL-level accepted and
  emitted beats agree with the abstract ones under `abs`.
- **L8 `rtlAcceptedTrace_eq` / `rtlEmittedTrace_eq`**: RTL traces equal the
  abstract traces.
- **T1 `rtlSkid_output_stable`**: backpressure stability.
- **T2 `rtlSkid_data_integrity`**: `emitted ++ queue = accepted`.
- **T3 `rtlSkid_bounded_occupancy`**: queue length ≤ 2.
- **T4 `skid_latency_one` / `rtlSkid_latency_one`**: an empty buffer presents an
  accepted beat at `t + 1`.

## Acceptance

- `lake build` and `bash scripts/verify.sh` exit 0.
- `#print axioms` for T1–T4 and L3 shows only
  `{propext, Classical.choice, Quot.sound}` (in practice `propext`).
- G4: vacuity instantiates the RTL and abstract trajectories at a concrete
  stream; three mutants are rejected:
  (a) `in_ready = skid_valid` (polarity),
  (b) `out_data = skid_data` (wrong register),
  (c) the `2'b11` + `out_ready` case keeps `skid` instead of clearing it.
- Co-simulation: `python3 scripts/rtl_cosim.py --case skid_buffer` PASS.

## Honest scope

- Shallow one-clock semantics; 2-state; no X/Z, delays or hierarchy.
- `SV ↔ model` is a hand transcription and stays trusted; co-simulation checks
  it but does not prove it.
- No synthesis-correctness claim.
- The template is reusable; `rr_arbiter` / `sync_fifo` are the next instances.
