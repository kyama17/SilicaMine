# Running the Lean build on Google Colab

The reference host has 4 vCPU and 7.6 GB of RAM. One `lake build` uses both,
Mathlib imports take an hour when the swap is full, and a build has been
OOM-killed. CI (`SilicaMine Verify`) is the normal gate; this page documents the
second overflow lane.

## When to use it

- The local `verify.sh` is thrashing and you need a branch verified now.
- A batch job (a full rebuild, a `decide` sweep, a yosys batch) that would
  otherwise block the agent loop.

Do **not** use it for the inner edit/typecheck loop: the session is ephemeral,
the toolchain and the ~6 GB Mathlib cache are re-downloaded every time, and the
CPU runtime has only two cores.

## Setup

```bash
uv tool install --force google-colab-cli   # once; the CLI is not in apt
colab sessions                             # checks authentication
```

Authentication is Google's (ADC/OAuth). The CLI warns about a missing OS
keyring; it still works, it just cannot cache the token.

## Run

```bash
colab run --timeout 900 scripts/colab_verify.py            # main
colab run --timeout 900 scripts/colab_verify.py task/foo   # a branch
```

`--timeout` is the *idle* timeout, so keep the script streaming output (it
does). The script clones the ref, installs the pinned toolchain from
`lean-toolchain`, fetches the Mathlib cache, and runs `bash scripts/verify.sh`,
printing the wall time of each step.

## Measured cost (free CPU runtime, 2026-11-30)

| Step | Wall time |
| --- | --- |
| `git clone --depth 1` | 1.6 s |
| elan install | 1.2 s |
| toolchain `v4.36.0` | 32.7 s |
| `lake exe cache get` | 186.9 s |
| `bash scripts/verify.sh` | 332.1 s |
| **total** | **554.5 s** |

For comparison: the same `verify.sh` took 1--3 hours on the saturated local
host, and CI takes about 2m41s with a warm cache.

## Notes

- Free runtimes are capped at ~12 h and are torn down at the end; Colab Pro
  (`--high-mem`) gives more RAM, which matters more than cores here.
- Nothing is pushed from the VM. If a result must persist, either pass a token
  and push, or `colab download` the log.
- A `--keep` session can be reused for iterative work:
  `colab run --keep -s lean scripts/colab_verify.py task/foo`, then
  `colab exec -s lean -f next_step.py`.
