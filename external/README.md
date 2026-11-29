# External RTL references

These directories are **unmodified** upstream checkouts, pinned as git
submodules.  They are reference implementations for reading and for building
Lean models; they are not part of the `lake build` and are not modified here.

Initialize after cloning:

```bash
git submodule update --init --recursive
```

## `nand_controller`

- Upstream: <https://github.com/thesourcerer8/nand_controller>
- Pinned commit: `ed6eb5da6dc283b2937e727b113f9e89aee18c27`
- Language: SystemVerilog
- License: **LGPL-2.1** (see `nand_controller/LICENSE`)
- Role: reference for the ONFI command FSM and timing model.
- Policy: **do not modify**.  If an experiment needs a change, fork it into a
  scratch worktree and record the deviation; do not commit a modified copy
  here.

The Lean model derived from this RTL lives under `SilicaMine/` and is written
independently; the RTL itself stays a trusted, unmodified reference.  The
license and attribution are kept with the submodule.
