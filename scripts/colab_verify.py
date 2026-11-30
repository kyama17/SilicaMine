#!/usr/bin/env python3
"""Run SilicaMine's `verify.sh` on a fresh Google Colab CPU VM.

Motivation: this host has 4 vCPU and 7.6 GB of RAM, and one `lake build` fills
both (swap full, imports taking an hour, one OOM-killed build).  A cold Colab
session builds the same branch in about nine minutes, so it is a usable
overflow lane when the local machine is saturated.

Usage (from the repo root):

    colab run --timeout 900 scripts/colab_verify.py                 # main
    colab run --timeout 900 scripts/colab_verify.py task/foo        # a branch
    colab run --timeout 900 scripts/colab_verify.py <sha>           # a commit

The VM is ephemeral: the script clones, installs the pinned toolchain, fetches
the Mathlib cache (~6 GB) and runs `bash scripts/verify.sh`, printing the wall
time of each step.  It does not push anything; results are the exit status and
the log.

Measured 2026-11-30 on a free CPU runtime (2 vCPU, ~12.7 GB): clone 1.6 s,
elan 1.2 s, toolchain 32.7 s, `lake exe cache get` 186.9 s, `verify.sh`
332.1 s, total 554.5 s.
"""

from __future__ import annotations

import subprocess
import sys
import time

REPO = "https://github.com/kyama17/SilicaMine.git"
DIR = "/content/SilicaMine"


def run(cmd: str, capture: bool = False) -> subprocess.CompletedProcess:
    """Run a shell command; stream output unless `capture` is set.

    The Colab CLI treats silence as a hang, so long steps must stream.
    """
    print(f"\n$ {cmd}", flush=True)
    t0 = time.time()
    proc = subprocess.run(
        cmd,
        shell=True,
        executable="/bin/bash",
        text=True,
        capture_output=capture,
    )
    print(f"[exit {proc.returncode} in {time.time() - t0:.1f}s]", flush=True)
    if capture and proc.stdout:
        for line in proc.stdout.strip().splitlines()[-8:]:
            print("   ", line)
    return proc


def main() -> int:
    ref = sys.argv[1] if len(sys.argv) > 1 else "main"

    print(f"=== SilicaMine verify on Colab: ref = {ref} ===")
    for cmd in ("nproc", "free -g", "df -h /content | tail -1"):
        run(cmd, capture=True)

    steps = [
        f"rm -rf {DIR} && git clone --depth 1 --branch {ref} {REPO} {DIR}",
        "curl -sSf https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none",
        f'export PATH="$HOME/.elan/bin:$PATH" && cd {DIR} && elan toolchain install "$(cat lean-toolchain)"',
        f'export PATH="$HOME/.elan/bin:$PATH" && cd {DIR} && lake exe cache get',
        f'export PATH="$HOME/.elan/bin:$PATH" && cd {DIR} && bash scripts/verify.sh',
    ]

    t0 = time.time()
    for cmd in steps:
        if run(cmd).returncode != 0:
            print(f"\nFAILED: {cmd}", flush=True)
            return 1
    print(f"\nPASS: {ref} verified on Colab in {time.time() - t0:.1f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
