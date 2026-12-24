#!/usr/bin/env bash
# Quick tier: ~10 minutes cold.  Fetches the Mathlib cache, builds three
# representative modules, runs three vacuity witnesses and every cross-check.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

if ! command -v lake >/dev/null 2>&1; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

echo "[1/4] Mathlib cache"
lake exe cache get

echo "[2/4] Three representative modules"
lake build \
  SilicaMine.Spec.RtlSyncFifo \
  SilicaMine.Approx.FP8Bridge \
  SilicaMine.Approx.SoftmaxSensitivity

echo "[3/4] Vacuity witnesses (three tasks)"
for f in \
  research/tasks/softmax-l1/audit/vacuity.lean \
  research/tasks/sync-fifo-rtl/audit/vacuity.lean \
  research/tasks/fp8-nan-bridge/audit/vacuity.lean
do
  echo "  $f"
  lake env lean "$f"
done

echo "[4/4] Independent cross-checks"
checks=0
for f in scripts/crosscheck/*.py; do
  case "$(basename "$f")" in _*) continue ;; esac
  echo "  $f"
  python3 "$f" >/dev/null
  checks=$((checks + 1))
done

echo "PASS: quick tier (3 modules, 3 vacuities, ${checks} cross-checks)"
