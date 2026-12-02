#!/usr/bin/env bash
set -euo pipefail

if ! command -v lake >/dev/null 2>&1; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "[1/5] Building SilicaMine with Lake..."
lake build

echo "[2/5] Checking for sorry / admit..."
if grep -rnE '\b(sorry|admit)\b' SilicaMine/ SilicaMine.lean; then
  echo "ERROR: Found 'sorry' or 'admit' in proof files!"
  exit 1
fi

echo "[3/5] Checking for custom axiom declarations..."
if grep -rnE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom\b' SilicaMine/ SilicaMine.lean; then
  echo "ERROR: Found custom axiom declaration in proof files!"
  exit 1
fi

echo "[4/5] Auditing theorem axioms via Lean..."
AXIOM_OUTPUT="$(lake env lean scripts/check_axioms.lean 2>&1)"
echo "$AXIOM_OUTPUT"

if echo "$AXIOM_OUTPUT" | grep -q "sorryAx"; then
  echo "ERROR: 'sorryAx' detected in axiom audit!"
  exit 1
fi

if echo "$AXIOM_OUTPUT" | grep -qi "error:"; then
  echo "ERROR: Lean reported errors during axiom audit!"
  exit 1
fi

echo "[5/5] Running the sampled-depth runner checks..."
for f in research/tasks/fifo-depth-harness/checks/*.lean \
         research/tasks/xoptimism-check/checks/*.lean; do
  [ -e "$f" ] || continue
  echo "  $f"
  lake env lean "$f"
done

echo "PASS: SilicaMine verified with 0 errors, 0 sorry/admit, and 0 custom axioms."
