#!/usr/bin/env bash
# Full tier: ~30-60 minutes.  Everything CI runs, plus one end-to-end audit.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."

if ! command -v lake >/dev/null 2>&1; then
  export PATH="$HOME/.elan/bin:$PATH"
fi

echo "[1/6] Full build, sorry scan, axiom audit (scripts/verify.sh)"
bash scripts/verify.sh

echo "[2/6] Paper counts"
python3 papers/check_papers.py
python3 scripts/check_counts.py --strict

echo "[3/6] Claims ledger"
python3 scripts/claims.py check

echo "[4/6] Wording guard"
python3 scripts/claim_guard.py scan --strict

echo "[5/6] Independent cross-checks"
for f in scripts/crosscheck/*.py; do
  case "$(basename "$f")" in _*) continue ;; esac
  echo "  $f"
  python3 "$f" >/dev/null
done

echo "[6/6] End-to-end adversarial audit (softmax-l1: vacuity + 5 mutants)"
python3 scripts/audit_runner.py research/tasks/softmax-l1 --no-log

echo "PASS: full tier"
