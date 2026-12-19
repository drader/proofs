#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== 1. Static Escape-Hatch Scan (src/ excluding Obstructions) ==="
# Scan production Lean files for escape hatches and trust-base extensions.
# Comments are not stripped; avoid mentioning forbidden keywords in code lines.
PATTERNS=(
  '\bsorry\b'
  '\badmit\b'
  '^[[:space:]]*axiom\b'
  '\bnative_decide\b'
  '\bunsafe\b'
  'implemented_by'
  '@\[extern'
  '^[[:space:]]*opaque\b'
  'set_option[[:space:]]+maxHeartbeats[[:space:]]+0'
)

SCAN_FAILED=0
for pat in "${PATTERNS[@]}"; do
  HITS=$(grep -rnE "$pat" src/ --exclude-dir="Obstructions" --include="*.lean" | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/-|\*)' || true)
  if [[ -n "$HITS" ]]; then
    echo "[FAIL] Pattern '$pat' found in production code:"
    echo "$HITS"
    SCAN_FAILED=1
  fi
done

if [[ "$SCAN_FAILED" -eq 0 ]]; then
  echo "[PASS] No escape hatches detected in production sources."
fi

echo ""
echo "=== 2. Building Targets ==="
lake build Statements
lake build Main
lake build Tests
lake build Obstructions
lake build Audit

echo ""
echo "=== 3. Axiom Audit ==="
AXIOM_OUT="$(lake env lean Audit/Check.lean 2>&1)"
echo "$AXIOM_OUT"

if echo "$AXIOM_OUT" | grep -qE 'sorryAx|Lean\.ofReduceBool'; then
  echo "[FAIL] Forbidden axiom detected in Main.main_theorem."
  exit 1
fi

if [[ "$SCAN_FAILED" -ne 0 ]]; then
  echo "[FAIL] Static scan reported violations."
  exit 1
fi

echo ""
echo "[OK] All static, build, and axiom checks passed."
