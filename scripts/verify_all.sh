#!/usr/bin/env bash
# Run all proof and provenance gates with each project's own pinned toolchain.
# Fetch the pinned caches first using the commands in README.md, if desired.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
REQUIRE_COMPLETE=false
case "${1:-}" in
  "") ;;
  --require-complete) REQUIRE_COMPLETE=true ;;
  *) printf 'Usage: bash scripts/verify_all.sh [--require-complete]\n' >&2; exit 2 ;;
esac
python3 scripts/claims.py
python3 scripts/supplemental.py
python3 scripts/equations.py
python3 scripts/displays.py
python3 scripts/test_coverage_guards.py
python3 scripts/test_focused.py
lake build
python3 scripts/audit.py
(
  cd jordan
  python3 scripts/check_ports.py --check-current-root
  lake build
  python3 scripts/audit.py
)
python3 scripts/claims.py
python3 scripts/supplemental.py --require-complete
python3 scripts/equations.py --check-compiled
python3 scripts/displays.py --check-compiled
lake env lean FocusedComparison.lean
python3 scripts/focused.py --ranges --check-compiled --check-jordan
if "$REQUIRE_COMPLETE"; then
  result=0
  python3 scripts/edition.py --require-complete || result=1
  python3 scripts/completeness.py || result=1
  exit "$result"
fi
