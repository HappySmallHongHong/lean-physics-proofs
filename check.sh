#!/usr/bin/env bash
set -euo pipefail
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
while IFS= read -r -d '' f; do
  id="$(basename "$f" .lean)"
  echo "=== $id | $f ==="
  sha256sum "$f"
  lake env lean -DwarningAsError=true "$f" > "$work/$id.log" 2>&1 || { cat "$work/$id.log"; exit 1; }
  cat "$work/$id.log"
done < <(find PhysicsPilot -type f -name '*.lean' -print0 | sort -z)
python3 check_catalog.py
python3 check_verification.py
python3 check_verification.py --live-dir "$work"
lake env lean -DwarningAsError=true QualityAudit/ExtraAxiomAudit.lean
python3 generate_topics.py . --check
python3 generate_numbered.py --check
