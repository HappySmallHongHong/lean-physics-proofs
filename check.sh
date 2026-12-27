#!/usr/bin/env bash
set -euo pipefail
while IFS= read -r -d '' f; do
  echo "=== $f ==="
  sha256sum "$f"
  lake env lean -DwarningAsError=true "$f"
done < <(find PhysicsPilot -type f -name '*.lean' -print0 | sort -z)
python3 check_catalog.py
python3 generate_topics.py . --check
