#!/usr/bin/env bash
set -euo pipefail
for f in PhysicsPilot/*.lean; do
  echo "=== $f ==="
  sha256sum "$f"
  lake env lean -DwarningAsError=true "$f"
done
