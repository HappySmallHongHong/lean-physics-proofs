#!/usr/bin/env python3
"""Check every catalogued proof file against the exact checked source and aggregate."""
import csv
import hashlib
from pathlib import Path
from collections import Counter
root = Path(__file__).resolve().parent
with (root / 'CATALOG.csv').open(encoding='utf-8-sig', newline='') as stream:
    rows = list(csv.DictReader(stream))
paths = [row['lean_file'] for row in rows]
assert len(paths) == len(set(paths))
assert len(rows) == len({row['module'].casefold() for row in rows})
assert set(paths) == {f.relative_to(root).as_posix() for f in (root/'PhysicsPilot').rglob('*.lean')}
imports = {line.split()[1] for line in (root/'PhysicsPilot.lean').read_text().splitlines() if line.startswith('import PhysicsPilot.')}
assert imports == {p[:-5].replace('/', '.') for p in paths}
for row in rows:
    f = root / row['lean_file']
    assert f.is_file() and row['module'] == f.stem, row
    digest = hashlib.sha256(f.read_bytes()).hexdigest()
    assert digest == row['sha256'], row['module']
    assert row['verification'] == 'STRICT EXIT=0', row['module']
    assert row['source_url'].startswith('https://'), row['module']
    assert (root / row['prior_art_record']).is_file(), row['module']
    assert digest in (root / row['audit_log']).read_text(), row['module']
print('Catalogued sources, aggregate imports and recorded SHA-256 match:', dict(Counter(row['status'] for row in rows)))
