#!/usr/bin/env python3
"""Search accepted modules and documented exclusions/aliases from the local repository."""
import argparse
import csv
import re
import unicodedata
from pathlib import Path

root = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('terms', nargs='+', help='case-insensitive literal terms; all must match (use quotes for a phrase)')
p.add_argument('--limit', type=int, default=30)
p.add_argument('--exclude-docs', action='store_true', help='only search catalogue rows')
args = p.parse_args()
def normalized(s):
    return unicodedata.normalize('NFKC', s).casefold()
terms = [normalized(t) for t in args.terms]
def matches(s):
    s = normalized(s)
    return all(t in s for t in terms)
def compact(s, maxlen=220):
    s = re.sub(r'\s+', ' ', s).strip()
    return s if len(s) <= maxlen else s[:maxlen-1]+'…'

with (root/'CATALOG.csv').open(encoding='utf-8-sig', newline='') as f:
    rows = list(csv.DictReader(f))
hits = [row for row in rows if matches(' '.join(row.values()))]
print(f'Catalogue matches: {len(hits)}')
for row in hits[:args.limit]:
    status = row.get('counted', row.get('status', '?'))
    path = row.get('lean_path', row.get('lean_file', '?'))
    source = row.get('source_urls', row.get('source_url', ''))
    target = row.get('formal_target') or row.get('formal_result') or row.get('description', '')
    print(f'{row["module"]} [{status}] {path}\n  {compact(target)}\n  {compact(source)}')
if not args.exclude_docs:
    docs = []
    for f in sorted(root.rglob('*.md')):
        rel = f.relative_to(root)
        if any(x.startswith('.') for x in rel.parts):
            continue
        if f.name in ('CATALOG.md', 'CONTRIBUTING.md', 'RELEASE_CHECKLIST.md'):
            continue
        lines = f.read_text(encoding='utf-8', errors='replace').splitlines()
        for n,line in enumerate(lines):
            if matches(line):
                docs.append((rel,n+1,compact(line)))
    print(f'Source and exclusion document line matches: {len(docs)}')
    for rel,n,line in docs[:args.limit]:
        print(f'{rel}:{n}: {line}')
print('Literal search is a first-pass aid, NOT evidence of semantic uniqueness or absence from public Lean.')
