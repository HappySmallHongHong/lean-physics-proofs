#!/usr/bin/env python3
"""Check canonical IDs, exact source hashes, aggregate, and current evidence."""
import csv,hashlib,re
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
with (root/'CATALOG.csv').open(encoding='utf-8-sig',newline='') as f:rows=list(csv.DictReader(f))
paths=[r['lean_file'] for r in rows];ids=[r['module'] for r in rows]
assert len(paths)==len(set(paths))==len(ids)==len(set(ids))
assert len(rows)==len({r['source_label'].casefold() for r in rows})
assert set(paths)=={f.relative_to(root).as_posix() for f in (root/'PhysicsPilot').rglob('*.lean')}
imports=[line.split()[1] for line in (root/'PhysicsPilot.lean').read_text().splitlines() if line.startswith('import PhysicsPilot.')]
assert imports==[p[:-5].replace('/','.') for p in paths]
main=corr=0
for row in rows:
 if row['status']=='main':
  main+=1;id=f'N{main:04}';start=(main-1)//50*50+1;group=f'Range{start:04}_{start+49:04}';assert row['number']==str(main)
 else:
  assert row['status']=='correction - not counted'
  corr+=1;id=f'C{corr:04}';group='Corrections';assert not row['number']
 assert row['module']==id
 assert row['lean_file']==f'PhysicsPilot/{group}/{id}.lean'
 assert row['namespace']==row['lean_file'][:-5].replace('/','.')
 assert row['audit_log']==f'Verification/{group}/{id}.log'
 f=root/row['lean_file'];assert f.is_file()
 assert re.findall(r'^namespace\s+([^\s]+)',f.read_text(),re.M)==[row['namespace']]
 digest=hashlib.sha256(f.read_bytes()).hexdigest()
 assert digest==row['sha256'] and row['verification']=='STRICT EXIT=0',id
 assert row['source_url'].startswith('https://') and (root/row['prior_art_record']).is_file()
 assert digest in (root/row['audit_log']).read_text(),id
 assert (root/row['audit_log']).read_text().endswith('EXIT=0\n')
print('Canonical sources, namespaces, aggregate and SHA-256 match:',dict(Counter(r['status'] for r in rows)))
