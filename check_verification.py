#!/usr/bin/env python3
"""Validate actual numbered Lean outputs, expected names, source hashes and standard axiom set."""
import argparse,csv,hashlib,pathlib,re,collections,json
ROOT=pathlib.Path(__file__).resolve().parent
PAT=re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",re.M)
ALLOWED={'propext','Classical.choice','Quot.sound'}
COMPILER='6caaee842e94'
MATHLIB='c44e0c8ee63ca166450922a373c7409c5d26b00b'
DECL=re.compile(r'^(?:private\s+|protected\s+|noncomputable\s+|local\s+)*(?:theorem|lemma)\s+([^\s:(]+)',re.M)
def parse(output):
 assert not re.search(r'\b(?:warning|error):',output),output[-600:]
 rows=[]
 for m in PAT.finditer(output):
  a=tuple(sorted(x.strip() for x in (m.group(2) or '').split(',') if x.strip()))
  assert set(a)<=ALLOWED,(m.group(1),a)
  rows.append((m.group(1),a))
 assert len(rows)==len({name for name,_ in rows})
 # Reject unknown/unparsed quote lines describing dependencies, rather than skipping.
 assert len(rows)==len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",output,re.M))
 return rows
def expected_names(source,namespace):
 code=source.read_text()
 names=DECL.findall(code)
 printed=re.findall(r'^#print axioms\s+([^\s]+)',code,re.M)
 assert len(names)==len(set(names)) and set(names)==set(printed),source
 assert len(names)==len(printed),source
 return {namespace+'.'+n for n in names}
def normalize_private(name,ns):
 if name.startswith('_private.'):
  # Lean's generated private prefix encodes file module and numeric hygiene suffix.
  m=re.fullmatch(r'_private\.'+re.escape(ns)+r'\.\d+\.('+re.escape(ns)+r'\..+)',name)
  assert m,name
  return m.group(1)
 return name
def verify_one(row,output):
 source=ROOT/row['lean_file'];ns=row['namespace']
 reports=parse(output)
 normalized={normalize_private(x,ns) for x,_ in reports}
 assert normalized==expected_names(source,ns),(row['module'],normalized,expected_names(source,ns))
 assert len(reports)==len(normalized)
 return reports
def read_catalog():
 with (ROOT/'CATALOG.csv').open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
def main():
 p=argparse.ArgumentParser();p.add_argument('--live-dir',type=pathlib.Path);p.add_argument('--inventory',action='store_true');a=p.parse_args()
 rows=read_catalog();inventory=[]
 for row in rows:
  if a.live_dir:
   log=(a.live_dir/(row['module']+'.log')).read_text()
  else:
   log=(ROOT/row['audit_log']).read_text()
   assert log.endswith('EXIT=0\n') and f'Source: {row["lean_file"]}\n' in log
   assert f'SHA256: {row["sha256"]}\n' in log and COMPILER in log and MATHLIB in log
  reports=verify_one(row,log)
  for name,axioms in reports:inventory.append(dict(id=row['module'],qualified_name=name,axioms=';'.join(axioms)))
 expected_total=sum(len(expected_names(ROOT/r['lean_file'],r['namespace'])) for r in rows)
 assert len(inventory)==expected_total
 if not a.live_dir:
  atext=(ROOT/'Verification/AGGREGATE.log').read_text()
  assert atext.endswith('EXIT=0\n') and f'SHA256: {hashlib.sha256((ROOT/"PhysicsPilot.lean").read_bytes()).hexdigest()}\n' in atext and COMPILER in atext and MATHLIB in atext
  assert not re.search(r'\b(?:warning|error):',atext)
  q=(ROOT/'QualityAudit/EXTRA_AXIOMS.log').read_text()
  assert q.endswith('EXIT=0\n') and len(parse(q))==7 and COMPILER in q and MATHLIB in q
  manifest=ROOT/'Verification/MANIFEST.sha256'
  if manifest.exists():
   paths=set()
   for ln in manifest.read_text().splitlines():
    sha,path=ln.split('  ',1);assert path not in paths;paths.add(path)
    assert hashlib.sha256((ROOT/path).read_bytes()).hexdigest()==sha,path
   wanted={r['audit_log'] for r in rows}|{'Verification/AGGREGATE.log','QualityAudit/EXTRA_AXIOMS.log'}
   assert paths==wanted
  if a.inventory:
   dest=ROOT/'QualityAudit/AXIOM_INVENTORY.csv'
   with dest.open('w',encoding='utf-8',newline='') as f:
    w=csv.DictWriter(f,fieldnames=list(inventory[0]));w.writeheader();w.writerows(inventory)
  else:
   with (ROOT/'QualityAudit/AXIOM_INVENTORY.csv').open(encoding='utf-8',newline='') as f:assert list(csv.DictReader(f))==inventory
 stats=collections.Counter('standard' if r['axioms'] else 'none' for r in inventory)
 print('Actual numbered axiom reports',dict(stats),'total',len(inventory),'modules',len(rows),'live' if a.live_dir else 'recorded')
if __name__=='__main__':main()
