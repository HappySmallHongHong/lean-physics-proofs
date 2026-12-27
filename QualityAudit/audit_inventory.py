"""Static audit of the immutable B10 archive, no Lean execution."""
import csv, io, zipfile, hashlib, re
from collections import Counter
from pathlib import Path
import sys
archive=Path(sys.argv[1]); assert hashlib.sha256(archive.read_bytes()).hexdigest()=='8f444b76e3850eb162353264f0c01ab46a5d7c93f022eccbe15d550244bde06e'
z=zipfile.ZipFile(archive)
rows=list(csv.DictReader(io.StringIO(z.read('CATALOG.csv').decode('utf-8-sig'))))
assert len(rows)==197 and len({x['module'] for x in rows})==197 and len(z.namelist())==273
sourcepaths={n for n in z.namelist() if n.startswith('PhysicsPilot/') and n.endswith('.lean')}
assert sourcepaths=={x['lean_file'] for x in rows}
imports={l.split()[1] for l in z.read('PhysicsPilot.lean').decode().splitlines() if l.startswith('import PhysicsPilot.')}
assert imports=={n[:-5].replace('/','.') for n in sourcepaths}
out=[]; co=Counter(); flags=Counter(); helpers=[]
for r in rows:
 p=r['lean_file']; src=z.read(p); s=src.decode()
 assert hashlib.sha256(src).hexdigest()==r['sha256']
 log=z.read(r['audit_log']).decode()
 assert r['sha256'] in log
 # Readable declaration audit (not a Lean parser); names are verified mechanically.
 decls=re.findall(r'(?m)^\s*(?:(private)\s+)?(?:theorem|lemma)\s+(\S+)',s)
 prints=re.findall(r'(?m)^\s*#print axioms\s+(\S+)',s)
 miss=[(pr,n) for pr,n in decls if n not in prints]
 assert all(re.search(r"\."+re.escape(n)+r"'\s+(?:depends on axioms|does not depend)",log) for n in prints)
 # Check all corresponding print dependency lists in archive for standard axioms only.
 for n in prints:
  matches=re.findall(r"'[^']*\."+re.escape(n)+r"'\s+depends on axioms:\s*\[([^\]]+)\]",log)
  assert all(set(a.strip() for a in m.split(',')) <= {'propext','Classical.choice','Quot.sound'} for m in matches)
  # same leaf names in aggregated historical log may repeat; no claim of graph resolution.
  assert matches or re.search(r"'[^']*\."+re.escape(n)+r"'\s+does not depend",log)
  co['archived_direct_prints']+=1
 # Lightweight comment removal; all retained files are ordinary source syntax.
 code=re.sub(r'/\-.*?\-/|--[^\n]*','',s,flags=re.S)
 assert not re.search(r'(?m)^\s*(?:axiom|constant)\s|\b(?:sorry|admit|native_decide)\b',code)
 patterns={'division':r'(?<!/)/(?!/)|⁻¹','sqrt':r'\bsqrt\b|√','log':r'\blog\b|log₁₀','exp':r'\bexp\b','inverse_trig':r'\b(?:arcsin|arccos|arctan)\b','rpow':r'\brpow\b|\^\s*\([0-9]+\s*/','exists':r'∃','iff':r'↔','underscore_hypothesis':r'\(_h\w*\s*:','integral':r'∫','differential':r'\b(?:deriv|HasDerivAt|HasDerivWithinAt)\b'}
 hits=[k for k,rx in patterns.items() if re.search(rx,code)]
 flags.update(hits); co['declarations']+=len(decls);co['lines']+=len(s.splitlines());co[r['status']]+=1
 for pr,n in miss:helpers.append((r['module'],n,'private' if pr else 'public'))
 out.append({'module':r['module'],'status':r['status'],'path':p,'sha256':r['sha256'],'named_declarations':len(decls),'archived_direct_prints':len(prints),'not_directly_printed':';'.join(n for _,n in miss),'flags_not_findings':';'.join(hits),'source_url':r['source_url']})
base=Path(__file__).resolve().parent
with (base/'STATIC_INVENTORY.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=out[0].keys());w.writeheader();w.writerows(out)
with (base/'STATIC_SUMMARY.txt').open('w') as f:
 f.write(f'Archive: {archive.name}\nSHA256: {hashlib.sha256(archive.read_bytes()).hexdigest()}\n273 archived files; 197 source files match catalog hashes and aggregate import set.\n')
 f.write(str(dict(co))+'\nRisk keyword counts (overlap; not defect counts): '+str(dict(flags))+'\n')
 f.write('No detected prohibited Lean escape tokens after comment removal. Archived prints use standard axioms or no axioms; compiler NOT rerun.\nDirect-print omissions:\n')
 for n,h,pr in helpers:f.write(f'{n} | {h} | {pr}\n')
print(co,flags,helpers)
