#!/usr/bin/env python3
"""Audit 11 named omissions on temporary copies; no original source modified."""
import argparse,csv,hashlib,pathlib,re,subprocess,tempfile
p=argparse.ArgumentParser()
p.add_argument('repo',type=pathlib.Path)
p.add_argument('log',type=pathlib.Path)
p.add_argument('--prepare-only',action='store_true')
a=p.parse_args(); repo=a.repo.resolve()
groups={
'AnjosFibonacciNetworkDuality':('PhysicsBatch02.AnjosFibonacciNetworkDuality',['positive']),
'AlJaberStepwiseCapacitor':('PhysicsBatch03.AlJaberStepwiseCapacitor',['stored_formula']),
'FaderoLITETiltMonotonic':('FaderoLITETiltMonotonic',['positive_coefficient']),
'GaussianSparrowResolution':('PhysicsBatch03.GaussianSparrowResolution',['g_hasDeriv','g_deriv','g_second','pair_deriv']),
'PB2023Q20':('PhysicsBatch05.PB2023Q20',['bounds5','sqrt2bounds','sqrt3bounds','bounds35']),
}
rows={r['module']:r for r in csv.DictReader((repo/'CATALOG.csv').open(encoding='utf-8-sig',newline=''))}
allowed={'propext','Classical.choice','Quot.sound'}
sha=lambda b: hashlib.sha256(b).hexdigest()
with a.log.open('w') as log,tempfile.TemporaryDirectory(prefix='physics-helper-audit-') as td:
 total=0
 def write(s): print(s,file=log,flush=True)
 write('Pinned Lean 4.19.0; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b')
 for name,(namespace,names) in groups.items():
  row=rows[name]; source=repo/row['lean_file']; orig=source.read_bytes()
  assert sha(orig)==row['sha256'], f'source SHA mismatch: {name}'
  marker=('end '+namespace).encode()
  assert orig.count(marker)==1
  insertion=''.join(f'#print axioms {n}\n' for n in names).encode()
  changed=orig.replace(marker,insertion+marker)
  assert changed.replace(insertion,b'',1)==orig
  target=pathlib.Path(td)/(name+'.lean'); target.write_bytes(changed)
  write(f'\nSOURCE {row["lean_file"]} SHA256 {sha(orig)}')
  write(f'TEMP COPY SHA256 {sha(changed)}; only inserted print lines, reversible to exact original')
  if a.prepare_only:
   write('PREPARED ONLY; kernel not run');continue
  r=subprocess.run(['lake','env','lean','-DwarningAsError=true',str(target)],cwd=repo,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  write(r.stdout);write(f'EXIT={r.returncode}')
  assert r.returncode==0 and not re.search(r'(?:error:|warning:|sorryAx)',r.stdout),name
  for n in names:
   matches=re.findall(r"'([^']*\."+re.escape(n)+r")'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",r.stdout)
   assert len(matches)==1,(name,n,matches)
   deps={v.strip() for v in matches[0][1].split(',') if v.strip()}
   assert deps<=allowed,(name,n,deps)
   write(f'NEW DIRECT AUDIT {matches[0][0]}: {", ".join(sorted(deps)) or "no axioms"}')
   total+=1
  assert source.read_bytes()==orig
 write(f'ACTUAL NEW DIRECT AUDITS: {total}/11')
 assert a.prepare_only or total==11
