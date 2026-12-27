#!/usr/bin/env python3
"""Generate stable physics subject navigation from curated classifications."""
import csv,collections,argparse,io,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');p.add_argument('repo',type=Path,nargs='?',default=Path(__file__).resolve().parent);a=p.parse_args();root=a.repo.resolve()
F={
 'mechanics-fluids':('力学与流体','Mechanics & fluids'),
 'waves':('振动与波动','Oscillations & waves'),
 'thermodynamics':('热学、热力学与传热','Thermodynamics & heat transfer'),
 'electromagnetism':('电磁学与电路','Electromagnetism & circuits'),
 'optics-imaging':('光学与成像','Optics & imaging'),
 'measurement':('测量、误差与数学模型','Measurement & model uncertainty'),
}
def read(p):
 with p.open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
rs=read(root/'CATALOG.csv');over=read(root/'Topics/assignments.csv');m={r['module']:r['field'] for r in over}
assert len(over)==len(m)==len(rs) and set(m)=={r['module'] for r in rs}
assert set(m.values())<=set(F)
def clean(s):
 s=re.sub(r'\[([^\]]+)\]\(https?://[^)]+\)',r'\1',s)
 return re.sub(r'\s+',' ',s).strip().replace('|','\\|').replace('[','⟦').replace(']','⟧')
def batch(r):return 'Batch '+r['lean_file'].split('/')[1][5:] if r['lean_file'].startswith('PhysicsPilot/Batch') else 'Batch 01'
def kind(r):return '独立勘误 / Correction' if r['status']!='main' else ('竞赛 / Contest' if r['module'].startswith('PB') else '期刊 / Journal')
s=f"# 物理学科分类 / Browse physics\n\n{sum(r['status']=='main' for r in rs)} main models; {sum(r['status']!='main' for r in rs)} separate correction companions. All verify exact conditional deductions under stated idealized hypotheses, not empirical physical laws. Source paths and hashes stay unchanged. [Full CATALOG](../CATALOG.csv) · [Errata](../ERRATA.md).\n\n"
for k,(zh,en) in F.items():
 sub=[r for r in rs if m[r['module']]==k];s+=f"- [{zh} / {en}](#{k}) — {len(sub)} files\n"
for k,(zh,en) in F.items():
 sub=[r for r in rs if m[r['module']]==k]
 s+=f'\n<a id="{k}"></a>\n\n## {zh} / {en}\n\n| Module | Type | Batch | Model scope / 定理范围 | Source |\n|---|---|---|---|---|\n'
 for r in sorted(sub,key=lambda x:(x['status']!='main',batch(x),x['module'])):
  t=clean(r['formal_result']);s+=f"| [{r['module']}](../{r['lean_file']}) | {kind(r)} | {batch(r)} | {t[:250]}{'…' if len(t)>250 else ''} | [Source]({r['source_url']}) |\n"
s+='\n[Machine-readable topics](TOPICS.csv) · [Curated assignments](assignments.csv). After catalogue additions update assignments, run `python3 generate_topics.py .`, then `--check`.\n'
f=io.StringIO(newline='');w=csv.writer(f);w.writerow(['module','field','field_zh','field_en','source_type','batch','status','lean_path','sha256'])
for r in sorted(rs,key=lambda r:(m[r['module']],batch(r),r['module'])):w.writerow([r['module'],m[r['module']],*F[m[r['module']]],kind(r),batch(r),r['status'],r['lean_file'],r['sha256']])
for n,b in [('README.md',s),('TOPICS.csv',f.getvalue())]:
 out=root/'Topics'/n
 if a.check:assert out.read_bytes()==b.encode(),n
 else:out.write_bytes(b.encode())
print('Checked',len(m),'topic entries:',dict(collections.Counter(m.values())))
