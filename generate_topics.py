#!/usr/bin/env python3
"""Generate subject navigation from canonical catalogue IDs and reviewed assignments."""
import argparse,csv,collections,io,re,pathlib
p=argparse.ArgumentParser();p.add_argument('repo',type=pathlib.Path,nargs='?',default=pathlib.Path(__file__).resolve().parent);p.add_argument('--check',action='store_true');a=p.parse_args()
root=a.repo.resolve()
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
assert len(over)==len(m)==len(rs) and set(m)=={r['module'] for r in rs} and set(m.values())<=set(F)
def clean(s):
 s=re.sub(r'\[([^\]]+)\]\(https?://[^)]+\)',r'\1',s)
 return re.sub(r'\s+',' ',s).strip().replace('|','\\|').replace('[','⟦').replace(']','⟧')
def kind(r):return '独立勘误 / Correction' if r['status']!='main' else ('竞赛 / Contest' if r['source_label'].startswith('PB') else '期刊 / Journal')
def order(r):return (r['status']!='main',r['module'])
s=f"# 物理学科分类 / Browse physics\n\n{sum(r['status']=='main' for r in rs)} main models; {sum(r['status']!='main' for r in rs)} separate correction companions. [Numbered index](../编号目录.md) · [Full catalogue](../CATALOG.csv) · [Corrections](../ERRATA.md). Main numbers and correction IDs are unique.\n\n"
for k,(zh,en) in F.items():
 sub=[r for r in rs if m[r['module']]==k];s+=f"- [{zh} / {en}](#{k}) — {len(sub)} files\n"
for k,(zh,en) in F.items():
 sub=[r for r in rs if m[r['module']]==k]
 s+=f'\n<a id="{k}"></a>\n\n## {zh} / {en}\n\n| No. | ID | Source label | Type | Model scope / 定理范围 | Source | Audit |\n|---:|---|---|---|---|---|---|\n'
 for r in sorted(sub,key=order):
  t=clean(r['formal_result'])
  s+=f"| {r['number'] or '—'} | [{r['module']}](../{r['lean_file']}) | {clean(r['source_label'])} | {kind(r)} | {t[:250]}{'…' if len(t)>250 else ''} | [Source]({r['source_url']}) | [Log](../{r['audit_log']}) |\n"
s+='\n[Machine-readable topics](TOPICS.csv) · [Curated assignments](assignments.csv).\n'
f=io.StringIO(newline='');w=csv.writer(f);w.writerow(['module','number','source_label','field','field_zh','field_en','source_type','status','lean_path','audit_log','sha256'])
for r in sorted(rs,key=lambda r:(m[r['module']],*order(r))):
 w.writerow([r['module'],r['number'],r['source_label'],m[r['module']],*F[m[r['module']]],kind(r),r['status'],r['lean_file'],r['audit_log'],r['sha256']])
for n,b in [('README.md',s),('TOPICS.csv',f.getvalue())]:
 out=root/'Topics'/n
 if a.check:assert out.read_bytes()==b.encode(),n
 else:out.write_bytes(b.encode())
print('Checked',len(m),'topic entries:',dict(collections.Counter(m.values())))
