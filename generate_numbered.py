#!/usr/bin/env python3
"""Generate the one canonical numbered navigation and portable guide."""
import argparse,csv,pathlib,io,zipfile,hashlib,re
ROOT=pathlib.Path(__file__).resolve().parent
SUBJECT="物理lean形式化建模"
WIDTH=50
def read(name):
 with (ROOT/name).open(encoding='utf-8-sig',newline='') as f:return list(csv.DictReader(f))
def clean(s):return re.sub(r'\s+',' ',s).strip().replace('|','\\|')
def generate():
 topics={r['module']:r for r in read('Topics/TOPICS.csv')}
 rows=read('CATALOG.csv');main=[r for r in rows if r['status']=='main'];corr=[r for r in rows if r['status']!='main']
 assert [int(r['number']) for r in main]==list(range(1,len(main)+1))
 index=[f'# {SUBJECT} · 编号目录','',f'共 {len(main)} 项主模型，每 50 项一组；{len(corr)} 个勘误单独编号，不计入主项。','', '[项目首页](README.md) · [学科导航](Topics/README.md) · [总清单](CATALOG.csv) · [独立勘误](ERRATA.md) · [下载编号文件夹](编号文件夹.zip)','', '编号目录中的源码文件和日志采用唯一 ID；解压编号文件夹至项目根目录可逐项浏览。','']
 pages={}
 home=[f'# {SUBJECT} · 编号目录','',f'主项 {len(main)} 个，独立勘误 {len(corr)} 个。','', '[项目首页](../README.md) · [学科导航](../Topics/README.md) · [完整清单](../CATALOG.csv) · [独立勘误](../ERRATA.md)','']
 for start in range(0,len(main),50):
  group=main[start:start+50];label=f'{start+1}-{start+50}'
  home.append(f'- [{label}]({label}/README.md) · {len(group)} 项')
  section=[f'# {SUBJECT} · {label}','', '[全部编号](../README.md) · [项目首页](../../README.md)','', '| 编号 | ID | 来源标识 | 主题 | 核验 |','|---:|---|---|---|---|']
  index.extend([f'<details{" open" if start==0 else ""}>',f'<summary><strong>{label}</strong></summary>','','| 编号 | ID | 来源标识 | 主题 | 核验 |','|---:|---|---|---|---|'])
  for i,r in enumerate(group,start+1):
   f=r['lean_file'];log=r['audit_log'];id=r['module'];topic=topics[id]['field_zh'];src=clean(r['source_label'])
   assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest()==r['sha256'] and (ROOT/log).is_file()
   section.append(f'| [{i}]({i}/README.md) | [{id}](../../{f}) | {src} | {topic} | [日志](../../{log}) |')
   index.append(f'| [{i}]({f}) | {id} | {src} | {topic} | [日志]({log}) |')
   pages[f'{SUBJECT}/{label}/{i}/README.md']='\n'.join([f'# {SUBJECT} {i} · {id}','','来源标识：'+src,'主题：'+topic,'', f'[Lean 源码](../../../{f}) · [实际编译日志](../../../{log}) · [原始来源]({r["source_url"]})','',f'[返回 {label}](../README.md) · [全部编号](../../README.md)',''])
  pages[f'{SUBJECT}/{label}/README.md']='\n'.join(section)+'\n';index.extend(['','</details>',''])
 pages[f'{SUBJECT}/README.md']='\n'.join(home)+'\n'
 index.extend(['## 独立勘误','', '[全部独立勘误与核验](ERRATA.md)。','', '| ID | 来源标识 | 日志 |','|---|---|---|'])
 for r in corr:index.append(f"| [{r['module']}]({r['lean_file']}) | {clean(r['source_label'])} | [日志]({r['audit_log']}) |")
 data=io.BytesIO()
 with zipfile.ZipFile(data,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
  for k,v in sorted(pages.items()):
   zi=zipfile.ZipInfo(k,(1980,1,1,0,0,0));zi.compress_type=zipfile.ZIP_DEFLATED;zi.external_attr=0o644<<16
   z.writestr(zi,v.encode('utf-8'))
 return {'编号目录.md':('\n'.join(index)+'\n').encode(),'编号文件夹.zip':data.getvalue()},len(pages)
p=argparse.ArgumentParser();p.add_argument('--check',action='store_true');a=p.parse_args()
data,count=generate()
for k,b in data.items():
 f=ROOT/k
 if a.check:assert f.read_bytes()==b,k
 else:f.write_bytes(b)
print(count,'pages, canonical numbered guide verified' if a.check else 'generated')
