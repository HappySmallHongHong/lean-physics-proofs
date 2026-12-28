import collections,json,pathlib,zipfile,hashlib,os
root=pathlib.Path('.')
patterns={k:[tuple(x.strip() for x in v.split('&')) for v in values] for k,*values in (line.strip().split('|') for line in (root/'candidate/SCREEN_PATTERNS.txt').read_text().splitlines())}
def match(key,body):return any(all(s in body for s in group) for group in patterns[key])
def scan(label,items):
 n=0;hits=collections.Counter()
 for path,body in items:
  if not path.endswith(('.lean','.md','.csv','.jsonl','.txt')):continue
  n+=1; body=(path+'\n'+body).lower()
  for key in patterns:
   if match(key,body): hits[key]+=1;print(label,key,path)
 print(label,'eligible_files',n,'hit_totals',dict(hits))
def fileiter(p):
 for base,dirs,files in os.walk(p):
  dirs[:]=[d for d in dirs if d not in ('.lake','.git')]
  for name in files:
   f=pathlib.Path(base,name)
   if f.suffix in ('.lean','.md','.csv','.jsonl','.txt'):
    yield str(f.relative_to(p)),f.read_text(errors='ignore')
scan('prior-physics',fileiter(root/'repo'))
scan('Pinned-Mathlib',fileiter(root/'repo/.lake/packages/mathlib/Mathlib'))
for zfile in sorted((root/'corpora').glob('*.zip')):
 with zipfile.ZipFile(zfile) as z:
  scan(zfile.stem,((n.split('/',1)[-1],z.read(n).decode(errors='ignore')) for n in z.namelist() if not n.endswith('/') and n.endswith(('.lean','.md','.csv','.jsonl','.txt'))))
  print('archive',zfile.stem,len([f for f in z.infolist() if not f.is_dir()]),hashlib.sha256(zfile.read_bytes()).hexdigest())
p=root/'corpora/lean_workbook.json'
entries=json.loads(p.read_text());print('Workbook',len(entries),hashlib.sha256(p.read_bytes()).hexdigest())
hits=collections.defaultdict(list)
for i,x in enumerate(entries):
 txt=json.dumps(x,ensure_ascii=False).lower()
 for key in patterns:
  if match(key,txt):hits[key].append(i)
for k in patterns:print('Workbook',k,len(hits[k]),hits[k])
