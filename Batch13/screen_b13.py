import json,zipfile,pathlib,hashlib,re,collections
P=pathlib.Path.cwd(); S=P.parent/'b26-shared'; M=P.parent/'b25-finalize/final_expected'
PAT={
'Q10':['dipole','opposite charge','coulomb & symmetry','electric field & symmetric','pb2014q10'],
'Q16Q17':['average acceleration & 60 & 40 & 10','average velocity & 60 & 40','toy car & 60','pb2014q16','pb2014q17'],
'Q18':['17.8 & density','2225/3','17.8 & 4 & 3 & 2 & density','pb2014q18'],
'Q20':['friction & 62 & 38','52.88','pb2014q20','static equilibrium & friction'],
'Q27':['planet & density & radius','surface gravity','uniform density & gravity','pb2014q27'],
'Q37':['458.7','physicsbowlium','root-mean-square & speed','rms & molar','pb2014q37'],
'Q38':['capacitor & 3000 & 1000','capacitor & 12 & 3 & switch','rc circuit','pb2014q38','switch & 10 & 9 & capacitor'],
'Q48':['632.8 & slit','single slit','diffraction & 1.25','pb2014q48'],
'Q49':['rolling without slipping','rolling & friction & angular','disk & slip','pb2014q49'],
'Q50':['doppler & relativity','doppler & clock','proper time & light','retarded time & clock','pb2014q50'],
'Hazen':['hazen','porosity & 0.26','porosity & 0.16 & conductivity'],
'Carreau':['carreau','yasuda','viscosity & shear & half'],
'PMV':['operative temperature','pmv & temperature','3.4665','0.174 & thermal'],
'Urban':['two wavelength & absorption','two-wavelength & absorption','differential absorption','beer & lambert','epsilon & sigma & intensity & log'],
'Secchi':['secchi','0.14 & reflectance','lake & attenuation'],
'Midilli':['midilli','kuçuk','kucuk','drying & moisture ratio'],
'Churchill':['churchill','bernstein & nusselt','282000','nusselt'],
'Visibility':['fringe visibility','interference & visibility','mode & intensity & contrast','visibility & sqrt','visibility & intensity'],
'Mixture':['thermal conductivity & series & parallel','arithmetic & harmonic & thermal','mass fraction & density & conductivity','mixture & perpendicular'],
'Schroeder':['schroeder','schröder & frequency','reverberation & frequency','2000 & reverberation'],
}
patterns={k:[[t.strip().lower() for t in p.split('&')] for p in v] for k,v in PAT.items()}
def scan(name,files):
 hits=collections.defaultdict(list); n=0
 for p,b in files:
  if not str(p).lower().endswith(('.lean','.md','.txt','.csv','.json','.jsonl')) or len(b)>50_000_000:continue
  n+=1;s=(str(p)+'\n'+b.decode('utf-8',errors='ignore')).lower()
  for k,ps in patterns.items():
   if any(all(t in s for t in pp) for pp in ps):hits[k].append(str(p))
 print(name,'eligible',n,'counts',dict((k,len(v)) for k,v in hits.items()))
 for k,paths in hits.items():
  for p in paths:print(name,k,p)
def zipped(z):
 with zipfile.ZipFile(z) as f:
  print('archive',z.name,len([n for n in f.namelist() if not n.endswith('/')]),hashlib.sha256(z.read_bytes()).hexdigest())
  for n in f.namelist():
   if not n.endswith('/') and n.lower().endswith(('.lean','.md','.txt','.csv','.json','.jsonl')):yield n,f.read(n)
def fs(root):
 for p in root.rglob('*'):
  if p.is_file() and p.suffix.lower() in ('.lean','.md','.txt','.csv','.json','.jsonl') and '/.git/' not in str(p) and '/.lake/' not in str(p.relative_to(root)):yield p.relative_to(root),p.read_bytes()
scan('physics_B12',zipped(P/'Physics_Batch12_FINAL_VERIFIED.zip'))
scan('mathematics_B25',fs(M))
scan('Mathlib',fs(S/'repo/.lake/packages/mathlib/Mathlib'))
for z in sorted((P/'corpora').glob('*.zip')):scan(z.stem,zipped(z))
for z in sorted((S/'corpora').glob('*.zip')):scan(z.stem,zipped(z))
w=S/'corpora/Workbook.json'; data=json.loads(w.read_text());print('Workbook',len(data),hashlib.sha256(w.read_bytes()).hexdigest())
for k,ps in patterns.items():
 found=[]
 for i,row in enumerate(data):
  s=json.dumps(row,ensure_ascii=False).lower()
  if any(all(t in s for t in pp) for pp in ps):found.append(i)
 print('Workbook',k,len(found),found)
