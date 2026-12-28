import os,numpy as np,sys,csv
from pathlib import Path
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'smoothwork/boost'))
from balance48 import generate
new=[f for f in ('early','mid','later')if Path('sq'+f+'.bin').exists()]
assert len(new)==3
print('rebates',new,flush=True)
files=[]
for k in ('early','mid','later','tail'):
 a=np.fromfile(k+'.bin','<u8')
 if k in ('mid','later'):
  b=np.fromfile(root/'extra61'/('reb'+k+'.bin'),'<u8');assert min(a.astype('int64')-b.astype('int64'))>=0;a-=b
 if k in new:
  b=np.fromfile('sq'+k+'.bin','<u8')
  assert len(b)==len(a) and (a>=b).all()
  a-=b
 f=Path('red'+k+'.bin').resolve()
 a.tofile(f)
 files.append(f)
r=generate(root/'goal61',root/'dualwork/boost/final/boost61.json',files,625041093849)
old=list(csv.DictReader(open(root/'extra61/balances61.csv')))
assert len(r)==len(old)==80
for f in ('early','price','balance'):
 print(f,min(int(v[f])-int(u[f])for u,v in zip(old,r)),max(int(v[f])-int(u[f])for u,v in zip(old,r)))
print(sorted((v['balance'],i,v['mass'],v['ratio17'])for i,v in enumerate(r))[:5])
with open('improved.csv','w')as f:
 c=csv.DictWriter(f,r[0]);c.writeheader();c.writerows(r)
