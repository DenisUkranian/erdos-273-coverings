from fractions import Fraction as F
from math import ceil
import json,csv,sys
from pathlib import Path
if not __debug__:raise RuntimeError
P=Path(__file__).resolve().parent
H,E,R=map(Path,sys.argv[1:4])
# Reproduce the exact envelope, whose coefficients need not be attained
# by the profiles that will minimize the next comparison.
rows=list(csv.DictReader((E/'restricted.csv').open()))
data=json.loads((H/'up61.json').read_text())
z=[int(t["balance"]) for t in rows]
m=[int(t["mass"]) for t in rows]
assert len(data)==len(rows)==80 and min(z)>0
assert all(int(t['id'])==i for i,t in enumerate(rows))
env=[F(0)]*24
for i in sorted(range(80),key=lambda j:z[j]):
 def estimate(vec):
  assert len(vec)==24 and 0<=min(vec)<=max(vec)<=192
  return [max(a,F(b*z[32],192*z[i]))for a,b in zip(env,vec)]
 env=min((estimate(vec)for vec in data[i][1]),key=sum)
assert min(env)>0
gamma=[min(max([F(1)]+[F(b,192)/e for b,e in zip(vec,env)])for vec in row[1])for row in data]
assert all(1<=g<=F(t,z[32]) for g,t in zip(gamma,z))
charges=list(csv.DictReader((R/'charges.csv').open()))
assert len(charges)==80 and all(int(c['id'])==i and int(c['mass'])==m[i] for i,c in enumerate(charges))
S=10**18
prices=[[]for _ in range(4)]
def upper(g,t):return (g.numerator*t+g.denominator-1)//g.denominator
for row in (line.split()for line in (P/'charges.log').read_text().splitlines()):
 if len(row)!=6 or row[0]not in ('0','1','2','3'):continue
 r,l,num,tail,total,d=map(int,row)
 assert 0<l<S and 0<=num+tail<total<=d*10**21
 prices[r].append((l,d,[upper(g,d)for g in gamma]))
for k in range(9):
 y=[int(c['z'+str(k)])for c in charges]
 assert all(a<=b for a,b in zip(y,m))
 if k:assert all(a<=b for a,b in zip(y,last))
 last=y
 for r in sorted({0,min(k,3)}):
  best=(0,)
  for l,d,fees in prices[r]:
   e=[a-b for a,b in zip(y,fees)]
   if min(e)<=0:continue
   n,row=min((-((-a*S)//(l*b)),i)for i,(a,b)in enumerate(zip(e,m)))
   t=(n-1)*l
   assert 0<=t<S
   density,worst=min(((a*S-t*b)*6480000//((S-t)*46701523),i)for i,(a,b)in enumerate(zip(e,m)))
   best=max(best,(n,density,l,d,row,worst))
  if best[0]==0:
   print('k',k,'r',r,'no positive bound')
   continue
  n,h,l,d,row,worst=best
  print('k',k,'r',r,'lambda18',l,'loss15',d,'supports',n,'density15',h,'row',row,'density-row',worst)
