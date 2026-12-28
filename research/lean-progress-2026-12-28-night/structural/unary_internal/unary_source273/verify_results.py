"""Independent recomposition of the decisive exact high-block reserves."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil,prod
import json
O=Path(__file__).resolve().parent;S=O.parent/'fast_latest'
r=json.loads((S/'rowwise_pure_receipt.json').read_text());M=r['M'];C=F(r['C'])
# Pure row sum: prefix rows stay aligned, identical suffix assigned to each.
def pure(k,gamma):
 A=[0]*80
 for p,c,vs in r['prefix']+[[q,c,[v]*80]for q,c,v in r['suffix']]+[[65537,150,[r['tail']]*80]]:
  z=F(1)/(1-F(c*k,100*p));f=max(gamma,z)
  for i,v in enumerate(vs):A[i]+=ceil(f*v)
 return A
E={}
for l in (S/'orders.log').read_text().splitlines():
 a=l.split()
 if a[0]=='n':E[int(a[1])]=int(a[a.index('cost')+1])
T={}
for l in (O/'higher_rank_excess.log').read_text().splitlines():
 a=l.split()
 if a[0]=='trip+':T[int(a[1])]=int(a[-1])
TT={}
for l in (O/'refine_triples.log').read_text().splitlines():
 a=l.split()
 if a[0]=='threshold':TT[int(a[1])]=int(a[a.index('excess')+1])
for name,k,gamma,ex,goal,rho in [
 ('two high axes',5,F(1),0,209060757738,6759118532),
 ('three high axes',4,F(100,87),E[13],687157248540,22216399401),
 ('three internal supports',3,F(50,41),E[9],450665309614,14570406608),
 ('triangle or four high axes',2,F(200,169),E[7]+TT[15],67312643555,2176277085),
 ('common region generic',4,F(100,83),E[13]+T[40],307221343921,9932736787),
 ('common region refined',4,F(25,21),E[13]+TT[30],353158619593,11417929392)]:
 A=pure(k,gamma)
 if name=='triangle or four high axes' or name=='common region refined':
  theta=15 if name.startswith('triangle')else 30;t=7 if theta==15 else 13
  J=json.loads((O/'refine_triples.json').read_text())['rows'][str(theta)]
  A=[v+ceil(gamma*(E[t]+z))for v,z in zip(A,J)]
 else:A=[v+ceil(gamma*ex)for v in A]
 i=A.index(max(A));gap=M-max(A)
 assert (gap,int(gap/C))==(goal,rho)
 print(name,'PASS',gap,rho,'row',i)
# Direct unary result uses the separately replayed exact pivot exponent/phase composition.
l=next(x for x in (O/'hinge_budget.log').read_text().splitlines()if x.startswith('H [31] k 8 row '))
g=int(l.split()[l.split().index('reserve')+1])
assert g==379650867825 and int(g/C)==12274447123
print('singleton actual unary k8 PASS',g,int(g/C))
P=[2,3,5,7,11,13,17,19,23,29,31,37]
c=F(10,9)*prod(F(p,p-1)**2 for p in P)
assert c==F(10319775578685444001,205426954327818240)<51
print('explicit uniform two-form sieve constant',c)
