from pathlib import Path
from fractions import Fraction as F
from math import prod
def ratio():
 P=(2,3,5,7)
 limits=(30,18,12,10)
 D=prod(p**(a+1)for p,a in zip(P,limits))
 total=prod(F(p*(p*p+4*p+1),(p-1)**3) for p in P)
 cut=0
 rows=(Path(__file__).resolve().parent/'SmoothSieveMoment.tsv').read_text().splitlines()
 assert len(rows)==prod(a+1 for a in limits)
 for i,line in enumerate(rows):
  *es,h=map(int,line.split())
  assert es==[i//(19*13*11),(i//(13*11))%19,(i//11)%13,i%11]
  t=prod(e+1 for e in es)
  assert 0<=h<=t
  cut+=prod((p-1)*p**(a-e)for p,a,e in zip(P,limits,es))*(t**3-h**3)
 r=1-F(cut,D)/total
 assert 0<r<F(3411,10000)
 return F(3411,10000)
