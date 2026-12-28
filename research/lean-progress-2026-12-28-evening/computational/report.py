from pathlib import Path
from fractions import Fraction as F
import ast
root=Path(__file__).resolve().parent
M=22775667648587
C=F(256547291,8294400)
w=F(6239160,1758267269)
z=(root/'extra.log').read_text().splitlines()
def at(q):return ast.literal_eval(next(s.split(' ',2)[2]for s in z if s.startswith('to %d '%q)))
a,b=at(251),at(65521)
h={int(s.split()[1]):int(s.split()[3])for s in z if s.startswith('k ')}
assert h.keys()==a.keys()==b.keys()==set(range(5,13))
for line in (root/'ten.log').read_text().splitlines():
 key,f,*prices=map(int,line.split()[1:])
 assert len(prices)==8
 gaps={i:M-v-b[i]+a[i]-h[i]for i,v in enumerate(prices,5)}
 def cert(k):
  g=gaps[k];assert g>0
  n=(g*w.denominator-1)//(M*w.numerator)+1
  t=(n-1)*w
  return k,g,n,int((g-t*M)/(C*(1-t)))
 print(key,cert(5),cert(max(k for k in gaps if gaps[k]>0)))
