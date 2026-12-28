"""Consequences of proof3 for a minimum defect of exactly three."""
from pathlib import Path
from fractions import Fraction as F
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
M=22775667648587
C=F(256547291,8294400)
g=195647617854
t=F(858,100000)
c={int(q):int(a) for _,q,a,*v in (r.split() for r in (root/'multi.log').read_text().splitlines() if r.startswith('q '))}
prices=[]
for line in (root/'shifts.txt').read_text().splitlines():
 q,u=map(int,line.split())
 b=c[q] if q<=1531 else 160
 prices.append((F(b*(q-1),q*(100*(q-1)+b*u)),q))
prices.sort(reverse=True)
w=prices[0][0]*prices[1][0]
assert w==F(6239160,1758267269)
cut=t-2*w
assert w*max(prices[0][0],F(1,31))<cut
assert F(3,2*65536)*prices[0][0]<cut
P=[(a,p) for a,p in prices if a*prices[0][0]>cut]
pairs=sorted([(a*b,p,q) for a,p in P for b,q in P if p<q and a*b>cut],reverse=True)
print('D5>=3 density',int((g-2*w*M)/((1-2*w)*C)))
print('D5=3 shape or D5>=4 density',int((g-t*M)/((1-t)*C)))
for j in range(3):
 threshold=(t-j*w)/(3-j)
 D=[(p,q)for a,p,q in pairs if a>threshold]
 print(j+1,len(D),max(q for p,q in D),D)
 assert len(D)==(4,6,34)[j]
