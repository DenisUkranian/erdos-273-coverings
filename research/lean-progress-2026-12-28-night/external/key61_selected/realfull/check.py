from fractions import Fraction as F
from pathlib import Path
from math import ceil
from sys import argv
root=Path(__file__).resolve().parent
N=300000
m,cost,prop=map(int,(root/'bound.txt').read_text().split())
assert(m,cost,prop)==(43399738971919,7088988577106,367726531755576371290986)
n,total,nz=map(int,Path(argv[1]).read_text().split())
assert n==N and 0<=total<=N*10**9 and 0<=nz<=N
avg=F(total,N*10**9)
a=F(84,1000)
h=F(95,1000)
ex=N*(h-a)**2/(2*h)
assert ex>256*F(7,10)
price=ceil(prop*h/10**9)
assert price+cost<m
print('sample',n,'sum',total,'positive',nz,'mean',avg,'mean ceiling in 1e-12',ceil(avg*10**12))
print('test threshold',a,'null',h,'exp(-x) x=',ex)
print('if mean below null, cost at most (1e-15)',price+cost,'slack',m-price-cost)
print('reject null' if avg<=a else 'inconclusive')
