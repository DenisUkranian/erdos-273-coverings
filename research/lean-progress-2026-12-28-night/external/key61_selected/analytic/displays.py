from fractions import Fraction as F
from math import ceil
import csv
def report(A,T,a0,t0):
 cap=lambda p:165 if p<=61 else 150 if p<=127 else 135 if p<=331 else 150 if p<=631 else 185 if p<=65536 else 150
 L=10**15
 rows=list(csv.DictReader(open('improved.csv')))
 assert len(rows)==80 and min(int(row['balance'])for row in rows)==7480318718637
 base=[(int(row['mass']),int(row['balance'])-371797289454) for row in rows]
 assert min(m for m,_ in base)>=43359107660616
 w=F(1185921,323545760000);C=F(46701523,6480000)
 e=lambda a,b:F(cap(a),100*a)*(A+F(cap(b),100*b)*T)
 f=F(165,3100)*(a0+F(165,3700)*t0)
 vals=[0,ceil(f),ceil(e(31,37)+e(31,41))]
 gg=[]
 for j,d in enumerate(vals):
  t=min(F(z-d,m)for m,z in base)
  g=ceil(t*10**17)
  n=ceil(t/w);v=(n-1)*w
  dens=min(int((z-d-v*m)/(1-v)/C) for m,z in base)
  print('pairs',j,'price',d,'gap',min(z for m,z in base)-d,'ratio17',g,'local',n,'density15',dens)
  gg.append(g)
 return gg
if __name__=='__main__':report(2960588747276,1114886262456162,2943139357595,906024901994009)
