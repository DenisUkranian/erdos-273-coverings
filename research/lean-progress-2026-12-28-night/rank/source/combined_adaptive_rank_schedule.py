#!/usr/bin/env python3
"""All-prime schedule exact coefficients for mixed-only scalar DP."""
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()));from external import *
K=int(sys.argv[1]);Qcut=int(sys.argv[2]);assert 1<=K<=20 and 0<=Qcut<=65536
R=10**24;SS=10**42;g=SS;T=0
for q in ps:
 if q<=65536:continue
 T+=up(2000000*g,(q-1)**3);g+=up(3*g*(7*q*q-2*q+1),2*(q-1)**3)
j=23;r=F(64*j,64*j-22)**64;assert r<4
C=ceil(R*K**3*(F(up(T,10**6),SS)+F(4*g)*r/(SS*(1-r/4)*j*2**(2*j))))
tab,*_=getdata('multi.log');qs=[q for q in ps if 31<=q<=65536];cap=[tab[q][0]if q<=1531 else 160 for q in qs]
shifts={int(p):int(j)for p,j in (l.split()for l in open("shifts.txt"))};k3=C;su=C;k1=0;arr=[]
for q,b in reversed(list(zip(qs,cap))):
 j=shifts[q];c=F(b*(q-1),100*(q-1)+b*j);cn,cd=c.numerator,c.denominator;assert c>1 and j>=0;E=7 if q<100 else 4 if q<1000 else 3
 rem=shape(q,3)+F(1,q)-sum(F((q-1)*(e+1)**3,q**(e+1))for e in range(1,E+1));assert rem>=0
 a=ceil(k3*rem)
 arr.append((q,cn,cd,E,j,k3,k1,su,a))
 # Bounds on the actual finite mixed-only K* recursion, using K*T/(q−1).
 k3=ceil(R*c**3*4*K**3/(27*(c-1)**2*(q-1)**3)+(1+c*shape(q,3))*k3)
 k1=ceil(R*c*K/(q-1)+(1+c/(q-1))*k1)
 su=ceil((1+c*shape(q,3))*su)
print(K,len(qs),R,C,Qcut)
for x in reversed(arr):print(*x)
