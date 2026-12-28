from fractions import Fraction as F
from math import ceil,prod
import sys,os
from pathlib import Path
from math import isqrt
def sieve(n):
 a=bytearray([1])*(n+1)
 for p in range(2,isqrt(n)+1):
  if a[p]:a[p*p::p]=bytes((n-p*p)//p+1)
 return [p for p in range(2,n+1) if a[p]]
ps=sieve(65536)
V=10**28
def up(x,y):return (x+y-1)//y
def price(start=503,caplate=170,hh=12000):
 # piecewise affine cost array for each possible H by forward differences
 L=10**16;sh=[0]*(hh+2);g=V;F1=V;d={0:V};C=0;lin=0
 for q in ps:
  if q<31:continue
  if q>65536:break
  c=215 if q<=251 else 190 if q<=start else caplate
  if q>start:
   for k,a in d.items():
    A=(k+1)*c;B=(q-1)*(c-100);h=B//A+1
    if h<=hh:
     sh[h]+=up((A*h-B)*a*L,100*(q-1)*V)
     sh[h+1]+=up((B-A*(h-1))*a*L,100*(q-1)*V)
   # E[(K+1)[K>24]] <= 26 E[3^K]/3^25
   C+=up(g*c*26*L,100*(q-1)*V*3**25)
  price0=(c*F1)
  lin+=up(price0,100*(q-1))
  F1+=up(c*V,100*(q-1))
  g+=up(g*2*c,100*(q-3))
  e=[0]*25
  for k,a in d.items():
   e[k]+=up((100*q-c)*a,100*q)
   for j in range(1,25-k):
    e[k+j]+=up(c*(q-1)*a,100*q**(j+1))
  d=dict(enumerate(e))
 price=[];a=C;b=0
 for s in sh:
  a+=s;b+=a;price.append(b)
 return price,g,lin
