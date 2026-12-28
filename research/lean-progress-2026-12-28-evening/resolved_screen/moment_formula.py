from fractions import Fraction as F
from math import ceil,comb
from pathlib import Path
import json
R=10**15
h=26
def coefs(k):
 return [sum((-1)**j*comb(k,j)*((i-j+1)**k-(i-j)**k)for j in range(i)) for i in range(1,k+1)]
def fp(k,p):
 return F(sum(a*p**(k-i) for i,a in enumerate(coefs(k),1)),(p-1)**k)
def pfp_bound(k,p):
 return sum(F(abs(a),p**(i-1))for i,a in enumerate(coefs(k),1))/(1-F(1,p))**k
def factor(K,j):
 a=F(2*K,64*j)
 assert 0<=a<1
 return (1-a)**(-64)
