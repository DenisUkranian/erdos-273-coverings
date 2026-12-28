import numpy as np
import sys
if not __debug__:raise SystemExit("assertions required")
def read(name):
 a=np.fromfile(name+'.bin','<u8')
 assert a.shape==(414351,)
 return a
v=read('ext1021')
with open('rectangles.txt') as table:
 rects=[tuple(map(int,t.split())) for t in table]
for i,(a,b,c,d,bound) in enumerate(rects):
 assert 1021<a<=b<=4093 and 31<=c<=d<=1231
 assert all(max(a,x)>min(b,y) or max(c,z)>min(d,w) for x,y,z,w,_ in rects[:i])
 gain=read(f'boost{a}_{c}')
 assert np.all(v>=gain)
 v-=gain
v.tofile('tail.bin')
