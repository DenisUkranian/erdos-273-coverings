#!/usr/bin/env python3
"""Replace only exact same represented histogram weights, preserve moment header
and all actual q-specific shifted price rows. Refined H remains uniform upper.
"""
from pathlib import Path
import sys
from collections import defaultdict
src=Path(sys.argv[1]);ref=Path(sys.argv[2]);out=Path(sys.argv[3]);old=src.read_text().splitlines();h=defaultdict(int)
for l in old:
 if l.startswith('h '):_,i,v=l.split();h[int(i)]=int(v)
W=sum(h.values());moment=sum(i*w for i,w in h.items())
for l in ref.read_text().splitlines():
 if l.startswith('r '):_,b,i,j,v=l.split();i,j,v=map(int,(i,j,v));assert i>=j and h[i]>=v;h[i]-=v;h[j]+=v
assert sum(h.values())==W;print('old first H moment',moment,'new',sum(i*w for i,w in h.items()),'same mass',W,flush=True)
# H=0 should not occur (n has divisor d=1 and can choose a unit residue to
# admit at every wheel), but if it did use H=1 as harmless upper to satisfy
# original getdata interface.
h[1]+=h.pop(0,0)
out.write_text(old[0]+'\n'+''.join(f'h {i} {v}\n'for i,v in sorted(h.items())if v)+''.join(l+'\n'for l in old[1:]if not l.startswith('h ')))
