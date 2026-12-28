#!/usr/bin/env python3
"""Regenerate original exact matrix with new proven row masses (no search)."""
import sys,io,contextlib,json,gzip
from pathlib import Path
base=Path(sys.argv.pop(1)).resolve();out=Path(sys.argv.pop(1)).resolve();gains=Path(sys.argv.pop(1)).resolve()
sys.path.insert(0,str(Path.cwd()));import proof as pf
old=json.loads(gzip.decompress(base.read_bytes()));masses=old['masses'].copy();seen=set()
for l in gains.read_text().splitlines():
 if l.startswith('prime '):
  _,q,_,i,_,z=l.split();i=int(i);z=int(z);assert (q,i)not in seen and q in ['11','13']and z>=0;seen.add((q,i));masses[i]+=z
assert len(seen)==27 and min(masses)>=pf.M
with contextlib.redirect_stdout(io.StringIO()):tab=pf.calc(pf.phaseprices())
ret={}
for q,(c,_) in pf.data.items():
 if q>251:break
 ret[str(q)]={'c100':c,'missing':pf.up(c*pf.delta,100*(q-1)),'J':pf.matrix(q,c,tab,masses)}
out.write_bytes(gzip.compress(json.dumps(dict(M=pf.M,masses=masses,C=[pf.C.numerator,pf.C.denominator],rows=ret),separators=(',',':')).encode(),mtime=0))
print('complete exact shifted matrix with joint gains',len(ret),len(masses),'mass72',masses[72],out)
