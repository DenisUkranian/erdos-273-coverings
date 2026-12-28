#!/usr/bin/env python3
"""Export exact row-preserving shifted pure high table. Run in Fast_UA."""
import sys,io,contextlib,json,gzip
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
target=Path(sys.argv.pop(1))
from proof import *
masses=increase()
with contextlib.redirect_stdout(io.StringIO()):tab=calc(phaseprices())
out={}
for q,(c,raw) in data.items():
    if q>251:break
    out[str(q)]={'c100':c,'missing':up(c*delta,100*(q-1)),
                 'J':matrix(q,c,tab,masses)}
target.write_bytes(gzip.compress(json.dumps({'M':M,'masses':masses,'C':[C.numerator,C.denominator],'rows':out},separators=(',',':')).encode(),mtime=0))
print(target,len(out),'rows',len(masses))
