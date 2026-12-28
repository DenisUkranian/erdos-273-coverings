"""Exact baseline charges for projections with the 11 and 13 savings."""
import os,sys,io,contextlib
from pathlib import Path
from fractions import Fraction as F
from math import ceil
here=Path(__file__).resolve().parent
os.chdir(here)
sys.path.insert(0,str(here/'package'))
from improved import improve
from proof import increase,calc,phaseprices,fees,matrix,data,M,C,delta,ps,tail,V,up,L,prefix,shifted,suffix
assert __debug__ and len(sys.argv)==1
def main():
 with contextlib.redirect_stdout(io.StringIO()):
  masses=improve(increase())
  tab=calc(phaseprices())
 assert len(masses)==80 and min(masses)>=M
 ts=prefix(tab,masses,(0,4,5))
 costs=suffix()
 rest=0
 for q,j in shifted().items():
  if q<=251:continue
  b=data[q][0] if q<=1531 else 160
  p=q-1
  rest+=up(100*p*fees(q,b,tab)(j)+b*delta,100*p+b*j)
 costs[0]=rest+tail([V]*3,M,0)
 for k,a in ts.items():
  total=max(a)+costs[k]
  print(k,a.index(max(a)),max(a),costs[k],total,M-total,flush=True)
if __name__=='__main__':main()
