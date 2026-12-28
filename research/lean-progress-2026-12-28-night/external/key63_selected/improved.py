from pathlib import Path
def improve(baseline):
 # Savings are computed side by side and checked independently by joint/check71.py.
 rows=baseline.copy()
 seen=set()
 for line in (Path(__file__).resolve().parent/'joint/result.log').read_text().splitlines():
  if not line.startswith('prime '):continue
  _,q,_,i,_,z=line.split()
  i=int(i)
  assert (q,i) not in seen and q in ('11','13') and int(z)>=0
  seen.add((q,i))
  rows[i]+=int(z)
 assert len(seen)==27
 return rows
