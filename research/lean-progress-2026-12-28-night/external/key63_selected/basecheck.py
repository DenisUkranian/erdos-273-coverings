"""Check the 80 initial lower bounds and compressed profiles against R5."""
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent/'package'
sys.path.insert(0,str(root))
from after29 import strips,s,U
from fractions import Fraction
assert __debug__
expected=json.loads((root/'paired.json').read_text())
rows=[x.split(' after29')[0].rsplit(' ',1)for x in (root/'checked.log').read_text().splitlines() if ' after29 ' in x]
assert len(rows)==len(expected)==80
for i,((key,text),(tag,profile,_),(actual,r,k,v,m)) in enumerate(zip(rows,expected,strips(),strict=True)):
 assert key.replace('strip13 ','13/')==tag==actual and Fraction(text)==m
 assert [list(map(int,h))for h in s.weights(r,k,v)]==profile
 if i%10==9:print(i+1,'profiles checked',flush=True)
print("BASE PASS")
