from pathlib import Path
from ast import literal_eval
import csv
if not __debug__:raise ValueError("Enable assertions")
root=Path(__file__).resolve().parent
with (root/'EP273_54of64.csv').open(encoding='utf-8-sig')as src:
 old={int(r['key'])for r in csv.DictReader(src)if r['status']=='partial'}
lines=(root/'report.log').read_text().splitlines()
assert len(lines)==10 and old=={int(r.split()[0]) for r in lines}
t=(root/'legacy61.txt').read_text().splitlines()
assert t[0].startswith('61 (11 17 19 23 29)')
assert any(int(m.split('-')[0])<=4826<=int(m.split('-')[-1]) for m in t[1].split())
a=next(r for r in lines if r.startswith('61 '))
q,r=literal_eval('('+a[3:].replace(') (','),(')+')')
assert q[2]>=111 and r[0]==7 and r[2]>=35
print("10 keys verified against registry. 4826 falls under the uniform estimate for 61.")
