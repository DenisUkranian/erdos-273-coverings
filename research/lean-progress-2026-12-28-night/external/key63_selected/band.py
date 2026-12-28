from pathlib import Path
p=Path(__file__).resolve().parent
assert __debug__ and 'M71 162759241998 8 799436' in (p/'joint/upgraded.log').read_text()
for s in (p/'finite_core.log').read_text().splitlines():
 if s.startswith('uniform k L s 29 '):
  a=s.split()
  assert a[6]=='17' and a[7::2]==['tail','large','rank','band']
  x,y,z,t=map(int,a[8::2])
  assert t==379940-x-y-z
  g=799436-x-y-z
  assert g>0
  print(a[5],x,y,z,g)
