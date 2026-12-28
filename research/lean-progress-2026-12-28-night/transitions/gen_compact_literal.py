"""Untrusted compact witness encoder. Exact Lean frameCheck proves resulting expanded words."""
import struct,sys,math,hashlib,collections,json
from pathlib import Path
r=Path(__file__).parent;W=15015;L=5760;PAD=8192;B=128
idx={v:sum(pow(g,e,p)==v%p and e*m or 0 for p,g,m in [(3,2,1),(5,2,2),(7,3,8),(11,2,48),(13,2,480)] for e in range(p-1)) for v in range(1,W) if math.gcd(v,W)==1}
def save(path,x): path.write_bytes(x.to_bytes((x.bit_length()+7)//8,'little'))
common=r/'compactwords'/'common';common.mkdir(parents=True,exist_ok=True)
ks=[1<<i for i in range(12,-1,-1)];reps={k:((1<<(B*PAD))-1)//((1<<(B*2*k))-1)for k in ks}
with open(r/'CompactWordSpread17.lean','w') as o:
 o.write('import WordLiteral17\nnamespace EP273.CompactWordSpread17\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
 for k in ks:
  save(common/f'rep{k}.bin',reps[k]);o.write(f'def rep{k}:Nat := wordLiteral% "compactwords/common/rep{k}.bin"\n')
 o.write('def spreadStep (w k rep x:Nat):Nat :=\n  let low := (rep <<< (w*k))-rep\n  (x &&& low) + ((x &&& (low <<< (w*k))) <<< ((128-w)*k))\n')
 o.write('def spreadCompact (w x:Nat):Nat :=\n  '+''.join(f'spreadStep w {k} rep{k} ('for k in reversed(ks))+'x'+')'*len(ks)+'\nend EP273.CompactWordSpread17\n')
meta=[]
for q in map(int,sys.argv[1:]):
 d=r/'compactwords'/str(q);d.mkdir(parents=True,exist_ok=True);rows={}
 for k,w in struct.iter_unpack('<IQ',(r/'raw'/f'frame_{q}.bin').read_bytes()):
  n=(k&0x7fffffff)>>18;v=k&0x3ffff;s=v//W if k>>31 else -1;i=idx[v%W];rows.setdefault(n,{}).setdefault(s,[]).append((i,w))
 databytes=0;oldbytes=0;hist=collections.Counter();nonzero=0
 with open(r/f'CompactFrameData{q}.lean','w') as o:
  o.write('import CompactWordSpread17\nimport CachedFrame17\nnamespace EP273.CachedFrame17\nopen EP273.PackedLawRow EP273.CompactWordSpread17\nset_option maxRecDepth 100000\n')
  for n,row in rows.items():
   for s,v in row.items():
    assert len(v)==len(set(i for i,w in v))
    w=max(w.bit_length()for i,w in v);assert 0<w<=64
    maxix=max(i for i,_ in v);buf=bytearray((w*(maxix+1)+7)//8);old=bytearray((B*(maxix+1)+7)//8)
    for i,t in v:
     start=i*w;lo=start//8;y=(t<<(start%8)).to_bytes((w+start%8+7)//8,'little')
     for j,b in enumerate(y):buf[lo+j]|=b
     old[i*16:i*16+8]=t.to_bytes(8,'little')
    x=int.from_bytes(buf,'little');z=x
    for k in ks:
     low=(reps[k]<<(w*k))-reps[k];z=(z&low)+((z&(low<<(w*k)))<<((B-w)*k))
    assert z==int.from_bytes(old,'little')
    file=d/f'{n}_{s+1}.bin';file.write_bytes(buf);databytes+=len(buf);oldbytes+=len(old);hist[w]+=1;nonzero+=len(v)
    o.write(f'def cw{q}_{n}_{s+1}:Nat:=spreadCompact {w} (wordLiteral% "compactwords/{q}/{n}_{s+1}.bin")\n')
  o.write(f'def clf{q} (n:Nat):PackedRow := match n with\n')
  for n,row in sorted(rows.items()):
   o.write(f'| {n} => ⟨'+(f'cw{q}_{n}_0' if -1 in row else '0')+', fun s=>')
   if any(s>=0 for s in row):
    o.write(' match s with\n')
    for s in sorted(row):
     if s>=0:o.write(f'  | {s} => cw{q}_{n}_{s+1}\n')
    o.write('  | _ => 0⟩\n')
   else:o.write('0⟩\n')
  o.write('| _=>zeroRow\nend EP273.CachedFrame17\n')
 rec=dict(q=q,compact_bytes=databytes,old_bytes=oldbytes,hist=dict(hist),nonzero=nonzero);meta.append(rec);print(rec,flush=True)
(r/'compact_pilot_meta.json').write_text(json.dumps(meta,indent=2))
