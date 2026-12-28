#!/usr/bin/env python3
"""Exact memo shape generator. Source trace and literal grouped state data are
validated by Lean, including every generated unit shape and implicit lookup.
Only generates source, does not run Lean."""
import math,re,sys,subprocess,json,hashlib
from pathlib import Path
G=int(sys.argv[1]);chunk=int(sys.argv[2]) if len(sys.argv)>2 else 4; cchunk=int(sys.argv[3]) if len(sys.argv)>3 else 128
base=Path(__file__).resolve().parent; D=base/f'signed_tree{G}'
subprocess.run([sys.executable,str(base/'generate_grouped_split.py'),str(G),str(chunk)],check=True)
old=f'SignedGroupedSplitActual{G}'; new=f'SignedGroupedMemoActual{G}'
data=(D/f'{old}Data.lean').read_text()
stat=(D/f'SignedTreeStatic{G}.lean').read_text()
mask=int(re.search(r'^def mask : Nat := (0x[0-9a-f]+)',stat,re.M)[1],16)
packed=int(re.search(r'^def packed : Nat := (0x[0-9a-f]+)',stat,re.M)[1],16)
B=1<<24; H=720
assert packed==sum(1<<(24*j) for j in range(H) if mask>>j&1)
base_live=[j for j in range(H) if mask>>j&1]

def fields(s):
    assert s[0]=='⟨' and s[-1]=='⟩'
    stack=0;out=[];start=1
    for j,c in enumerate(s[1:-1],1):
        if c in '⟨[(': stack+=1
        elif c in '⟩])':stack-=1
        elif c==',' and stack==0:out.append(s[start:j]);start=j+1
        assert stack>=0
    out.append(s[start:-1]);assert stack==0 and len(out)==7
    return out
shapes=set(); uses=0
for m in re.finditer(r'^def d(\d+):EP273.SignedCompressedLiteralState.Data := (.*)$',data,re.M):
    L,chosen,meets,terms,literal,rows,live=fields(m[2]); ts=[tuple(map(int,t)) for t in re.findall(r'⟨⟨(\d+),(\d+)⟩,(-?\d+)⟩',terms)]
    assert len(ts)==terms.count('⟨⟨') and ts
    rs=[tuple(map(int,t)) for t in re.findall(r'⟨(\d+),(\d+),(\d+),(\d+)⟩',rows)]
    assert len(rs)==rows.count('⟨')
    uses+=len(ts)*len(rs)
    for d,_,_,_ in rs:
        for m,r,_ in ts:
            g=math.gcd(m,d); b=math.gcd(H,m)
            shapes.add((d,g,r%g,b,r%b))
shapes=sorted(shapes); assert all(0<=x<1048576 for s in shapes for x in s)
keys=[sum(x<<(20*(4-i)) for i,x in enumerate(s)) for s in shapes];assert all(a<b for a,b in zip(keys,keys[1:]))

def block(L,m,r):
    assert 0<m<=L and L%m==0 and 0<=r<m
    return (1<<(24*r))*(((1<<(24*L))-1)//((1<<(24*m))-1))
# Cache small base arithmetic separately in generator only. Lean checks every unitShape.
folds={}; masks={}; repeats={}; entries=[]; zeros=0
for d,g,phase,b,rb in shapes:
    h=math.gcd(H,d); fk=(h,b,rb);mk=(d,g,phase);rk=(d,h)
    if fk not in folds:
        counts=[0]*h
        for x in base_live:
            if x%b==rb:counts[x%h]+=1
        lanes=sum(v<<(24*j) for j,v in enumerate(counts))
        assert lanes==(packed&block(H,b,rb))%((1<<(24*h))-1)
        folds[fk]=lanes
    if mk not in masks:masks[mk]=(B-1)*block(d,g,phase)
    if rk not in repeats:repeats[rk]=((1<<(24*d))-1)//((1<<(24*h))-1)
    v=(folds[fk]*repeats[rk])&masks[mk]
    assert v.bit_length()<=24*d
    zeros+=v==0
    entries.append('⟨⟨'+','.join(map(str,(d,g,phase,b,rb)))+'⟩,0x'+format(v,'x')+'⟩')
N=len(shapes);assert N
cacheName=new+'Cache';ccName=new+'CacheChecked'
cacheLines=[f'import SignedMemoVector',f'import SignedTreeStatic{G}',f'namespace EP273.{new}',f'open EP273.SignedMemoVector EP273.SignedTreeStatic{G}', 'set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option exponentiation.threshold 10000000',f'def memoCache : Array Entry := #[']
cacheLines += [v+(',' if i+1<N else '') for i,v in enumerate(entries)]
cacheLines += [']', 'def cacheCheck (i:Nat):Bool := entryOK packed (arrayEntry memoCache i)',f'end EP273.{new}']
(D/f'{cacheName}.lean').write_text('\n'.join(cacheLines)+'\n')
# Separate cache proof chunks, bounded source and proof retention. The cache literal
# itself is loaded once by each chunk, but computed equality is not duplicated.
cacheParts=[];blocks=[(j,min(cchunk,N-j)) for j in range(0,N,cchunk)]
for j,(start,length) in enumerate(blocks):
    name=f'{new}CachePart{j:03d}';cacheParts.append(name)
    X=[f'import {cacheName}',f'namespace EP273.{new}','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option exponentiation.threshold 10000000',f'theorem cacheBlock{j} : (List.range\' {start} {length}).all cacheCheck=true := by decide',f'end EP273.{new}']
    (D/f'{name}.lean').write_text('\n'.join(X)+'\n')
X=[f'import {cacheName}']+[f'import {x}' for x in cacheParts]+[f'namespace EP273.{new}',f'open EP273.SignedMemoVector EP273.SignedTreeStatic{G}','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option exponentiation.threshold 10000000',f'theorem memoCacheSize : memoCache.size={N} := by rfl',f'theorem memoCacheChecked : tableOK packed memoCache=true := by', '  unfold tableOK', '  rw [memoCacheSize]',f'  change (List.range {N}).all cacheCheck=true']
expr='++'.join(f'(List.range\' {start} {length})' for start,length in blocks)
X += [f'  rw [show List.range {N}={expr} by decide]','  simp only [List.all_append,'+','.join(f'cacheBlock{j}' for j in range(len(blocks)))+',Bool.and_self]',f'end EP273.{new}']
(D/f'{ccName}.lean').write_text('\n'.join(X)+'\n')
parts=(D/f'grouped_split_parts{G}.txt').read_text().splitlines();newParts=[]
for name in parts:
    src=(D/f'{name}.lean').read_text().replace(old,new)
    if name.endswith('Data'):
        src=src.replace('import SignedGroupedLiteralSplit','import SignedGroupedMemoSplit\nimport '+cacheName)
        src=src.replace('EP273.SignedCompressedLiteralState.checkState spec.Q packed core','EP273.SignedMemoLiteralState.checkState spec.Q packed memoCache core')
        src=src.replace('EP273.SignedGroupedLiteralSplit.rawPath spec.Q packed core','EP273.SignedGroupedMemoSplit.rawPath spec.Q memoCache core')
    elif name==old:
        src='import '+ccName+'\n'+src
        src=src.replace('EP273.SignedGroupedLiteralSplit.table_sound_split','EP273.SignedGroupedMemoSplit.table_sound_split')
        src=src.replace(' E k mask packed core nodes',' E k mask packed memoCache core nodes').replace('packed_exact pathIdsOK','packed_exact memoCacheChecked pathIdsOK')
    nn=name.replace(old,new);newParts.append(nn);(D/f'{nn}.lean').write_text(src)
(D/f'grouped_memo_parts{G}.txt').write_text('\n'.join([cacheName]+cacheParts+[ccName]+newParts)+'\n')
meta={'gid':G,'terms_times_rows':uses,'shapes':N,'zero_shapes':zeros,'cache_bytes':(D/f'{cacheName}.lean').stat().st_size,'cache_sha256':hashlib.sha256((D/f'{cacheName}.lean').read_bytes()).hexdigest(),'cache_chunks':len(cacheParts),'node_chunks':len(newParts)-2}
(D/f'grouped_memo_meta{G}.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta))
