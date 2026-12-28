"""Generate compact recurrence proof source from existing exact source theorem shapes.
No numerical mathematical search; each new check is separately kernel decided."""
from pathlib import Path
import sys,re
r=Path(__file__).parent
qs=[int(l.split()[0])for l in (r/'full_extract.log').read_text().splitlines()]
cs={int(l.split()[0]):int(l.split()[1])for l in (r/'full_extract.log').read_text().splitlines()}
for q in map(int,sys.argv[1:]):
 i=qs.index(q);prev=qs[i-1];c=cs[q]
 parts=[];single=r/f'PackedCheck{q}.lean'
 if single.exists():
  s=single.read_text().replace('SparseLiteralData','CompactFrameData').replace('slf','clf').replace(f'pc{q}_',f'cpc{q}_').replace(f'packedCheck{q}',f'compactCheck{q}');s=s.replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false');p=r/f'CompactCheck{q}.lean';p.write_text(s);parts.append(p.stem);chk=f'compactCheck{q}'
 else:
  blockfiles=sorted(r.glob(f'PackedBlock{q}_*.lean'),key=lambda p:int(p.stem.split('_')[-1]));assert len(blockfiles)==12,q
  for f in blockfiles:
   s=f.read_text().replace('SparseLiteralData','CompactFrameData').replace('slf','clf').replace(f'pbc{q}_',f'cpbc{q}_').replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false');p=r/f.name.replace('Packed','Compact');p.write_text(s);parts.append(p.stem)
  s=(r/f'PackedBlockFrame{q}.lean').read_text().replace(f'PackedBlock{q}_',f'CompactBlock{q}_').replace('slf','clf').replace(f'pbc{q}_',f'cpbc{q}_').replace(f'packedBlockCheck{q}',f'compactBlockCheck{q}').replace('set_option maxHeartbeats 0','set_option maxHeartbeats 0\nset_option Elab.async false');p=r/f'CompactBlockFrame{q}.lean';p.write_text(s);parts.append(p.stem);chk=f'compactBlockCheck{q}'
 p=r/f'CompactActual{q}.lean';p.write_text(f'''import {parts[-1]}
import CompactActual{prev}
import ActualBlockFrame17
namespace EP273.CachedFrame17
open EP273.PackedFrameCertificate EP273.External42PackedAllStages EP273.External42MassInvariant EP273.External42PackedBridge EP273.PackedLawRow EP273.External42Steps EP273.ActualBlockFrame17
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
theorem compactActual{q} : PackedRep (frame clf{q}) (sourceState {i+1}) := by
  apply actual_block_sound {i} 1 clf{prev} [clf{q}] compactActual{prev}
  change (frameCheck (frame clf{prev}) clf{q} {q} {c} && true)=true
  simp only [{chk}, Bool.and_self]
#print axioms compactActual{q}
end EP273.CachedFrame17
''');parts.append(p.stem)
 print(q,prev,i+1,c,*parts)
