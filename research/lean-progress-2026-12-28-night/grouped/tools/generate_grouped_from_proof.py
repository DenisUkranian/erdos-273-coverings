#!/usr/bin/env python3
# Generate a compact proof from existing literal signed-tree producer output.
# Every parsed descriptor is subsequently checked by Lean; parse not trusted.
import re, sys
from pathlib import Path
G=int(sys.argv[1]); chunk=int(sys.argv[2]) if len(sys.argv)>2 else 4
compressed= "--compressed" in sys.argv[3:]
literal_mode="--literal" in sys.argv[3:]
assert not literal_mode or compressed
D=Path(__file__).resolve().parent/f'signed_tree{G}'
import struct
trace=D.parent/'d26/smooth_trace.tsv'
branches=[28,42,70,72,96,100,108,112,126,150,162,180,192,210,240,270,280,336,378,400,420,432,540,576,600,630]
nodes={};root_id=-1
for l in trace.open():
    t,*z=l.split()
    if t=='ROOT': root_id=int(z[0]); threshold=int(z[2])
    if root_id!=G: continue
    if t=='N':
        u,parent,depth,r,live=map(int,z[:5]); nodes[u]={'path':nodes[parent]['path']+[u] if parent else [u],'chosen':nodes[parent]['chosen']+[(branches[depth-1],r)] if parent else [],'depth':depth,'live':live,'cost':int(z[7])+int(z[8]),'prunes':[],'edges':{}}
    elif t=='L': nodes[int(z[0])]['leaf']=True
    elif t=='R' and z[-1]=='0':nodes[int(z[0])]['prunes'].append(int(z[1]))
    elif t=='E':u,r,v=map(int,z);nodes[u]['edges'][r]=v
    elif t=='END':break
keys={u:k for i,u,k in struct.iter_unpack('<III',(D.parent/'d26/orbit_key_context.bin').read_bytes())if i==G}
ids=sorted(nodes,reverse=True); idx={n:i for i,n in enumerate(ids)}
assert ids[-1]==1 and len(ids)==len(set(ids))
ndata=[]; paths=[]; thresholds={threshold}
for n in ids:
    row=nodes[n]; ps=row['path']; depth=row['depth']; cost=row['cost']
    assert len(ps)==depth+1 and ps[0]==1 and ps[-1]==n
    if 'leaf' in row: a='.leaf'
    else:
        key=f'k{keys[n]}'; children=[]; d=branches[depth]
        for r in row['prunes']: children.append(f'({r},.forced v{d})')
        for r,j in row['edges'].items():
            assert idx[j]<idx[n],(n,j);children.append(f'({r},.next {idx[j]})')
        a=f'.branch {key} [{",".join(children)}]'
    ndata.append(f'⟨{depth},{cost},{a}⟩');paths.append(ps)
assert len(thresholds)==1;th=thresholds.pop()
N=len(ids);root=N-1
lines=['import SignedGroupedCompact','import SignedChargeCompact26Lookup','import ActualSmoothTree','import DeepInventoryRegistry26']
lines += (['import SignedCompressedState',f'import SignedTreeStatic{G}'] if compressed else [f'import SignedTreeNode{G}_{n}' for n in ids])
lines += [f'namespace EP273.SignedGroupedActual{G}',f'open EP273.SignedTreeStatic{G} EP273.SignedGroupedCheck EP273.SignedGroupedPaths EP273.SignedGroupedCompact EP273.SignedChargeCompact26 EP273.SignedChargeCompact EP273.SignedRawFast EP273.SignedRawLeaf EP273.DeepInventoryData26 EP273.DeepInventory EP273.ActualSmoothTree EP273.ActualSmoothRoot EP273.PrimePowerCoordinates EP273.CoreTraceBinding', 'set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option exponentiation.threshold 10000000']
if compressed:
    lines += ['open EP273.SignedComputedRows EP273.SignedStateProjection EP273.SignedFoldedVector']
    for n in ids:
        src=(D/f'SignedTreeNode{G}_{n}.lean').read_text()
        chosen=re.search(r'^def chosen : List Cylinder := (.*)$',src,re.M).group(1)
        meets=re.search(r'^def meets : List \(List \(Option Cylinder\)\) := (.*)$',src,re.M).group(1)
        terms=re.search(r'^def terms : List STerm := (.*)$',src,re.M).group(1)
        chosenLiteral=[tuple(map(int,x)) for x in re.findall(r'⟨(\d+),(\d+)⟩',chosen)]
        assert chosenLiteral==nodes[n]['chosen'],(n,chosenLiteral,nodes[n]['chosen'])
        L,live=re.search(r'^def state : State := stateOf (\d+) core chosen rows (\d+)$',src,re.M).groups()
        import math
        assert int(L)==math.lcm(720,*(d for d,r in chosenLiteral)) and int(live)==nodes[n]['live'],n
        literalRows=[]
        rowSpecs=re.search(r'^def rowSpecs : List EP273.SignedComputedRows.RowSpec := (.*)$',src,re.M)
        if rowSpecs:
            rows=rowSpecs.group(1)[1:-1]
            literal=re.search(r'^def literalBranchRow : EP273.SignedDirectState.Row := ⟨(\d+),z\d+,(\d+),(\d+),(\d+)⟩',src,re.M)
            if literal:
                if literal_mode:
                    d,top,sec,rep=literal.groups();z=re.search(rf'^def z{d} : Nat := (0x[0-9a-f]+)$',src,re.M).group(1)
                    literalRows.append('⟨'+','.join([d,z,top,sec,rep])+'⟩')
                else: rows='⟨'+','.join(literal.groups())+'⟩,'+rows
            rows='['+rows+']'
        else:
            raw=re.search(r'^def rows : List EP273.SignedDirectState.Row := (.*)$',src,re.M).group(1)
            rr=re.findall(r'⟨(\d+),z\d+,(\d+),(\d+),(\d+)⟩',raw)
            assert len(rr)==raw.count('⟨'),(n,len(rr))
            if literal_mode and nodes[n]['prunes']:
                branchd=str(branches[nodes[n]['depth']]);lr=[x for x in rr if x[0]==branchd];assert len(lr)==1
                d,top,sec,rep=lr[0];z=re.search(rf'^def z{d} : Nat := (0x[0-9a-f]+)$',src,re.M).group(1)
                literalRows.append('⟨'+','.join([d,z,top,sec,rep])+'⟩');rr=[x for x in rr if x[0]!=branchd]
            rows='['+','.join('⟨'+','.join(r)+'⟩' for r in rr)+']'
        literalPrefix=('['+','.join(literalRows)+'],') if literal_mode else ''
        lines.append(f'def d{n}:EP273.SignedCompressedState.Data := ⟨{L},{chosen},{meets},{terms},{literalPrefix}{rows},{live}⟩')
    lines += [f'def dataTable:List EP273.SignedCompressedState.Data := [{",".join(f"d{n}" for n in ids)}]',f'def ds(n:Nat):EP273.SignedCompressedState.Data := (dataTable[n]?).getD d1',f'def checkData (n:Nat):Bool:=EP273.SignedCompressedState.checkState spec.Q packed core (ds n)']
    chunks=[list(range(j,min(j+chunk,N))) for j in range(0,N,chunk)]
    for j,b in enumerate(chunks): lines += [f'theorem dataBlock{j} : ({b} : List Nat).all checkData=true := by decide']
    expr='++'.join(f'({b} : List Nat)' for b in chunks)
    lines += [f'theorem dataChecked : (List.range {N}).all checkData=true := by',f'  rw [show List.range {N}={expr} by decide]', '  simp only [List.all_append,'+','.join(f'dataBlock{j}' for j in range(len(chunks)))+',Bool.and_self]']
    lines += [f'def certState (n:Nat) (h:n<{N}):CertifiedState spec.Q := ⟨EP273.SignedCompressedState.state spec.Q packed core (ds n),EP273.SignedCompressedState.all_states_sound spec.Q mask packed core ds (List.range {N}) core_exact core_valid packed_exact dataChecked n (List.mem_range.mpr h)⟩']
    for n in ids: lines.append(f'def st{n}:CertifiedState spec.Q := certState {idx[n]} (by decide)')
else:
    for n in ids:
        p=f'EP273.SignedTreeNode{G}_{n}'
        lines.append(f'def st{n}:CertifiedState spec.Q := ⟨{p}.state,{p}.state_semantic⟩')
lines += [f'def nodeTable:List Node := [{",".join(ndata)}]',f'def nodes (n:Nat):Node := (nodeTable[n]?).getD ⟨0,0,.leaf⟩',f'def pathTable:List (List (CertifiedState spec.Q)) := [{",".join("["+",".join(f"st{j}" for j in ps)+"]" for ps in paths)}]',f'def paths:=getPath st1 pathTable']
# generic static theorem names appended to shared source by 29; use confirmed API below
lines += ['abbrev feeList:=getFees','abbrev feeList_exact:=getFees_exact','abbrev base_all:=getBaseOK']
lines += [f'def checkNode (n:Nat):Bool := nodeOKCompact spec buckets frozenInfos {th} n nodes paths feeList']
blocks=[list(range(j,min(j+chunk,N))) for j in range(0,N,chunk)]
for j,b in enumerate(blocks): lines += [f'theorem block{j} : ({b} : List Nat).all checkNode=true := by decide']
expr='++'.join(f'({b} : List Nat)' for b in blocks)
lines += [f'theorem checked : (List.range {N}).all checkNode=true := by',f'  rw [show List.range {N}={expr} by decide]', '  simp only [List.all_append,'+','.join(f'block{j}' for j in range(len(blocks)))+',Bool.and_self]']
lines += [f'theorem root_good (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs) (k E:Nat) (hP:2*axisProd fs=k*spec.Q) (hE:34≤E) : EP273.SmoothBranchInduction.good fs {th} EP273.SignedTreeNode{G}_1.state.cs (EP273.SignedRawGood.allowedAt spec buckets frozenInfos 0 E) := by',f'  exact table_sound_compact {N} fs hAxes hN spec buckets frozenInfos frozen0 frozen7 {th} E k nodes st1 pathTable feeList hP hE buckets_checked frozen_checked base_all feeList_exact checked {root} (by decide)',f'theorem source_row : rowOK ⟨{G},EP273.SignedTreeNode{G}_1.state.cs⟩=true := by decide',f'theorem actual (fs:List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs) (k:Nat) (hP:2*axisProd fs=k*spec.Q) (xs:List Actual) (hn:(xs.map Prod.fst).Nodup) (hx:∀a∈xs,actualOK (2*axisProd fs) a) : 2*axisProd fs*{th}≤1000000*actualResidual (2*axisProd fs) (EP273.Reduction.rowWord {G}) xs := by',f'  have hrow:=row_sound ⟨{G},EP273.SignedTreeNode{G}_1.state.cs⟩ source_row',f'  exact actual_tree_floor fs spec buckets frozenInfos {G} {th} EP273.SignedTreeNode{G}_1.state.cs hrow.1 hrow.2 (fun m hm=>EP273.DeepInventoryRegistry26.all_ids m hm) (fun E hE=>root_good fs hAxes hN k E hP hE) xs hn hx',f'end EP273.SignedGroupedActual{G}',f'#print axioms EP273.SignedGroupedActual{G}.actual']
if compressed:
    lines=[line.replace(f'EP273.SignedTreeNode{G}_1.state.cs','st1.state.cs') for line in lines]
    lines=[line.replace(f'SignedGroupedActual{G}',f'SignedGroupedCompressed{G}') for line in lines]
if literal_mode:
    lines=[line.replace('SignedCompressedState','SignedCompressedLiteralState') for line in lines]
(D/f'SignedGrouped{"Literal" if literal_mode else "Compressed" if compressed else "Actual"}{G}.lean').write_text('\n'.join(lines)+'\n')
print(G,N,th,chunk)
