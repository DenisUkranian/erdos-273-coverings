#!/usr/bin/env python3
# Split compressed certificate into data and independently bounded row modules.
import sys,subprocess,re
from pathlib import Path
G=int(sys.argv[1]);chunk=int(sys.argv[2]) if len(sys.argv)>2 else 4
base=Path(__file__).resolve().parent; D=base/f'signed_tree{G}'
subprocess.run([sys.executable,str(base/'generate_grouped_from_proof.py'),str(G),str(chunk),'--compressed','--literal'],check=True)
src=(D/f'SignedGroupedLiteral{G}.lean').read_text().splitlines()
ns=f'SignedGroupedSplitActual{G}'
# preserve source imports/settings, all literal dN data, ds, nodes and static fees
preamble=src[:next(j for j,x in enumerate(src) if x.startswith('def d'))]
preamble=preamble[:next(j for j,x in enumerate(preamble) if x.startswith('namespace'))]+[f'namespace EP273.{ns}']+preamble[next(j for j,x in enumerate(preamble) if x.startswith('namespace'))+1:]
preamble.insert(0,'import SignedGroupedCachedForce')
preamble.insert(0,'import SignedGroupedLiteralSplit')
Dlines=preamble[:]
for x in src:
    if re.match(r'^def d\d+:',x) or x.startswith(('def dataTable:','def ds(','def nodeTable:','def nodes ','abbrev feeList','abbrev base_all','def checkData ')):
        Dlines.append(x)
# exact descending state indices, source paths in terms of state index
ids=[int(re.match(r'def d(\d+):',x)[1]) for x in Dlines if re.match(r'^def d\d+:',x)]; idx={n:i for i,n in enumerate(ids)}; N=len(ids); root=N-1
pt=next(x for x in src if x.startswith('def pathTable:')).split(' := ',1)[1]
pt=re.sub(r'st(\d+)',lambda m:str(idx[int(m[1])]),pt)
Dlines += [f'def pathTable:List (List Nat) := {pt}',f'def pathId(n j:Nat):Nat := ((pathTable[n]?).getD [])[j]?.getD {root}',f'def paths:=EP273.SignedGroupedLiteralSplit.rawPath spec.Q packed core ds pathId']
forced=sorted(set(re.findall(r'\.forced (v\d+)',next(x for x in Dlines if x.startswith('def nodeTable:')))),key=lambda v:int(v[1:]))
Dlines += [f'def forceReg:List Info := [{",".join(forced)}]',f'theorem forceRegChecked : forceReg.all (EP273.SignedGroupedCachedForce.forceStaticOK buckets frozenInfos)=true := by decide',next(x for x in src if x.startswith('def checkNode ')).replace('nodeOKCompact','EP273.SignedGroupedCachedForce.nodeOKCached')+' forceReg',f'theorem pathIdsOK : (List.range {N}).all (fun n => (List.range ((nodes n).i+1)).all (fun j=>decide (pathId n j<{N})))=true := by decide',f'end EP273.{ns}']
dataName=f'{ns}Data'; (D/f'{dataName}.lean').write_text('\n'.join(Dlines)+'\n')
parts=[]; blocks=[list(range(j,min(j+chunk,N))) for j in range(0,N,chunk)]
for j,b in enumerate(blocks):
    name=f'{ns}Part{j:03d}'; parts.append(name)
    X=[f'import {dataName}',f'namespace EP273.{ns}','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option exponentiation.threshold 10000000',f'theorem dataBlock{j} : ({b} : List Nat).all checkData=true := by decide',f'theorem block{j} : ({b} : List Nat).all checkNode=true := by decide',f'end EP273.{ns}']
    (D/f'{name}.lean').write_text('\n'.join(X)+'\n')
X=[f'import {dataName}']+[f'import {name}' for name in parts]+[f'namespace EP273.{ns}']+[x for x in preamble if x.startswith(('open ','set_option '))]
expr='++'.join(f'({b} : List Nat)' for b in blocks)
for prefix,check,name in [('dataBlock','checkData','dataChecked'),('block','checkNode','checked')]:
    X += [f'theorem {name} : (List.range {N}).all {check}=true := by',f'  rw [show List.range {N}={expr} by decide]', '  simp only [List.all_append,'+','.join(f'{prefix}{j}' for j in range(len(blocks)))+',Bool.and_self]']
thresh=int(re.search(r"nodeOKCompact spec buckets frozenInfos (\d+)",next(x for x in src if x.startswith("def checkNode ")))[1])
X += [f'theorem checkedRaw : (List.range {N}).all (fun n=>nodeOKCompact spec buckets frozenInfos {thresh} n nodes paths feeList)=true := by','  apply List.all_eq_true.mpr','  intro n hn','  exact EP273.SignedGroupedCachedForce.nodeOK_of_cached _ _ _ _ _ _ _ _ forceReg forceRegChecked (List.all_eq_true.mp checked n hn)']
for j,x in enumerate(src):
    if x.startswith('theorem root_good '): a=j; break
X+=src[a:]
for j,x in enumerate(X):
    x=x.replace(f'SignedGroupedLiteral{G}',ns).replace(f'SignedGroupedCompressed{G}',ns).replace('st1.state.cs',f'(paths {root} 0).cs')
    if 'exact table_sound_compact ' in x:
        # use same source threshold/E/k arguments, replacing certified path table inputs
        x=x.replace('table_sound_compact','EP273.SignedGroupedLiteralSplit.table_sound_split').replace(' E k nodes st1 pathTable feeList',' E k mask packed core nodes ds pathId feeList').replace('base_all feeList_exact checked','base_all feeList_exact core_exact core_valid packed_exact pathIdsOK dataChecked checkedRaw')
    X[j]=x
(D/f'{ns}.lean').write_text('\n'.join(X)+'\n')
(D/f'grouped_split_parts{G}.txt').write_text('\n'.join([dataName]+parts+[ns])+'\n')
print('split',G,N,len(parts),ns)
