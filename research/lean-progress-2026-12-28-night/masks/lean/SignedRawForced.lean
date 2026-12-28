import SignedRawLeaf
namespace EP273.SignedRawForced
open EP273.SignedRawLeaf EP273.SignedDirectState EP273.DeepInventory EP273.DeepInventoryBinding EP273.DeepNodePartition EP273.RootSmoothReflection EP273.RootGroupUnion EP273.PeriodicNodeBound EP273.PeriodicProjectionRatio EP273.DeepCheckedCharges EP273.ForcedCheckedCharge EP273.GridPrune EP273.WideNodeProfile
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def forceCharge (s:Spec) (fr:List Info) (i:Nat) (states:Nat→State) (d r:Nat) (p:Part) : Nat :=
  match p with
  | .active b=>if b.d=d then
      let w:=rowAt s.Q (states i) d;let v:=EP273.DeepLeafChecker.vOf s fr i p
      forcedFee T v w.top w.second (exact w r)
    else charge s fr i states p
  | _=>charge s fr i states p
def forceOK (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i threshold:Nat) (states:Nat→State) (d r:Nat) : Bool :=
  let ds:=descriptors bs ws0 ws7 i
  ds.all (partOK s i) && decide (0<d∧d∣s.Q∧r<d) && rowPresent (states i) d &&
  decide (s.Q*(T/1000000)*threshold+68392*s.Q+(ds.map (forceCharge s fr i states d r)).sum≤T*(states i).live)
theorem force_charge_sound (s:Spec) (P k i:Nat) (ss:List Selected) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat))
    (states:Nat→State) (d r:Nat) (p:Part) (hp:p∈descriptors bs ws0 ws7 i) (hc:partOK s i p=true)
    (hi:i≤s.branch.length) (hP:P=k*s.Q) (hn:(ss.map Prod.fst).Nodup)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P)
    (hd:0<d) (hdQ:d∣s.Q) (hr:r<d) (he:rowPresent (states i) d=true)
    (hm:∀ b∈bs,b.d=d→⟨d,r,T⟩∈activeChosen s ss b i) :
    T*EP273.PeriodicGroupUnion.groupLoss P (period s i) (alive (states i).cs) (chosenPart s ss fr i p)≤k*forceCharge s fr i states d r p := by
  have hh:=charge_sound s P k i ss bs fr ws0 ws7 states p hp hc hi hP hn hb hf hState hsub hsel
  cases p with
  | froze j b=>exact hh
  | initial d0=>exact hh
  | later d0=>exact hh
  | active b=>
    by_cases hd0:b.d=d
    · have hbmem:=EP273.DeepLeafChecker.part_spec bs ws0 ws7 i (.active b) hp
      have hB:=List.all_eq_true.mp hb b hbmem
      obtain ⟨hj,hv,_⟩:=bucket_fee_at s b hB i hi
      have hrow:((b.fees[i]?).getD (0,0)).1=activeWeight s b.rs i := by rw [List.getElem?_eq_getElem hj,Option.getD_some,hv]
      obtain ⟨hI,hLI⟩:=hState i (Nat.le_refl _)
      let a:=states i
      let w:=rowAt s.Q a d
      obtain ⟨hmem,hg⟩:=rowAt_present s.Q a d he
      have hsem:=hI.2.2.2.2 w hmem
      unfold rowSem at hsem
      rw [hg] at hsem
      obtain ⟨_,_,hrep,hsecond,htop,hnext,hcount⟩:=hsem
      have hGeom:=active_geom s ss b i P hB hi (by rw [hP,←hLI];exact Nat.dvd_mul_left_of_dvd hI.2.1 k) hsel
      rw [hd0,←hLI] at hGeom
      have hforced:=scaled_forced_group P s.Q a.L d r k (activeWeight s b.rs i) w.top w.second w.rep _ (alive a.cs) (activeChosen s ss b i)
        hP hI.2.1 hdQ hI.1 hd hr hrep hsecond htop hnext (hcount r hr).symm hGeom (active_budget s ss b i hn) (hm b hbmem hd0)
      simp only [forceCharge,hd0,if_pos,EP273.DeepLeafChecker.vOf,chosenPart]
      rw [hrow,←hLI];exact hforced
    · simpa only [forceCharge,hd0,if_false] using hh
theorem checked_forced_floor (s:Spec) (P k i E threshold:Nat) (ss:List Selected) (bs:List Bucket) (fr:List Info)
    (ws0 ws7:List (Nat×Nat)) (states:Nat→State) (tail:List Chosen) (d r:Nat)
    (hi:i≤s.branch.length) (hP:P=k*s.Q) (hE:34≤E) (hn:(ss.map Prod.fst).Nodup)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P)
    (hmem:∀a∈ss,a.1∈allInfos bs fr∧a.1.m∉s.branch.take i)
    (htn:(tail.map (fun l=>l.m/2)).Nodup)
    (ht:∀l∈tail,0<l.m∧l.r<l.m∧l.m∣P∧l.m=2*(l.m/2)∧10000000000<l.m/2∧
      ∃u v a b,u≤E∧v≤E∧a≤E∧b≤E∧l.m/2=2^u*3^v*(5^a*7^b))
    (hm:∀ b∈bs,b.d=d→⟨d,r,T⟩∈activeChosen s ss b i)
    (h:forceOK s bs fr ws0 ws7 i threshold states d r=true) :
    P*threshold≤1000000*nodeResidual P (period s i) (alive (states i).cs) ((ss.map (fun a=>⟨a.1.m,a.2,0⟩))++tail) := by
  simp only [forceOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hI,hLI⟩:=hState i (Nat.le_refl _)
  have hv:=hI.2.2.2.1
  rw [hLI] at hv
  exact source_leaf_floor s P k i E threshold (states i).live (alive (states i).cs) ss bs fr ws0 ws7 tail (forceCharge s fr i states d r) hP (by rw [←hLI];exact hI.2.1) hE hb hf hmem hv
    (fun p hp=>force_charge_sound s P k i ss bs fr ws0 ws7 states d r p hp (List.all_eq_true.mp h.1.1.1 p hp) hi hP hn hb hf hState hsub hsel h.1.1.2.1 h.1.1.2.2.1 h.1.1.2.2.2 h.1.2 hm) htn ht h.2
end EP273.SignedRawForced
#print axioms EP273.SignedRawForced.checked_forced_floor
