import SignedDirectState
namespace EP273.SignedRawLeaf
open EP273.SignedDirectState EP273.SignedFoldedVector EP273.DeepLeafChecker EP273.DeepInventory EP273.DeepInventoryBinding EP273.DeepNodePartition EP273.RootSmoothReflection EP273.RootGroupUnion EP273.PeriodicProjectionRatio EP273.PeriodicNodeBound EP273.DeepCheckedCharges EP273.WideNodeProfile EP273.FiniteFiberCounts
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
structure State where
  L : Nat
  cs : List (Nat×Nat)
  rows : List EP273.SignedDirectState.Row
  live : Nat

def rowSem (Q L:Nat) (cs:List (Nat×Nat)) (w:EP273.SignedDirectState.Row) : Prop :=
  0<w.d∧w.d∣Q∧w.rep<w.d∧w.second≤w.top∧
  (∀r<w.d,classCount Q L w.d r (alive cs)≤w.top)∧
  (∀r<w.d,r≠w.rep→classCount Q L w.d r (alive cs)≤w.second)∧
  ∀r<w.d,exact w r=classCount Q L w.d r (alive cs)
def semantic (Q:Nat) (a:State) : Prop :=
  0<a.L∧a.L∣Q∧(∀u∈a.cs,0<u.1∧u.1∣a.L∧u.2<u.1)∧
  count (List.range Q) (EP273.PeriodicProjectionRatio.live a.L (alive a.cs))=a.live∧
  ∀w∈a.rows,rowSem Q a.L a.cs w
def defaultRow (Q d:Nat) : EP273.SignedDirectState.Row := ⟨d,0,Q/d,Q/d,0⟩
def rowAt (Q:Nat) (a:State) (d:Nat) : EP273.SignedDirectState.Row :=
  (a.rows.find? (fun w=>decide (w.d=d))).getD (defaultRow Q d)
def rowPresent (a:State) (d:Nat) : Bool := a.rows.any (fun w=>decide (w.d=d))
theorem rowAt_present (Q:Nat) (a:State) (d:Nat) (h:rowPresent a d=true) :
    rowAt Q a d∈a.rows ∧ (rowAt Q a d).d=d := by
  unfold rowPresent rowAt at *
  cases e:a.rows.find? (fun w=>decide (w.d=d))
  · have he:=List.find?_eq_none.mp e
    obtain ⟨w,hw,hp⟩:=List.any_eq_true.mp h
    have hh:=he w hw
    simp [hp] at hh
  · rename_i w
    have hh:=List.find?_some e
    rw [Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some e,of_decide_eq_true hh⟩
theorem rowAt_bounds (Q:Nat) (a:State) (d:Nat) (h:semantic Q a) (hd:0<d) (hdQ:d∣Q) :
    (rowAt Q a d).rep<d ∧ (rowAt Q a d).second≤(rowAt Q a d).top ∧
    (∀r<d,classCount Q a.L d r (alive a.cs)≤(rowAt Q a d).top) ∧
    ∀r<d,r≠(rowAt Q a d).rep→classCount Q a.L d r (alive a.cs)≤(rowAt Q a d).second := by
  by_cases hp:rowPresent a d=true
  · obtain ⟨hw,hwd⟩:=rowAt_present Q a d hp
    have hh:=h.2.2.2.2 _ hw
    unfold rowSem at hh
    rw [hwd] at hh
    exact ⟨hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1⟩
  · have hn:∀w∈a.rows,¬w.d=d:=by
      intro w hw he
      exact hp (List.any_eq_true.mpr ⟨w,hw,decide_eq_true he⟩)
    have he:a.rows.find? (fun w=>decide (w.d=d))=none:=List.find?_eq_none.mpr (fun w hw ht=>hn w hw (of_decide_eq_true ht))
    simp only [rowAt,he,Option.getD_none,defaultRow]
    refine ⟨hd,Nat.le_refl _,?_,?_⟩
    · intro r hr;exact fiber_bound Q d r (EP273.PeriodicProjectionRatio.live a.L (alive a.cs)) hd hdQ hr
    · intro r hr hn;exact fiber_bound Q d r (EP273.PeriodicProjectionRatio.live a.L (alive a.cs)) hd hdQ hr

def charge (s:Spec) (fr:List Info) (i:Nat) (states:Nat→State) (p:Part) : Nat :=
  let a:=states (depthOf i p);let d:=projectionOf p;let w:=rowAt s.Q a d;let v:=vOf s fr i p
  match p with
  | .active _=>w.top*min v T+w.second*(v-min v T)
  | _=>w.top*v
def partOK (s:Spec) (i:Nat) (p:Part) : Bool := decide (0<projectionOf p∧projectionOf p∣s.Q∧depthOf i p≤i)
def leafOK (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i threshold:Nat) (states:Nat→State) : Bool :=
  let ds:=descriptors bs ws0 ws7 i
  ds.all (partOK s i) &&
  decide (s.Q*(T/1000000)*threshold+68392*s.Q+(ds.map (charge s fr i states)).sum≤T*(states i).live)

theorem charge_sound (s:Spec) (P k i:Nat) (ss:List Selected) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat))
    (states:Nat→State) (p:Part) (hp:p∈descriptors bs ws0 ws7 i) (hc:partOK s i p=true)
    (hi:i≤s.branch.length) (hP:P=k*s.Q) (hn:(ss.map Prod.fst).Nodup)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P) :
    T*EP273.PeriodicGroupUnion.groupLoss P (period s i) (alive (states i).cs) (chosenPart s ss fr i p)≤k*charge s fr i states p := by
  have hpSpec:=part_spec bs ws0 ws7 i p hp
  obtain ⟨hd,hdQ,hdepth⟩:=of_decide_eq_true hc
  let a:=states (depthOf i p);let d:=projectionOf p;let w:=rowAt s.Q a d
  obtain ⟨hA,hLA⟩:=hState (depthOf i p) hdepth
  obtain ⟨hI,hLI⟩:=hState i (Nat.le_refl _)
  obtain ⟨hrep,hsecond,htop,hnext⟩:=rowAt_bounds s.Q a d hA hd hdQ
  have hOld:∀c∈a.cs,c.1∣a.L:=fun c hm=>(hA.2.2.1 c hm).2.1
  have hNew:∀c∈(states i).cs,c.1∣(states i).L:=fun c hm=>(hI.2.2.1 c hm).2.1
  have hs:∀x,EP273.PeriodicProjectionRatio.live (states i).L (alive (states i).cs) x=true→EP273.PeriodicProjectionRatio.live a.L (alive a.cs) x=true:=
    prefix_live_subset a.L (states i).L a.cs (states i).cs hOld hNew (hsub _ hdepth)
  cases p with
  | active b=>
    have hB:=List.all_eq_true.mp hb b hpSpec
    obtain ⟨hj,hv,_⟩:=bucket_fee_at s b hB i hi
    have hrow:((b.fees[i]?).getD (0,0)).1=activeWeight s b.rs i := by rw [List.getElem?_eq_getElem hj,Option.getD_some,hv]
    have hGeom:=active_geom s ss b i P hB hi (by rw [hP,←hLI];exact Nat.dvd_mul_left_of_dvd hI.2.1 k) hsel
    rw [←hLI] at hGeom
    have hh:=scaled_ranktwo P s.Q (states i).L b.d k (activeWeight s b.rs i) w.top w.second w.rep (alive (states i).cs) (activeChosen s ss b i) hP hI.2.1 hdQ hI.1 hd hrep hsecond htop hnext hGeom (active_budget s ss b i hn)
    simp only [charge,depthOf,projectionOf,vOf,chosenPart]
    rw [←hLI,hrow]
    exact hh
  | froze j b=>
    change (states j).L=period s j at hLA
    have hB:=List.all_eq_true.mp hb b hpSpec.2
    have hj:j≤s.branch.length:=Nat.le_trans hpSpec.1 hi
    obtain ⟨hjf,_,hv⟩:=bucket_fee_at s b hB j hj
    have hrow:((b.fees[j]?).getD (0,0)).2=freezeWeight b.rs j:=by rw [List.getElem?_eq_getElem hjf,Option.getD_some,hv]
    have hGeom:=newly_frozen_geom s ss b j P hB hj (by rw [hP,←hLA];exact Nat.dvd_mul_left_of_dvd hA.2.1 k) hsel
    rw [←hLA] at hGeom
    have hh:=scaled_frozen P s.Q a.L (states i).L b.d k (freezeWeight b.rs j) w.top (alive a.cs) (alive (states i).cs)
      (newlyFrozenChosen ss b j) hP hA.2.1 hdQ hA.1 hd hs htop hGeom (newly_frozen_budget ss b j hn)
    simp only [charge,depthOf,projectionOf,vOf,chosenPart];rw [←hLI,hrow];exact hh
  | initial d0=>
    change (states 0).L=period s 0 at hLA
    have hGeom:=initial_frozen_geom s ss fr ws0 ws7 d0 P hf (by rw [hP,←hLA];exact Nat.dvd_mul_left_of_dvd hA.2.1 k) hsel
    rw [←hLA] at hGeom
    have hh:=scaled_frozen P s.Q a.L (states i).L d0 k (rootFrozenWeight fr d0) w.top (alive a.cs) (alive (states i).cs)
      (rootFrozenChosen ss fr d0) hP hA.2.1 hdQ hA.1 hd hs htop hGeom (root_frozen_budget ss fr d0 hn)
    simp only [charge,depthOf,projectionOf,vOf,chosenPart];rw [←hLI];exact hh
  | later d0=>
    change (states 4).L=period s 4 at hLA
    have hGeom:=later_frozen_geom s ss fr ws0 ws7 d0 P hf (by rw [hP,←hLA];exact Nat.dvd_mul_left_of_dvd hA.2.1 k) hsel
    rw [←hLA] at hGeom
    have hh:=scaled_frozen P s.Q a.L (states i).L d0 k (laterFrozenWeight fr d0) w.top (alive a.cs) (alive (states i).cs)
      (laterFrozenChosen ss fr d0) hP hA.2.1 hdQ hA.1 hd hs htop hGeom (later_frozen_budget ss fr d0 hn)
    simp only [charge,depthOf,projectionOf,vOf,chosenPart];rw [←hLI];exact hh

theorem checked_leaf_floor (s:Spec) (P k i E threshold:Nat) (ss:List Selected) (bs:List Bucket) (fr:List Info)
    (ws0 ws7:List (Nat×Nat)) (states:Nat→State) (tail:List Chosen)
    (hi:i≤s.branch.length) (hP:P=k*s.Q) (hE:34≤E) (hn:(ss.map Prod.fst).Nodup)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,semantic s.Q (states j) ∧ (states j).L=period s j)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P)
    (hmem:∀a∈ss,a.1∈allInfos bs fr∧a.1.m∉s.branch.take i)
    (htn:(tail.map (fun l=>l.m/2)).Nodup)
    (ht:∀l∈tail,0<l.m∧l.r<l.m∧l.m∣P∧l.m=2*(l.m/2)∧10000000000<l.m/2∧
      ∃u v a b,u≤E∧v≤E∧a≤E∧b≤E∧l.m/2=2^u*3^v*(5^a*7^b))
    (h:leafOK s bs fr ws0 ws7 i threshold states=true) :
    P*threshold≤1000000*nodeResidual P (period s i) (alive (states i).cs) ((ss.map (fun a=>⟨a.1.m,a.2,0⟩))++tail) := by
  simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hI,hLI⟩:=hState i (Nat.le_refl _)
  have hv:=hI.2.2.2.1
  rw [hLI] at hv
  exact source_leaf_floor s P k i E threshold (states i).live (alive (states i).cs) ss bs fr ws0 ws7 tail (charge s fr i states) hP (by rw [←hLI];exact hI.2.1) hE hb hf hmem hv
    (fun p hp=>charge_sound s P k i ss bs fr ws0 ws7 states p hp (List.all_eq_true.mp h.1 p hp) hi hP hn hb hf hState hsub hsel) htn ht h.2
end EP273.SignedRawLeaf
#print axioms EP273.SignedRawLeaf.checked_leaf_floor
