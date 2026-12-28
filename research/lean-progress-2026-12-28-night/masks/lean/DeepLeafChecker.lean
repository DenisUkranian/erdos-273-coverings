import DeepCheckedCharges
namespace EP273.DeepLeafChecker
open EP273.FiniteFiberCounts EP273.RootSmoothReflection EP273.RootGroupUnion EP273.DeepInventory EP273.DeepInventoryBinding EP273.DeepNodePartition EP273.WideNodeProfile EP273.WideExactProfile EP273.PeriodicProjectionRatio EP273.PeriodicNodeBound EP273.DeepCheckedCharges
set_option autoImplicit false
set_option maxHeartbeats 0
structure State where
  L : Nat
  cs : List (Nat×Nat)
  rows : List EP273.WideNodeProfile.Row
  exacts : List ExactRow

def stateChecked (a:State) : Bool := fullStateOK a.L a.cs a.rows a.exacts

def defaultRow : EP273.WideNodeProfile.Row := ⟨0,0,0,0⟩
def rowOf (a:State) (d:Nat) : EP273.WideNodeProfile.Row := (a.rows.find? (fun r=>decide (r.d=d))).getD defaultRow

def rowPresent (a:State) (d:Nat) : Bool := a.rows.any (fun r=>decide (r.d=d))

theorem rowOf_sound (a:State) (d:Nat) (h:rowPresent a d=true) : rowOf a d∈a.rows ∧ (rowOf a d).d=d := by
  unfold rowPresent rowOf at *
  cases e:a.rows.find? (fun r=>decide (r.d=d))
  · have he:=List.find?_eq_none.mp e
    obtain ⟨r,hr,hp⟩:=List.any_eq_true.mp h
    have hh:=he r hr
    simp [hp] at hh
  · rename_i r
    have hh:=List.find?_some e
    rw [Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some e,of_decide_eq_true hh⟩

def depthOf (i:Nat) : Part→Nat
  | .active _=>i
  | .froze j _=>j
  | .initial _=>0
  | .later _=>4

def projectionOf : Part→Nat
  | .active b=>b.d
  | .froze _ b=>b.d
  | .initial d=>d
  | .later d=>d

def vOf (s:Spec) (fr:List Info) (i:Nat) : Part→Nat
  | .active b=>((b.fees[i]?).getD (0,0)).1
  | .froze j b=>((b.fees[j]?).getD (0,0)).2
  | .initial d=>rootFrozenWeight fr d
  | .later d=>laterFrozenWeight fr d

def charge (s:Spec) (fr:List Info) (i:Nat) (states:Nat→State) (p:Part) : Nat :=
  let a:=states (depthOf i p);let d:=projectionOf p;let w:=rowOf a (a.L.gcd d);let v:=vOf s fr i p
  match p with
  | .active _=>rankFee s.Q a.L d v w
  | _=>topQ s.Q a.L d w*v

def partOK (s:Spec) (i:Nat) (states:Nat→State) (p:Part) : Bool :=
  decide (0<projectionOf p ∧ projectionOf p∣s.Q ∧ depthOf i p≤i) &&
  rowPresent (states (depthOf i p)) ((states (depthOf i p)).L.gcd (projectionOf p))

def liveRow (a:State) : ExactRow := (a.exacts.find? (fun r=>decide (r.d=1∧r.r=0))).getD ⟨0,0,0⟩
def livePresent (a:State) : Bool := a.exacts.any (fun r=>decide (r.d=1∧r.r=0))

theorem liveRow_sound (a:State) (h:livePresent a=true) : liveRow a∈a.exacts ∧ (liveRow a).d=1 ∧ (liveRow a).r=0 := by
  unfold livePresent liveRow at *
  cases e:a.exacts.find? (fun r=>decide (r.d=1∧r.r=0))
  · have he:=List.find?_eq_none.mp e
    obtain ⟨r,hr,hp⟩:=List.any_eq_true.mp h
    have hh:=he r hr
    simp [hp] at hh
  · rename_i r
    have hh:=List.find?_some e
    rw [Option.getD_some]
    exact ⟨List.mem_of_find?_eq_some e,of_decide_eq_true hh⟩

def liveQ (s:Spec) (a:State) : Nat := (liveRow a).value*(s.Q/a.L)

def leafOK (s:Spec) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat)) (i threshold:Nat) (states:Nat→State) : Bool :=
  let ds:=descriptors bs ws0 ws7 i
  ds.all (partOK s i states) && livePresent (states i) &&
  decide (s.Q*(T/1000000)*threshold+68392*s.Q+(ds.map (charge s fr i states)).sum≤T*liveQ s (states i))

theorem part_spec (bs:List Bucket) (ws0 ws7:List (Nat×Nat)) (i:Nat) (p:Part) (hp:p∈descriptors bs ws0 ws7 i) :
    match p with
    | .active b=>b∈bs
    | .froze j b=>j≤i∧b∈bs
    | .initial d=>i<4∧∃a∈ws0,a.1=d
    | .later d=>4≤i∧∃a∈ws7,a.1=d := by
  unfold descriptors at hp
  simp only [List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range] at hp
  rcases hp with (⟨b,hb,rfl⟩|⟨j,hj,b,hb,rfl⟩)|hp
  · exact hb
  · exact ⟨by omega,hb⟩
  · split at hp
    next hi=>
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
      exact ⟨hi,a,ha,rfl⟩
    next hi=>
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
      exact ⟨by omega,a,ha,rfl⟩

/-- Every local charge in a checked source leaf is a bound on the
actual selected family. All profile maxima, source projection geometry,
budgets, and ancestor subset conditions are explicit kernel proofs. -/
theorem charge_sound (s:Spec) (P k i:Nat) (ss:List Selected) (bs:List Bucket) (fr:List Info) (ws0 ws7:List (Nat×Nat))
    (states:Nat→State) (p:Part) (hp:p∈descriptors bs ws0 ws7 i) (hc:partOK s i states p=true)
    (hi:i≤s.branch.length) (hP:P=k*s.Q) (hn:(ss.map Prod.fst).Nodup)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,stateChecked (states j)=true ∧ (states j).L=period s j ∧ period s j∣s.Q)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P) :
    T*EP273.PeriodicGroupUnion.groupLoss P (period s i) (alive (states i).cs) (chosenPart s ss fr i p)≤k*charge s fr i states p := by
  have hpSpec:=part_spec bs ws0 ws7 i p hp
  simp only [partOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hd,hdQ,hdepth⟩:=hc.1
  let a:=states (depthOf i p);let d:=projectionOf p;let w:=rowOf a (a.L.gcd d)
  obtain ⟨hw,hwd⟩:=rowOf_sound a (a.L.gcd d) hc.2
  obtain ⟨hA,hLA,hLQ⟩:=hState (depthOf i p) hdepth
  obtain ⟨hI,hLI,hIQ⟩:=hState i (Nat.le_refl _)
  have hNew:∀a∈(states i).cs,a.1∣period s i := by
    intro a ha
    simp only [stateChecked,fullStateOK,stateOK,Bool.and_eq_true,decide_eq_true_eq] at hI
    have hh:0<a.1∧a.1∣(states i).L∧a.2<a.1:=of_decide_eq_true (List.all_eq_true.mp hI.1.1.2 a ha)
    rw [hLI] at hh
    exact hh.2.1
  cases p with
  | active b=>
    have hB:=List.all_eq_true.mp hb b hpSpec
    obtain ⟨hj,hv,_⟩:=bucket_fee_at s b hB i hi
    have hrow:((b.fees[i]?).getD (0,0)).1=activeWeight s b.rs i := by rw [List.getElem?_eq_getElem hj,Option.getD_some,hv]
    have hA':stateOK (period s i) (states i).cs (states i).rows=true := by
      simp only [stateChecked,fullStateOK,Bool.and_eq_true] at hI
      simpa [←hLI] using hI.1
    have hwd' : w.d=(period s i).gcd b.d:=by
      change w.d=(states i).L.gcd b.d at hwd
      rwa [hLI] at hwd
    have hh:=active_source_charge s P k i ss b (states i).cs (states i).rows w hw hn hB hi hP hIQ hd hdQ hwd' hA' hsel
    simp only [charge,vOf,depthOf,projectionOf,chosenPart]
    change _≤k*rankFee s.Q (states i).L b.d ((b.fees[i]?).getD (0,0)).1 w
    rw [hLI,hrow]
    exact hh
  | froze j b=>
    have hB:=List.all_eq_true.mp hb b hpSpec.2
    have hj:j≤s.branch.length:=Nat.le_trans hpSpec.1 hi
    obtain ⟨hjf,_,hv⟩:=bucket_fee_at s b hB j hj
    have hrow:((b.fees[j]?).getD (0,0)).2=freezeWeight b.rs j:=by rw [List.getElem?_eq_getElem hjf,Option.getD_some,hv]
    have hla:(states j).L=period s j:=hLA
    have hA':stateOK (period s j) (states j).cs (states j).rows=true:=by
      simp only [stateChecked,fullStateOK,Bool.and_eq_true] at hA
      rw [←hla]
      exact hA.1
    have hwd':w.d=(period s j).gcd b.d:=by
      change w.d=(states j).L.gcd b.d at hwd
      rwa [hla] at hwd
    have hQj:period s j∣s.Q:=hLQ
    have hGeom:=newly_frozen_geom s ss b j P hB hj (by rw [hP];exact Nat.dvd_mul_left_of_dvd hQj k) hsel
    have hBudget:=newly_frozen_budget ss b j hn
    have hh:=source_frozen_charge P s.Q (period s j) (period s i) b.d k (freezeWeight b.rs j) (states j).cs (states i).cs (states j).rows w hw _ hA' hP hQj hd hdQ hwd' hNew (hsub j hpSpec.1) hGeom hBudget
    simp only [charge,vOf,depthOf,projectionOf,chosenPart]
    change _≤k*(topQ s.Q (states j).L b.d w*((b.fees[j]?).getD (0,0)).2)
    rw [hrow,hla]
    exact hh
  | initial d0=>
    have hla:(states 0).L=period s 0:=hLA
    have hA':stateOK (period s 0) (states 0).cs (states 0).rows=true:=by
      simp only [stateChecked,fullStateOK,Bool.and_eq_true] at hA
      rw [←hla]
      exact hA.1
    have hwd':w.d=(period s 0).gcd d0:=by
      change w.d=(states 0).L.gcd d0 at hwd
      rwa [hla] at hwd
    have hQj:period s 0∣s.Q:=hLQ
    have hGeom:=initial_frozen_geom s ss fr ws0 ws7 d0 P hf (by rw [hP];exact Nat.dvd_mul_left_of_dvd hQj k) hsel
    have hBudget:=root_frozen_budget ss fr d0 hn
    have hh:=source_frozen_charge P s.Q (period s 0) (period s i) d0 k (rootFrozenWeight fr d0) (states 0).cs (states i).cs (states 0).rows w hw _ hA' hP hQj hd hdQ hwd' hNew (hsub 0 (by omega)) hGeom hBudget
    simp only [charge,vOf,depthOf,projectionOf,chosenPart]
    change _≤k*(topQ s.Q (states 0).L d0 w*rootFrozenWeight fr d0)
    rw [hla];exact hh
  | later d0=>
    have hla:(states 4).L=period s 4:=hLA
    have hA':stateOK (period s 4) (states 4).cs (states 4).rows=true:=by
      simp only [stateChecked,fullStateOK,Bool.and_eq_true] at hA
      rw [←hla]
      exact hA.1
    have hwd':w.d=(period s 4).gcd d0:=by
      change w.d=(states 4).L.gcd d0 at hwd
      rwa [hla] at hwd
    have hQj:period s 4∣s.Q:=hLQ
    have hGeom:=later_frozen_geom s ss fr ws0 ws7 d0 P hf (by rw [hP];exact Nat.dvd_mul_left_of_dvd hQj k) hsel
    have hBudget:=later_frozen_budget ss fr d0 hn
    have hh:=source_frozen_charge P s.Q (period s 4) (period s i) d0 k (laterFrozenWeight fr d0) (states 4).cs (states i).cs (states 4).rows w hw _ hA' hP hQj hd hdQ hwd' hNew (hsub 4 hpSpec.1) hGeom hBudget
    simp only [charge,vOf,depthOf,projectionOf,chosenPart]
    change _≤k*(topQ s.Q (states 4).L d0 w*laterFrozenWeight fr d0)
    rw [hla];exact hh
theorem liveQ_sound (s:Spec) (a:State) (h:stateChecked a=true) (hp:livePresent a=true) (hdiv:a.L∣s.Q) :
    count (List.range s.Q) (EP273.PeriodicProjectionRatio.live a.L (alive a.cs))=liveQ s a := by
  obtain ⟨hm,hd,hr⟩:=liveRow_sound a hp
  have hh:=exact_source_count s.Q a.L 1 0 a.cs a.rows a.exacts h (liveRow a) hm (by decide) (by decide)
    (by simpa using hdiv) (by simpa using hd) (by simpa using hr)
  unfold liveQ
  simpa [classCount,Nat.mod_one] using hh

/-- Complete checked source leaf: all geometric/numeric bounds are
obtained from the verified leaf checker, literal ancestor profiles and
source inventory tables. No externally asserted scalar fee is needed. -/
theorem checked_leaf_floor (s:Spec) (P k i E threshold:Nat) (ss:List Selected) (bs:List Bucket) (fr:List Info)
    (ws0 ws7:List (Nat×Nat)) (states:Nat→State) (tail:List Chosen)
    (hi:i≤s.branch.length) (hP:P=k*s.Q) (hE:34≤E) (hn:(ss.map Prod.fst).Nodup)
    (hb:bs.all (bucketOK s)=true) (hf:rootFrozenOK s fr ws0 ws7=true)
    (hState:∀j≤i,stateChecked (states j)=true ∧ (states j).L=period s j ∧ period s j∣s.Q)
    (hsub:∀j≤i,∀a∈(states j).cs,a∈(states i).cs)
    (hsel:∀a∈ss,0<a.1.m∧a.2<a.1.m∧a.1.m∣P)
    (hmem:∀a∈ss,a.1∈allInfos bs fr∧a.1.m∉s.branch.take i)
    (htn:(tail.map (fun l=>l.m/2)).Nodup)
    (ht:∀l∈tail,0<l.m∧l.r<l.m∧l.m∣P∧l.m=2*(l.m/2)∧10000000000<l.m/2∧
      ∃u v a b,u≤E∧v≤E∧a≤E∧b≤E∧l.m/2=2^u*3^v*(5^a*7^b))
    (h:leafOK s bs fr ws0 ws7 i threshold states=true) :
    P*threshold≤1000000*nodeResidual P (period s i) (alive (states i).cs) ((ss.map (fun a=>⟨a.1.m,a.2,0⟩))++tail) := by
  simp only [leafOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hI,hLI,hIQ⟩:=hState i (Nat.le_refl _)
  have hv:=liveQ_sound s (states i) hI h.1.2 (by rwa [hLI])
  rw [hLI] at hv
  exact source_leaf_floor s P k i E threshold (liveQ s (states i)) (alive (states i).cs) ss bs fr ws0 ws7 tail (charge s fr i states) hP hIQ hE hb hf hmem hv
    (fun p hp=>charge_sound s P k i ss bs fr ws0 ws7 states p hp (List.all_eq_true.mp h.1.1 p hp) hi hP hn hb hf hState hsub hsel) htn ht h.2

end EP273.DeepLeafChecker
#print axioms EP273.DeepLeafChecker.charge_sound

#print axioms EP273.DeepLeafChecker.checked_leaf_floor
