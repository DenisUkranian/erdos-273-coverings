import SmoothBranchInduction
namespace EP273.SmoothFamilyBridge
open EP273.SmoothBranchInduction EP273.PeriodicOrbitDensity EP273.DeepInventory EP273.DeepInventoryBinding EP273.DeepNodePartition EP273.RootGroupUnion EP273.DeepLeafChecker EP273.ForcedLeafChecker EP273.RootSmoothReflection EP273.PeriodicNodeBound EP273.DeepCheckedCharges EP273.WideExactProfile EP273.WideNodeProfile EP273.PrimePowerCoordinates EP273.FiniteFiberCounts
set_option autoImplicit false
set_option maxHeartbeats 0
def huge (E m:Nat) : Prop :=
  m=2*(m/2)∧10000000000<m/2∧∃u v a b,u≤E∧v≤E∧a≤E∧b≤E∧m/2=2^u*3^v*(5^a*7^b)
def legal (infos:List Info) (E m:Nat) : Prop := (∃a∈infos,a.m=m)∨huge E m
def norm (a:Nat×Nat) : Nat×Nat := (a.1,a.2%a.1)
def chosenPairs (ss:List Selected) (tail:List Chosen) : List (Nat×Nat) :=
  ss.map selectedPair++tail.map pair
theorem key_dvd (fs:List (Nat×Nat)) (a:Nat×Nat) (h:keyOK fs a) : a.1∣2*axisProd fs := by
  have h0:a.1=2*(a.1/2):=by unfold keyOK at h;omega
  rw [h0]
  exact Nat.mul_dvd_mul_left 2 h.2.2
theorem chosenPairs_mods (ss:List Selected) (tail:List Chosen) :
    (chosenPairs ss tail).map Prod.fst=(ss.map (fun a=>a.1.m))++tail.map Chosen.m := by
  simp [chosenPairs,List.map_append,List.map_map,Function.comp_def,selectedPair,pair]
theorem split_family (fs:List (Nat×Nat)) (infos:List Info) (E:Nat) (xs:List (Nat×Nat))
    (h:∀a∈xs,legal infos E a.1∧keyOK fs a) :
    ∃ss:List Selected,∃tail:List Chosen,
    (chosenPairs ss tail).Perm (xs.map norm) ∧
    (∀a∈ss,a.1∈infos∧0<a.1.m∧a.2<a.1.m∧a.1.m∣2*axisProd fs) ∧
    (∀l∈tail,0<l.m∧l.r<l.m∧l.m∣2*axisProd fs∧huge E l.m) := by
  induction xs with
  | nil=>exact ⟨[],[],List.Perm.refl _,by simp,by simp⟩
  | cons a xs ih=>
    obtain ⟨ss,tail,hperm,hss,ht⟩:=ih (fun a ha=>h a (by simp [ha]))
    have ha:=h a (by simp)
    have hp:0<a.1:=ha.2.1
    have hd:=key_dvd fs a ha.2
    rcases ha.1 with ⟨v,hv,hm⟩|hu
    · let b:Selected:=(v,a.2%a.1)
      refine ⟨b::ss,tail,?_,?_,ht⟩
      · have hh:selectedPair b=norm a:=by simp [selectedPair,norm,b,hm]
        change (selectedPair b::chosenPairs ss tail).Perm (norm a::xs.map norm)
        rw [hh];exact List.Perm.cons _ hperm
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hwm
        · exact ⟨hv,by rwa [hm],by change a.2%a.1<v.m;rw [hm];exact Nat.mod_lt _ hp,by rwa [hm]⟩
        · exact hss _ hwm
    · let b:Chosen:=⟨a.1,a.2%a.1,0⟩
      refine ⟨ss,b::tail,?_,hss,?_⟩
      · change (ss.map selectedPair++pair b::tail.map pair).Perm (norm a::xs.map norm)
        exact (EP273.SmoothBranchInduction.pull_front (pair b) (ss.map selectedPair) (tail.map pair)).trans (List.Perm.cons _ hperm)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hwm
        · exact ⟨hp,Nat.mod_lt _ hp,hd,hu⟩
        · exact ht _ hwm
theorem split_nodup (ss:List Selected) (tail:List Chosen) (xs:List (Nat×Nat))
    (hp:(chosenPairs ss tail).Perm (xs.map norm)) (hn:(xs.map Prod.fst).Nodup)
    (hh:∀a∈tail,a.m=2*(a.m/2)) :
    (ss.map Prod.fst).Nodup ∧ (tail.map (fun a=>a.m/2)).Nodup := by
  have hmods:=hp.map Prod.fst
  rw [chosenPairs_mods] at hmods
  have hnorm:(xs.map norm).map Prod.fst=xs.map Prod.fst:=by simp [List.map_map,Function.comp_def,norm]
  rw [hnorm] at hmods
  have hnd:=hmods.nodup_iff.mpr hn
  have hs: (ss.map (fun a=>a.1.m)).Nodup := List.Nodup.sublist (List.sublist_append_left _ _) hnd
  have ht: (tail.map Chosen.m).Nodup := List.Nodup.sublist (List.sublist_append_right _ _) hnd
  have hss:(ss.map Prod.fst).Nodup:=by
    unfold List.Nodup at hs ⊢
    rw [List.pairwise_map] at hs ⊢
    exact hs.imp (fun h he=>h (congrArg Info.m he))
  have htail:(tail.map (fun a=>a.m/2)).Nodup:=by
    have aux:∀ys:List Chosen,(ys.map Chosen.m).Nodup→(∀a∈ys,a.m=2*(a.m/2))→(ys.map (fun a=>a.m/2)).Nodup:=by
      intro ys
      induction ys with
      | nil=>simp
      | cons y ys ih=>
        intro h hy
        simp only [List.map_cons,List.nodup_cons] at h ⊢
        refine ⟨?_,ih h.2 (fun a ha=>hy a (by simp [ha]))⟩
        intro he
        obtain ⟨w,hw,hEq⟩:=List.mem_map.mp he
        have hy0:=hy y (by simp)
        have hw0:=hy w (by simp [hw])
        exact h.1 (List.mem_map.mpr ⟨w,hw,by omega⟩)
    exact aux tail ht hh
  exact ⟨hss,htail⟩
theorem split_mod_member (ss:List Selected) (tail:List Chosen) (xs:List (Nat×Nat))
    (hp:(chosenPairs ss tail).Perm (xs.map norm)) (a:Selected) (ha:a∈ss) : ∃x∈xs,x.1=a.1.m := by
  have hm:selectedPair a∈chosenPairs ss tail:=List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩))
  obtain ⟨x,hx,he⟩:=List.mem_map.mp (hp.mem_iff.mp hm)
  exact ⟨x,hx,congrArg Prod.fst he⟩
theorem norm_covered (xs:List (Nat×Nat)) (x:Nat) : covered (xs.map norm) x=covered xs x := by
  unfold covered
  simp [List.any_map,Function.comp_def,norm,hit,Nat.mod_mod]
theorem residual_split (P L:Nat) (cs:List (Nat×Nat)) (ss:List Selected) (tail:List Chosen) (xs:List (Nat×Nat))
    (hc:∀a∈cs,0<a.1∧a.1∣L∧a.2<a.1) (hsel:∀a∈ss,a.2<a.1.m)
    (ht:∀a∈tail,a.r<a.m) (hp:(chosenPairs ss tail).Perm (xs.map norm)) :
    nodeResidual P L (alive cs) (ss.map (fun a=>⟨a.1.m,a.2,0⟩)++tail)=residual P (cs++xs) := by
  unfold nodeResidual residual
  apply congrArg (count (List.range P))
  funext x
  rw [alive_period L cs (fun a ha=>(hc a ha).2.1) x]
  have h1:covered cs x=cs.any (fun a=>decide (x%a.1=a.2)):=by
    unfold covered
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨a,ha,hv⟩
    · exact ⟨a,ha,by simpa [hit,Nat.mod_eq_of_lt (hc a ha).2.2] using hv⟩
    · exact ⟨a,ha,by simpa [hit,Nat.mod_eq_of_lt (hc a ha).2.2] using hv⟩
  have h2:covered (ss.map selectedPair) x=(ss.map (fun a:Selected=>(⟨a.1.m,a.2,0⟩:Chosen))).any (event x):=by
    simp only [covered,List.any_map,Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨a,ha,hv⟩
    · exact ⟨a,ha,by simpa [selectedPair,hit,event,Nat.mod_eq_of_lt (hsel a ha)] using hv⟩
    · exact ⟨a,ha,by simpa [selectedPair,hit,event,Nat.mod_eq_of_lt (hsel a ha)] using hv⟩
  have h3:covered (tail.map pair) x=tail.any (event x):=by
    simp only [covered,List.any_map,Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor <;> rintro ⟨a,ha,hv⟩
    · exact ⟨a,ha,by simpa [pair,hit,event,Nat.mod_eq_of_lt (ht a ha)] using hv⟩
    · exact ⟨a,ha,by simpa [pair,hit,event,Nat.mod_eq_of_lt (ht a ha)] using hv⟩
  have h4:=covered_perm _ _ hp x
  rw [norm_covered] at h4
  have h5:covered (cs++xs) x= (covered cs x||covered xs x):=by simp [covered,List.any_append]
  have h6:covered (chosenPairs ss tail) x= (covered (ss.map selectedPair) x||covered (tail.map pair) x):=by simp [covered,chosenPairs,List.any_append]
  rw [h6,h2,h3] at h4
  rw [h5,h1,←h4,List.any_append]
  unfold alive
  cases a:cs.any (fun a=>decide (x%a.1=a.2)) <;>
   cases b:(ss.map (fun a:Selected=>(⟨a.1.m,a.2,0⟩:Chosen))).any (event x) <;>
   cases c:tail.any (event x) <;> simp_all
end EP273.SmoothFamilyBridge
#print axioms EP273.SmoothFamilyBridge.split_family
#print axioms EP273.SmoothFamilyBridge.split_nodup
#print axioms EP273.SmoothFamilyBridge.residual_split
