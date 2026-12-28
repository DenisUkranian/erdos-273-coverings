import SmoothTreeHelpers
import ActualSmoothCore
import CoreTraceBinding
namespace EP273.ActualSmoothTree
open EP273.SmoothTreeHelpers EP273.SmoothCheckedGood EP273.SmoothFamilyBridge EP273.SmoothBranchInduction EP273.PeriodicOrbitDensity EP273.DeepInventory EP273.RootPureInventory EP273.RootPureInventoryData EP273.ActualSmoothRoot EP273.RootSmoothReflection EP273.RootGroupUnion EP273.FiniteFiberCounts EP273.Reduction EP273.PrimePowerCoordinates EP273.SmoothEligibilityBridge EP273.WideNodeProfile EP273.DeepCheckedCharges
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem legal_mono (infos:List Info) (E E' m:Nat) (he:E≤E') (h:legal infos E m) : legal infos E' m := by
  rcases h with h|h
  · exact Or.inl h
  · obtain ⟨h1,h2,u,v,a,b,hu,hv,ha,hb,hp⟩:=h
    exact Or.inr ⟨h1,h2,u,v,a,b,by omega,by omega,by omega,by omega,hp⟩
theorem actual_legal (fs:List (Nat×Nat)) (infos:List Info) (hInventory:∀m∈labels.map Label.m,∃a∈infos,a.m=m)
    (xs:List Actual) (h:∀a∈xs,actualOK (2*axisProd fs) a) :
    ∃E:Nat,34≤E∧∀a∈xs,legal infos E a.1∧keyOK fs a := by
  induction xs with
  | nil=>exact ⟨34,by decide,by simp⟩
  | cons a xs ih=>
    obtain ⟨E,hE,ht⟩:=ih (fun a ha=>h a (by simp [ha]))
    obtain ⟨n,hm,hn,hr,hP,hcore,hprime,hsmooth⟩:=h a (by simp)
    have hd:a.1∣2*axisProd fs:=Nat.dvd_trans (Nat.dvd_lcm_right H a.1) hP
    have hk:keyOK fs a:=keyOK_from_Q fs (2*axisProd fs) 1 a (by simp) ⟨by omega,by omega,hd⟩
    by_cases hc:n≤10000000000
    · obtain ⟨l,hl,hml⟩:=actual_smooth_label a.1 n hm hn hc hsmooth hprime hcore
      obtain ⟨v,hv,hvm⟩:=hInventory a.1 (List.mem_map.mpr ⟨l,hl,hml⟩)
      refine ⟨E,hE,?_⟩
      intro b hb;rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨Or.inl ⟨v,hv,hvm⟩,hk⟩
      · exact ht _ hb
    · obtain ⟨u,v,b,c,he⟩:=smooth_four a.1 n hm (by omega) hsmooth
      let E':=E+u+v+b+c
      have hE':E≤E':=by dsimp [E'];omega
      have hh:a.1/2=n:=by rw [hm,Nat.mul_div_cancel_left _ (by decide:0<2)]
      refine ⟨E',by omega,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · refine ⟨Or.inr ⟨by omega,by omega,u,v,b,c,?_,?_,?_,?_,by rwa [hh]⟩,hk⟩ <;> dsimp [E'] <;> omega
      · exact ⟨legal_mono infos E E' z.1 hE' (ht z hz).1,(ht z hz).2⟩
theorem live_core_eq (cs:List (Nat×Nat)) (hcs:∀a∈cs,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1) (x:Nat) :
    live (liveMask 720 cs) x= !covered cs x := by
  have hc:∀a∈cs,0<a.1∧a.1∣720∧a.2<a.1:=by
    intro a ha
    have hh:=hcs a ha
    have hd:∀m∈EP273.CoreTraceBinding.coreMods,0<m∧m∣720:=by
      have h:EP273.CoreTraceBinding.coreMods.all (fun m=>decide (0<m∧m∣720))=true:=by decide
      intro m hm;exact of_decide_eq_true (List.all_eq_true.mp h m hm)
    exact ⟨(hd a.1 hh.1).1,(hd a.1 hh.1).2,hh.2⟩
  unfold live
  change (liveMask 720 cs).testBit (x%720)= !covered cs x
  rw [EP273.WideNodeProfile.liveMask_bit_exact 720 cs (fun a ha=>(hc a ha).2.2) (x%720) (Nat.mod_lt _ (by decide))]
  have hh:=alive_period 720 cs (fun a ha=>(hc a ha).2.1) x
  change alive cs (x%720)=alive cs x at hh
  rw [hh]
  unfold alive covered
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨a,ha,hv⟩
  · exact ⟨a,ha,by simpa [hit,Nat.mod_eq_of_lt (hc a ha).2.2] using hv⟩
  · exact ⟨a,ha,by simpa [hit,Nat.mod_eq_of_lt (hc a ha).2.2] using hv⟩

theorem actual_tree_floor (fs:List (Nat×Nat)) (s:Spec) (bs:List Bucket) (fr:List Info)
    (id threshold:Nat) (cs:List (Nat×Nat))
    (hrow:rowWord id=liveMask 720 cs) (hcs:∀a∈cs,a.1∈EP273.CoreTraceBinding.coreMods∧a.2<a.1)
    (hInventory:∀m∈labels.map Label.m,∃a∈allInfos bs fr,a.m=m)
    (hg:∀E≥34,good fs threshold cs (allowedAt s bs fr 0 E))
    (xs:List Actual) (hn:(xs.map Prod.fst).Nodup) (hx:∀a∈xs,actualOK (2*axisProd fs) a) :
    2*axisProd fs*threshold≤1000000*actualResidual (2*axisProd fs) (rowWord id) xs := by
  obtain ⟨E,hE,h⟩:=actual_legal fs (allInfos bs fr) hInventory xs hx
  have hh:=hg E hE xs hn (fun a ha=>⟨⟨(h a ha).1,by simp⟩,(h a ha).2⟩)
  have he:residual (2*axisProd fs) (cs++xs)=actualResidual (2*axisProd fs) (rowWord id) xs:=by
    unfold residual actualResidual
    apply congrArg (count (List.range (2*axisProd fs)))
    funext x
    rw [hrow,live_core_eq cs hcs]
    have he:covered xs x=xs.any (actualEvent x):=by
      unfold covered
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor <;> rintro ⟨a,ha,hv⟩
      · obtain ⟨n,hm,hn,hr,_⟩:=hx a ha
        exact ⟨a,ha,by simpa [hit,actualEvent,Nat.mod_eq_of_lt hr] using hv⟩
      · obtain ⟨n,hm,hn,hr,_⟩:=hx a ha
        exact ⟨a,ha,by simpa [hit,actualEvent,Nat.mod_eq_of_lt hr] using hv⟩
    have hc:covered (cs++xs) x=(covered cs x||covered xs x):=by simp [covered,List.any_append]
    rw [hc,he]
    cases a:covered cs x <;> cases b:xs.any (actualEvent x) <;> rfl
  rwa [he] at hh
end EP273.ActualSmoothTree
#print axioms EP273.ActualSmoothTree.actual_tree_floor
