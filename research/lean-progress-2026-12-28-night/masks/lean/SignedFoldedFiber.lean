import SignedPackedFiber
import WidePackedState
namespace EP273.SignedFoldedFiber
open EP273.SignedStateProjection EP273.SignedFiberCheck EP273.RootSmoothReflection EP273.RootProjectionCRT EP273.Reduction EP273.FiniteFiberCounts EP273.WidePackedState EP273.WidePackedProjection
set_option autoImplicit false
set_option maxHeartbeats 0
def filteredMask (mask m r:Nat) : Nat := mask &&& blockMask H (H.gcd m) (r%(H.gcd m))
def foldShape (P m d:Nat) : Prop :=
  H.gcd (m.lcm d)=(H.gcd m).lcm (H.gcd d) ∧ H.lcm (m.lcm d)∣P
def foldedTerm (P mask:Nat) (t:STerm) (d r:Nat) : Nat :=
  if t.c.r%(t.c.m.gcd d)=r%(t.c.m.gcd d) then
    basisCount (filteredMask mask t.c.m t.c.r) (H.gcd d) (r%(H.gcd d))*(P/(H.lcm (t.c.m.lcm d)))
  else 0
theorem folded_basis (mask m u d r c:Nat)
    (hH:0<H) (hshape:H.gcd (m.lcm d)=(H.gcd m).lcm (H.gcd d))
    (hc1:c%m=u) (hc2:c%d=r) :
    basisCount mask (H.gcd (m.lcm d)) (c%(H.gcd (m.lcm d))) =
    basisCount (filteredMask mask m u) (H.gcd d) (r%(H.gcd d)) := by
  let g:=H.gcd (m.lcm d)
  let a:=H.gcd m
  let b:=H.gcd d
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ hH
  have ha:0<a:=Nat.gcd_pos_of_pos_left _ hH
  have hb:0<b:=Nat.gcd_pos_of_pos_left _ hH
  have hgH:g∣H:=Nat.gcd_dvd_left _ _
  have haH:a∣H:=Nat.gcd_dvd_left _ _
  have hbH:b∣H:=Nat.gcd_dvd_left _ _
  have hga:a∣g:=by change a∣H.gcd (m.lcm d);rw [hshape];exact Nat.dvd_lcm_left _ _
  have hgb:b∣g:=by change b∣H.gcd (m.lcm d);rw [hshape];exact Nat.dvd_lcm_right _ _
  have hca:c%a=u%a:=by rw [←hc1,Nat.mod_mod_of_dvd c (Nat.gcd_dvd_right H m)]
  have hcb:c%b=r%b:=by rw [←hc2,Nat.mod_mod_of_dvd c (Nat.gcd_dvd_right H d)]
  have hh:∀x,x%g=c%g↔x%a=u%a∧x%b=r%b:=by
    intro x
    constructor
    · intro h
      have h1:=congrArg (fun n=>n%a) h
      have h2:=congrArg (fun n=>n%b) h
      change x%g%a=c%g%a at h1
      change x%g%b=c%g%b at h2
      rw [Nat.mod_mod_of_dvd x hga,Nat.mod_mod_of_dvd c hga,hca] at h1
      rw [Nat.mod_mod_of_dvd x hgb,Nat.mod_mod_of_dvd c hgb,hcb] at h2
      exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩
      have h1':x%g%a=c%g%a:=by rw [Nat.mod_mod_of_dvd x hga,Nat.mod_mod_of_dvd c hga,hca,h1]
      have h2':x%g%b=c%g%b:=by rw [Nat.mod_mod_of_dvd x hgb,Nat.mod_mod_of_dvd c hgb,hcb,h2]
      exact noncoprime_crt_unique a b (x%g) (c%g) (by rw [←hshape];exact Nat.mod_lt _ hg) (by rw [←hshape];exact Nat.mod_lt _ hg) h1' h2'
  change basisCount mask g (c%g)=basisCount (filteredMask mask m u) b (r%b)
  rw [basis_filter mask g _ hg hgH (Nat.mod_lt _ hg),basis_filter _ b _ hb hbH (Nat.mod_lt _ hb)]
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  have hxH:=List.mem_range.mp hx
  have hblock:(blockMask H a (u%a)).testBit x=true↔x%a=u%a:=by
    rw [blockMask_bit]
    simp [hxH,HalfHits,Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,filteredMask,Nat.testBit_and,Bool.and_eq_true]
  rw [hh]
  change (x%a=u%a∧x%b=r%b)∧mask.testBit x=true ↔ x%b=r%b∧mask.testBit x=true∧(blockMask H a (u%a)).testBit x=true
  rw [hblock]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h2,h3,h1⟩
  · rintro ⟨h1,h2,h3⟩;exact ⟨⟨h3,h1⟩,h2⟩

theorem foldedTerm_sound (P mask:Nat) (t:STerm) (d r:Nat) (ht:valid t.c)
    (hd:0<d) (hr:r<d) (hs:foldShape P t.c.m d) :
    foldedTerm P mask t d r=EP273.FiniteFiberCounts.count (List.range P) (fun x=>hit t.c x&&fiber mask ⟨d,r⟩ x) := by
  unfold foldedTerm
  by_cases h:t.c.r%(t.c.m.gcd d)=r%(t.c.m.gcd d)
  · rw [if_pos h]
    obtain ⟨z,hz,hm,hd'⟩:=noncoprime_crt t.c.m d t.c.r r ht.1 hd ht.2 hr h
    let q:Option Cylinder:=some ⟨t.c.m.lcm d,z⟩
    have hmeet:meetOK t.c ⟨d,r⟩ q=true:=by
      exact decide_eq_true ⟨rfl,hz,hm,hd'⟩
    have hvalid:periodValid P q:=by
      exact ⟨⟨Nat.zero_lt_of_lt hz,hz⟩,hs.2⟩
    have hh:=term_value_sound P mask t ⟨d,r⟩ q ht ⟨hd,hr⟩ hmeet hvalid
    change basisCount mask (H.gcd (t.c.m.lcm d)) (z%(H.gcd (t.c.m.lcm d)))*(P/(H.lcm (t.c.m.lcm d)))=_ at hh
    rw [folded_basis mask t.c.m t.c.r d r z (by decide) hs.1 hm hd'] at hh
    exact hh
  · rw [if_neg h]
    exact term_value_sound P mask t ⟨d,r⟩ none ht ⟨hd,hr⟩ (decide_eq_true h) trivial

def foldedSigned (P mask:Nat) (d r:Nat) (ts:List STerm) : Int :=
  (ts.map (fun t=>t.sign*Int.ofNat (foldedTerm P mask t d r))).sum
theorem foldedSigned_sound (P mask:Nat) (d r:Nat) (ts:List STerm)
    (hd:0<d) (hr:r<d) (hs:∀t∈ts,valid t.c∧foldShape P t.c.m d) :
    foldedSigned P mask d r ts=EP273.SignedCylinderExpansion.signedCount (termList ts) (List.range P) (fiber mask ⟨d,r⟩) := by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have ht:=hs t (by simp)
    simp only [foldedSigned,List.map_cons,List.sum_cons,termList,EP273.SignedCylinderExpansion.signedCount]
    have hh:=ih (fun t ht=>hs t (by simp [ht]))
    simp only [foldedSigned,termList] at hh
    rw [foldedTerm_sound P mask t d r ht.1 hd hr ht.2,←count_eq_nat,hh]
end EP273.SignedFoldedFiber
#print axioms EP273.SignedFoldedFiber.foldedTerm_sound
#print axioms EP273.SignedFoldedFiber.foldedSigned_sound
