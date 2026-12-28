import OuterDummyInflation273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def realMask (d : Nat→Nat) (ps : List Nat) (x : Assignment) : Nat :=
  prod (fun p=>realIndicator p (d p) x) ps

theorem realMask_depends (P : ProductSpace) (d : Nat→Nat) (ps : List Nat)
    (hps : ∀ p∈ps,p∈P.coords) : Depends (realMask d ps) P.coords := by
  intro x y h
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    change realIndicator p (d p) x*realMask d ps x=realIndicator p (d p) y*realMask d ps y
    rw [ih (fun q hq=>hps q (by simp [hq]))]
    simp [realIndicator,h p (hps p (by simp))]

theorem realMask_update_outside (d : Nat→Nat) (ps : List Nat) (x : Assignment)
    (p a : Nat) (hp : p∉ps) : realMask d ps (update x p a)=realMask d ps x := by
  induction ps with
  | nil=>rfl
  | cons q qs ih=>
    have he:q≠p := fun h=>hp (by simp [h])
    change realIndicator q (d q) (update x p a)*realMask d qs (update x p a)=_
    rw [ih (fun h=>hp (by simp [h]))]
    simp [realMask,prod,realIndicator,update,he]

def realWeight (P : ProductSpace) (d : Nat→Nat) (p : Nat) : Nat :=
  coordMass P p-P.weight p (d p)

theorem real_prefix_deflation (P : ProductSpace) (f : Assignment→Nat) (d : Nat→Nat)
    (ps : List Nat) (hnd : P.coords.Nodup) (hpsnd : ps.Nodup)
    (hps : ∀ p∈ps,p∈P.coords) (ha : ∀ p∈ps,(P.atoms p).Nodup)
    (hd : ∀ p∈ps,d p∈P.atoms p) (hTot : 0<totalMass P P.coords)
    (hf : Depends f P.coords) (hm : ∀ p∈ps,∀ x,f x≤f (update x p (d p))) :
    mass P (fun x=>f x*realMask d ps x)*prod (coordMass P) ps≤
      mass P f*prod (realWeight P d) ps := by
  induction ps with
  | nil=>simp [realMask,prod]
  | cons p ps ih=>
    have hn:=List.nodup_cons.mp hpsnd
    have hp:=hps p (by simp)
    let F : Assignment→Nat := fun x=>f x*realMask d ps x
    have hF : Depends F P.coords := by
      intro x y h
      change f x*realMask d ps x=f y*realMask d ps y
      rw [hf x y h,realMask_depends P d ps (fun q hq=>hps q (by simp [hq])) x y h]
    have hFm : ∀ x,F x≤F (update x p (d p)) := by
      intro x
      change f x*realMask d ps x≤f (update x p (d p))*realMask d ps (update x p (d p))
      rw [realMask_update_outside d ps x p (d p) hn.1]
      exact Nat.mul_le_mul_right _ (hm p (by simp) x)
    have h1:=real_deflation P F p (d p) hnd hp (ha p (by simp)) (hd p (by simp)) hTot hF hFm
    have h2:=ih hn.2 (fun q hq=>hps q (by simp [hq])) (fun q hq=>ha q (by simp [hq]))
      (fun q hq=>hd q (by simp [hq])) (fun q hq=>hm q (by simp [hq]))
    change mass P F*prod (coordMass P) ps≤mass P f*prod (realWeight P d) ps at h2
    have he : (fun x=>f x*realMask d (p::ps) x)=(fun x=>F x*realIndicator p (d p) x) := by
      funext x; change f x*(realIndicator p (d p) x*realMask d ps x)=_; unfold F; ac_rfl
    rw [he]
    change _*(coordMass P p*prod (coordMass P) ps)≤mass P f*(realWeight P d p*prod (realWeight P d) ps)
    calc
      _=(mass P (fun x=>F x*realIndicator p (d p) x)*coordMass P p)*prod (coordMass P) ps := by ac_rfl
      _≤(mass P F*realWeight P d p)*prod (coordMass P) ps := Nat.mul_le_mul_right _ h1
      _=(mass P F*prod (coordMass P) ps)*realWeight P d p := by ac_rfl
      _≤(mass P f*prod (realWeight P d) ps)*realWeight P d p := Nat.mul_le_mul_right _ h2
      _=_ := by ac_rfl

#print axioms real_prefix_deflation
end EP273.CliqueLLL
