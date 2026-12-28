import OuterFirstDummy273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def firstBefore (p : Nat) : List Nat→List Nat
  | []=>[]
  | q::qs=>if q=p then [] else q::firstBefore p qs

theorem firstBefore_sublist (p : Nat) (ps : List Nat) : (firstBefore p ps).Sublist ps := by
  induction ps with
  | nil=>exact List.Sublist.refl _
  | cons q qs ih=>
    by_cases h:q=p
    · simp [firstBefore,h]
    · simpa [firstBefore,h] using ih.cons₂ q

theorem firstBefore_avoids (p : Nat) (ps : List Nat) : p∉firstBefore p ps := by
  induction ps with
  | nil=>simp [firstBefore]
  | cons q qs ih=>
    by_cases h:q=p
    · simp [firstBefore,h]
    · simp [firstBefore,h,ih,Ne.symm h]

def firstDummyMass (P : ProductSpace) (f : Assignment→Nat) (d : Nat→Nat) (ps : List Nat) (p : Nat) : Nat :=
  mass P (fun x=>f x*atomIndicator p (d p) x*realMask d (firstBefore p ps) x)

/-- Literal first dummy partition. No independence used in splitting. -/
theorem firstDummy_partition (P : ProductSpace) (f : Assignment→Nat) (d : Nat→Nat) (ps : List Nat)
    (hnd : ps.Nodup) : mass P f=mass P (fun x=>f x*realMask d ps x)+nsum (firstDummyMass P f d ps) ps := by
  induction ps generalizing f with
  | nil=>simp [realMask,prod,nsum]
  | cons p ps ih=>
    have hn:=List.nodup_cons.mp hnd
    let F : Assignment→Nat := fun x=>f x*realIndicator p (d p) x
    have hs:=dummy_real_split P f p (d p)
    have ht:=ih F hn.2
    have hhead : firstDummyMass P f d (p::ps) p=mass P (fun x=>f x*atomIndicator p (d p) x) := by
      simp [firstDummyMass,firstBefore,realMask,prod]
    have htail : nsum (firstDummyMass P f d (p::ps)) ps=nsum (firstDummyMass P F d ps) ps := by
      unfold nsum
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      have h:p≠q := fun he=>hn.1 (he.symm ▸ hq)
      unfold firstDummyMass
      apply mass_congr
      intro x
      simp only [firstBefore,h,if_false,realMask,prod,F]
      ac_rfl
    have hall : mass P (fun x=>f x*realMask d (p::ps) x)=mass P (fun x=>F x*realMask d ps x) := by
      apply mass_congr
      intro x
      change f x*(realIndicator p (d p) x*realMask d ps x)=F x*realMask d ps x
      unfold F; ac_rfl
    change _=_+(firstDummyMass P f d (p::ps) p+nsum (firstDummyMass P f d (p::ps)) ps)
    rw [hall,hhead,htail,hs,ht]
    ac_rfl

/-- Bound an individual first-dummy mass by its unconstrained dummy mass
multiplied by the base real probabilities of its strict prefix. -/
theorem firstDummy_term (P : ProductSpace) (f : Assignment→Nat) (d : Nat→Nat) (ps : List Nat) (p : Nat)
    (hnd : P.coords.Nodup) (hpsnd : ps.Nodup) (hp : p∈ps)
    (hps : ∀ p∈ps,p∈P.coords) (ha : ∀ p∈ps,(P.atoms p).Nodup)
    (hd : ∀ p∈ps,d p∈P.atoms p) (hTot : 0<totalMass P P.coords)
    (hf : Depends f P.coords) (hm : ∀ p∈ps,∀ x,f x≤f (update x p (d p))) :
    firstDummyMass P f d ps p*prod (coordMass P) (firstBefore p ps)≤
      mass P (fun x=>f x*atomIndicator p (d p) x)*prod (realWeight P d) (firstBefore p ps) := by
  let F : Assignment→Nat := fun x=>f x*atomIndicator p (d p) x
  have hbefore:=firstBefore_sublist p ps
  have havoid:=firstBefore_avoids p ps
  have hF : Depends F P.coords := by
    intro x y h
    change f x*atomIndicator p (d p) x=f y*atomIndicator p (d p) y
    rw [hf x y h]
    simp [atomIndicator,h p (hps p hp)]
  have hFm : ∀ q∈firstBefore p ps,∀ x,F x≤F (update x q (d q)) := by
    intro q hq x
    have he:p≠q := fun h=>havoid (h.symm ▸ hq)
    change f x*atomIndicator p (d p) x≤f (update x q (d q))*atomIndicator p (d p) (update x q (d q))
    simp only [atomIndicator,update,he,if_false]
    exact Nat.mul_le_mul_right _ (hm q (hbefore.subset hq) x)
  exact real_prefix_deflation P F d (firstBefore p ps) hnd (hpsnd.sublist hbefore)
    (fun q hq=>hps q (hbefore.subset hq)) (fun q hq=>ha q (hbefore.subset hq))
    (fun q hq=>hd q (hbefore.subset hq)) hTot hF hFm

#print axioms firstDummy_partition
#print axioms firstDummy_term
end EP273.CliqueLLL

namespace EP273.CliqueLLL
set_option autoImplicit false

/-- Exact first-dummy charge with common-denominator outward rounding.
Every specified coordinate can have a separate unconditional dummy bound.
No positive conditional probability of a constrained prefix is assumed. -/
theorem firstDummy_budget (P : ProductSpace) (f : Assignment→Nat) (d : Nat→Nat) (ps : List Nat)
    (hnd : P.coords.Nodup) (hpsnd : ps.Nodup)
    (hps : ∀ p∈ps,p∈P.coords) (ha : ∀ p∈ps,(P.atoms p).Nodup)
    (hd : ∀ p∈ps,d p∈P.atoms p) (hC : ∀ p∈ps,0<coordMass P p)
    (hTot : 0<totalMass P P.coords) (hf : Depends f P.coords)
    (hm : ∀ p∈ps,∀ x,f x≤f (update x p (d p)))
    (Hnum Hden loss : Nat→Nat) (K : Nat) (hden : ∀ p∈ps,0<Hden p)
    (hdummy : ∀ p∈ps,mass P (fun x=>f x*atomIndicator p (d p) x)*Hden p≤mass P f*Hnum p)
    (hcharge : ∀ p∈ps,K*Hnum p*prod (realWeight P d) (firstBefore p ps)≤
      loss p*Hden p*prod (coordMass P) (firstBefore p ps)) :
    mass P f*(K-nsum loss ps)≤mass P (fun x=>f x*realMask d ps x)*K := by
  apply dummy_union_survival K (mass P f) _ ps (firstDummyMass P f d ps) loss
  · exact Nat.le_of_eq (firstDummy_partition P f d ps hpsnd)
  · intro p hp
    let B:=prod (coordMass P) (firstBefore p ps)
    let R:=prod (realWeight P d) (firstBefore p ps)
    let J:=mass P (fun x=>f x*atomIndicator p (d p) x)
    let A:=firstDummyMass P f d ps p
    have h1:=firstDummy_term P f d ps p hnd hpsnd hp hps ha hd hTot hf hm
    change A*B≤J*R at h1
    have h2:=hdummy p hp
    change J*Hden p≤mass P f*Hnum p at h2
    have h3:=hcharge p hp
    change K*Hnum p*R≤loss p*Hden p*B at h3
    have hB : 0<B := prod_pos _ _ (fun q hq=>hC q ((firstBefore_sublist p ps).subset hq))
    change A*K≤mass P f*loss p
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (hden p hp) hB)
    calc
      _=(A*B)*(Hden p*K) := by ac_rfl
      _≤(J*R)*(Hden p*K) := Nat.mul_le_mul_right _ h1
      _=(J*Hden p)*(K*R) := by ac_rfl
      _≤(mass P f*Hnum p)*(K*R) := Nat.mul_le_mul_right _ h2
      _=mass P f*(K*Hnum p*R) := by ac_rfl
      _≤mass P f*(loss p*Hden p*B) := Nat.mul_le_mul_left _ h3
      _=_ := by ac_rfl

#print axioms firstDummy_budget
end EP273.CliqueLLL
