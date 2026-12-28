import OuterIterativeCaps273
import OuterWeightedRectangleCaps273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Every arbitrary real subset price decreases in the normalized trim. -/
theorem iterative_price_mono (P Q : Adaptive) (g : Nat→Bool)
    (ha : Q.atoms=P.atoms) (hc : Q.C=P.h)
    (hw : ∀ y∈P.atoms,Q.a y=P.a y*P.Z) :
    realPrice Q g*P.C≤realPrice P g*Q.C := by
  unfold realPrice
  rw [ha,hc,←nsum_mul,←nsum_mul]
  apply nsum_mono
  intro y hy
  rw [hw y hy]
  calc
    _=(P.a y*P.Z*P.C)*bInd (g y) := by ac_rfl
    _≤(P.a y*P.h)*bInd (g y) := Nat.mul_le_mul_right _ (iterative_atom_trim P y)
    _=_ := by ac_rfl

/-- All partner rectangle products decrease, before any local saturation. -/
theorem iterative_partner_mono (P Q : Nat→Adaptive) (g : Nat→Nat→Bool) (ps : List Nat)
    (ha : ∀ p∈ps,(Q p).atoms=(P p).atoms) (hc : ∀ p∈ps,(Q p).C=(P p).h)
    (hw : ∀ p∈ps,∀ y∈(P p).atoms,(Q p).a y=(P p).a y*(P p).Z) :
    prod (fun p=>realPrice (Q p) (g p)) ps*prod (fun p=>(P p).C) ps≤
    prod (fun p=>realPrice (P p) (g p)) ps*prod (fun p=>(Q p).C) ps := by
  have h:=prod_mono (fun p=>realPrice (Q p) (g p)*(P p).C)
    (fun p=>realPrice (P p) (g p)*(Q p).C) ps
    (fun p hp=>iterative_price_mono (P p) (Q p) (g p) (ha p hp) (hc p hp) (hw p hp))
  simpa only [prod_mul] using h

/-- Summing and then saturating preserves normalized dominance. Equal
sets of incident labels are used on both sides, but denominators can
change freely. -/
theorem iterative_saturation_mono (xs : List Nat) (P Q : Nat→Nat) (D E : Nat)
    (h : ∀ e∈xs,Q e*D≤P e*E) :
    min E (nsum Q xs)*D≤min D (nsum P xs)*E := by
  have hh:=nsum_mono (fun e=>Q e*D) (fun e=>P e*E) xs h
  rw [nsum_mul,nsum_mul] at hh
  by_cases hD : D≤nsum P xs
  · rw [Nat.min_eq_left hD]
    exact Nat.le_trans (Nat.mul_le_mul_right D (Nat.min_le_left _ _)) (by exact Nat.le_of_eq (Nat.mul_comm E D))
  · rw [Nat.min_eq_right (show nsum P xs≤D by omega)]
    exact Nat.le_trans (Nat.mul_le_mul_right D (Nat.min_le_right _ _)) hh

/-- A denominator-cleared common partner weight from a literal product.
Exact equalities of scaled weights transfer product-cap monotonicity. -/
theorem iterative_partner_scaled (a b c d W V D E : Nat)
    (hc : 0<c) (hd : 0<d)
    (h : b*c≤a*d) (hW : W*c=a*D) (hV : V*d=b*E) :
    V*D≤W*E := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hc hd)
  calc
    _=(V*d)*D*c := by ac_rfl
    _=(b*E)*D*c := by rw [hV]
    _=(b*c)*(D*E) := by ac_rfl
    _≤(a*d)*(D*E) := Nat.mul_le_mul_right _ h
    _=(a*D)*E*d := by ac_rfl
    _=(W*c)*E*d := by rw [hW]
    _=_ := by ac_rfl

/-- Full saturation monotonicity for the same finite literal events,
with exact partner product weights before and after trimming. -/
theorem iterative_literal_deficit (P Q : Nat→Adaptive) (events : List Nat)
    (support : Nat→List Nat) (cyl : Nat→Nat→Nat→Bool) (W V : Nat→Nat→Nat)
    (ha : ∀ p,(Q p).atoms=(P p).atoms) (hc : ∀ p,(Q p).C=(P p).h)
    (hw : ∀ p,∀ y∈(P p).atoms,(Q p).a y=(P p).a y*(P p).Z)
    (hW : ∀ p e,e∈clique support p events→
      W p e*prod (fun r=>(P r).C) ((support e).erase p)=
      prod (fun r=>realPrice (P r) (cyl e r)) ((support e).erase p)*(P p).Z)
    (hV : ∀ p e,e∈clique support p events→
      V p e*prod (fun r=>(Q r).C) ((support e).erase p)=
      prod (fun r=>realPrice (Q r) (cyl e r)) ((support e).erase p)*(Q p).Z)
    (hzP : ∀ p y,y∈(P p).atoms→(P p).z y=min (P p).Z
      (nsum (fun e=>if cyl e p y then W p e else 0) (clique support p events)))
    (hzQ : ∀ p y,y∈(Q p).atoms→(Q p).z y=min (Q p).Z
      (nsum (fun e=>if cyl e p y then V p e else 0) (clique support p events)))
    (p : Nat) : ((Q p).base-(Q p).good)*(P p).base≤((P p).base-(P p).good)*(Q p).base := by
  apply iterative_deficit_mono (P p) (Q p) (ha p) (hc p) (hw p)
  intro y hy
  rw [hzP p y hy,hzQ p y ((ha p).symm ▸ hy)]
  apply iterative_saturation_mono
  intro e he
  by_cases h:cyl e p y=true
  · rw [if_pos h,if_pos h]
    apply iterative_partner_scaled
      (prod (fun r=>realPrice (P r) (cyl e r)) ((support e).erase p))
      (prod (fun r=>realPrice (Q r) (cyl e r)) ((support e).erase p))
      (prod (fun r=>(P r).C) ((support e).erase p))
      (prod (fun r=>(Q r).C) ((support e).erase p))
      (W p e) (V p e) (P p).Z (Q p).Z
    · exact prod_pos _ _ (fun r _=>(P r).hC)
    · exact prod_pos _ _ (fun r _=>(Q r).hC)
    · exact iterative_partner_mono P Q (cyl e) _ (fun r _=>ha r) (fun r _=>hc r) (fun r _=>hw r)
    · exact hW p e he
    · exact hV p e he
  · simp [h]

#print axioms iterative_literal_deficit
#print axioms iterative_price_mono
#print axioms iterative_partner_mono
#print axioms iterative_saturation_mono
#print axioms iterative_partner_scaled
end EP273.CliqueLLL
