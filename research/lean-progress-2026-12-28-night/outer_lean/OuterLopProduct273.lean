import OuterLiteralEvents273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def lopRectInd (q : Nat→Nat→Bool) (ps : List Nat) (x : Assignment) : Nat :=
  prod (fun p=>bInd (q p (x p))) ps

def lopAxisMass (P : ProductSpace) (q : Nat→Nat→Bool) (p : Nat) : Nat :=
  nsum (fun y=>P.weight p y*bInd (q p y)) (P.atoms p)

theorem lop_nsum_split (xs : List Nat) (f : Nat→Nat) (g : Nat→Bool) :
    nsum f xs=nsum (fun y=>if g y then f y else 0) xs+nsum (fun y=>if g y then 0 else f y) xs := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>cases h:g y <;> simp only [nsum,List.map_cons,List.sum_cons,h,if_true,if_false,Bool.false_eq_true] at * <;> omega

/-- One-coordinate exact averaging: if every inside value is no larger
than every outside value, conditioning on inside cannot raise the mean.
This is valid even if either side has zero mass. -/
theorem lop_axis_average (xs : List Nat) (w f : Nat→Nat) (g : Nat→Bool)
    (h : ∀ y∈xs,∀ z∈xs,g y=true→g z=false→f y≤f z) :
    nsum (fun y=>w y*f y*bInd (g y)) xs*nsum w xs≤
      nsum (fun y=>w y*f y) xs*nsum (fun y=>w y*bInd (g y)) xs := by
  let Wi:=nsum (fun y=>if g y then w y else 0) xs
  let Wo:=nsum (fun y=>if g y then 0 else w y) xs
  let Si:=nsum (fun y=>if g y then w y*f y else 0) xs
  let So:=nsum (fun y=>if g y then 0 else w y*f y) xs
  have hi : nsum (fun y=>w y*f y*bInd (g y)) xs=Si := by
    unfold Si nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    cases g y <;> simp [bInd]
  have hw : nsum (fun y=>w y*bInd (g y)) xs=Wi := by
    unfold Wi nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    cases g y <;> simp [bInd]
  have hcross : Si*Wo≤So*Wi := by
    unfold Si Wi
    rw [←nsum_mul,←nsum_mul_left]
    apply nsum_mono
    intro y hy
    by_cases hyi:g y=true
    · rw [if_pos hyi,if_pos hyi]
      have hu : f y*Wo≤So := by
        unfold Wo So
        rw [←nsum_mul_left]
        apply nsum_mono
        intro z hz
        cases hzo:g z
        · simp only [hzo,Bool.false_eq_true,if_false]
          rw [Nat.mul_comm (f y) (w z)]
          exact Nat.mul_le_mul_left _ (h y hy z hz hyi hzo)
        · simp
      calc
        _=w y*(f y*Wo) := by ac_rfl
        _≤w y*So := Nat.mul_le_mul_left _ hu
        _=_ := by ac_rfl
    · simp [hyi]
  rw [hi,hw,lop_nsum_split xs w g,lop_nsum_split xs (fun y=>w y*f y) g]
  change Si*(Wi+Wo)≤(Si+So)*Wi
  rw [Nat.mul_add,Nat.add_mul]
  omega

theorem lop_update_comm (x : Assignment) (p r y z : Nat) (h:p≠r) :
    update (update x p y) r z=update (update x r z) p y := by
  funext s
  by_cases hp:s=p
  · subst s; simp [update,h]
  · by_cases hr:s=r
    · subst s; simp [update,Ne.symm h]
    · simp [update,hp,hr]

theorem lop_update_overwrite (x : Assignment) (p y z : Nat) :
    update (update x p y) p z=update x p z := by
  funext s
  by_cases hp:s=p <;> simp [update,hp]

/-- Integration over other coordinates preserves the inside/outside
pointwise ordering for this coordinate. -/
theorem lop_expect_update_le (P : ProductSpace) (ps : List Nat) (p : Nat) (f : Assignment→Nat)
    (q : Nat→Nat→Bool) (x : Assignment) (y z : Nat) (hp : p∉ps)
    (hy : q p y=true) (hz : q p z=false)
    (hm : ∀ x a,q p (x p)=false→q p a=true→f (update x p a)≤f x) :
    expect P ps f (update x p y)≤expect P ps f (update x p z) := by
  induction ps generalizing x with
  | nil=>
    have h:=hm (update x p z) y (by simp [update,hz]) hy
    rw [lop_update_overwrite] at h
    exact h
  | cons r rs ih=>
    have hne:p≠r := fun h=>hp (by simp [h])
    have ht:p∉rs := fun h=>hp (by simp [h])
    apply nsum_mono
    intro a _
    apply Nat.mul_le_mul_left
    rw [lop_update_comm x p r y a hne,lop_update_comm x p r z a hne]
    exact ih (update x r a) ht

/-- Pull a factor depending on a fixed coordinate outside expectation. -/
theorem lop_expect_fixed_factor (P : ProductSpace) (ps : List Nat) (p : Nat)
    (f : Nat→Nat) (g : Assignment→Nat) (x : Assignment) (hp : p∉ps) :
    expect P ps (fun z=>f (z p)*g z) x=f (x p)*expect P ps g x := by
  induction ps generalizing x with
  | nil=>rfl
  | cons r rs ih=>
    have hne:p≠r := fun h=>hp (by simp [h])
    have htail:p∉rs := fun h=>hp (by simp [h])
    change nsum (fun y=>P.weight r y*expect P rs (fun z=>f (z p)*g z) (update x r y)) _ =
      f (x p)*nsum (fun y=>P.weight r y*expect P rs g (update x r y)) _
    rw [←nsum_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [ih (update x r y) htail]
    simp only [update,hne,if_false]
    ac_rfl

theorem lop_rect_mass_expect (P : ProductSpace) (q : Nat→Nat→Bool) (ps : List Nat) (x : Assignment)
    (hnd : ps.Nodup) : expect P ps (lopRectInd q ps) x=prod (lopAxisMass P q) ps := by
  induction ps generalizing x with
  | nil=>rfl
  | cons p ps ih=>
    have hn:=List.nodup_cons.mp hnd
    change nsum (fun y=>P.weight p y*expect P ps (fun z=>bInd (q p (z p))*lopRectInd q ps z) (update x p y)) _=_
    change _=lopAxisMass P q p*prod (lopAxisMass P q) ps
    unfold lopAxisMass
    rw [←nsum_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [lop_expect_fixed_factor P ps p (fun u=>bInd (q p u)) (lopRectInd q ps) (update x p y) hn.1,ih _ hn.2]
    simp [update,Nat.mul_assoc] <;> rfl

/-- Exact product conditional comparison. Pointwise substitution of a
query-inside value for a query-outside value cannot increase f. No
laminar assumption needed here; that property is proved separately. -/
theorem lop_rect_expect (P : ProductSpace) (q : Nat→Nat→Bool) (ps : List Nat) (f : Assignment→Nat)
    (x : Assignment) (hnd : ps.Nodup) (hm : ∀ p∈ps,∀ z a,q p (z p)=false→q p a=true→f (update z p a)≤f z) :
    expect P ps (fun z=>f z*lopRectInd q ps z) x*totalMass P ps≤
      expect P ps f x*prod (lopAxisMass P q) ps := by
  induction ps generalizing x with
  | nil=>simp [lopRectInd,prod,totalMass,expect]
  | cons p ps ih=>
    have hn:=List.nodup_cons.mp hnd
    let A : Nat→Nat := fun y=>expect P ps f (update x p y)
    let B : Nat→Nat := fun y=>expect P ps (fun z=>f z*lopRectInd q ps z) (update x p y)
    let T:=totalMass P ps
    let R:=prod (lopAxisMass P q) ps
    let C:=coordMass P p
    let Q:=lopAxisMass P q p
    let G:=fun y=>bInd (q p y)
    have hAB : ∀ y∈P.atoms p,B y*T≤A y*R := fun y _=>ih (update x p y) hn.2 (fun r hr=>hm r (by simp [hr]))
    have he : expect P (p::ps) (fun z=>f z*lopRectInd q (p::ps) z) x=
      nsum (fun y=>P.weight p y*B y*G y) (P.atoms p) := by
      change nsum (fun y=>P.weight p y*expect P ps (fun z=>f z*(bInd (q p (z p))*lopRectInd q ps z)) (update x p y)) _=_
      unfold nsum
      apply congrArg List.sum
      apply List.map_congr_left
      intro y _
      rw [show (fun z=>f z*(bInd (q p (z p))*lopRectInd q ps z))=(fun z=>bInd (q p (z p))*(f z*lopRectInd q ps z)) from funext (fun z=>by ac_rfl)]
      rw [lop_expect_fixed_factor P ps p (fun u=>bInd (q p u)) (fun z=>f z*lopRectInd q ps z) (update x p y) hn.1]
      change _=P.weight p y*B y*G y
      simp only [update,if_true]
      dsimp [B,G]
      ac_rfl
    have hsum : nsum (fun y=>P.weight p y*B y*G y) (P.atoms p)*T≤
      nsum (fun y=>P.weight p y*A y*G y) (P.atoms p)*R := by
      rw [←nsum_mul,←nsum_mul]
      apply nsum_mono
      intro y hy
      calc
        _=(B y*T)*(P.weight p y*G y) := by ac_rfl
        _≤(A y*R)*(P.weight p y*G y) := Nat.mul_le_mul_right _ (hAB y hy)
        _=_ := by ac_rfl
    have haxis:=lop_axis_average (P.atoms p) (P.weight p) A (q p)
      (fun y _ z _ hy hz=>lop_expect_update_le P ps p f q x y z hn.1 hy hz (hm p (by simp)))
    change nsum (fun y=>P.weight p y*A y*G y) (P.atoms p)*C≤nsum (fun y=>P.weight p y*A y) (P.atoms p)*Q at haxis
    rw [he]
    change _*(C*T)≤nsum (fun y=>P.weight p y*A y) _*(Q*R)
    calc
      _=(nsum (fun y=>P.weight p y*B y*G y) (P.atoms p)*T)*C := by ac_rfl
      _≤(nsum (fun y=>P.weight p y*A y*G y) (P.atoms p)*R)*C := Nat.mul_le_mul_right _ hsum
      _=(nsum (fun y=>P.weight p y*A y*G y) (P.atoms p)*C)*R := by ac_rfl
      _≤(nsum (fun y=>P.weight p y*A y) (P.atoms p)*Q)*R := Nat.mul_le_mul_right _ haxis
      _=_ := by ac_rfl

#print axioms lop_rect_expect
end EP273.CliqueLLL
