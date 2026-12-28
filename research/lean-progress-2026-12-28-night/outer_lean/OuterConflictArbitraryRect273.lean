import OuterConflictLiteralModel273
import OuterAdaptiveLiteral273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Product expectation for arbitrary nonnegative coordinate functions. -/
theorem lop_product_expect (P : ProductSpace) (ps : List Nat) (f : Nat→Nat→Nat) (x : Assignment)
    (hnd : ps.Nodup) : expect P ps (fun z=>prod (fun p=>f p (z p)) ps) x=
      prod (fun p=>nsum (fun y=>P.weight p y*f p y) (P.atoms p)) ps := by
  induction ps generalizing x with
  | nil=>rfl
  | cons p ps ih=>
    have hn:=List.nodup_cons.mp hnd
    change nsum (fun y=>P.weight p y*expect P ps (fun z=>f p (z p)*prod (fun r=>f r (z r)) ps) (update x p y)) _=_
    change _=nsum (fun y=>P.weight p y*f p y) (P.atoms p)*prod (fun r=>nsum (fun y=>P.weight r y*f r y) (P.atoms r)) ps
    rw [←nsum_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [lop_expect_fixed_factor P ps p (f p) (fun z=>prod (fun r=>f r (z r)) ps) (update x p y) hn.1,ih _ hn.2]
    simp [update,Nat.mul_assoc]

/-- Finite Fubini for two Cartesian sums (no restrictions on integrand). -/
theorem lop_fubini (P W : ProductSpace) (ps : List Nat) (x : Assignment) (H : Assignment→Assignment→Nat) :
    expect W ps (fun r=>mass P (fun z=>H r z)) x=mass P (fun z=>expect W ps (fun r=>H r z) x) := by
  induction ps generalizing x with
  | nil=>rfl
  | cons p ps ih=>
    change nsum (fun y=>W.weight p y*expect W ps (fun r=>mass P (fun z=>H r z)) (update x p y)) _ =
      mass P (fun z=>nsum (fun y=>W.weight p y*expect W ps (fun r=>H r z) (update x p y)) (W.atoms p))
    rw [show (fun z=>nsum (fun y=>W.weight p y*expect W ps (fun r=>H r z) (update x p y)) (W.atoms p))=
      (fun z=>((W.atoms p).map (fun y=>W.weight p y*expect W ps (fun r=>H r z) (update x p y))).sum) from rfl,mass_sum]
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    rw [ih (update x p y)]
    have hh:=expect_mul_constant P P.coords (fun z=>expect W ps (fun r=>H r z) (update x p y)) (W.weight p y) zeroAssignment
    simpa [mass,Nat.mul_comm] using hh.symm

def rectChoiceSpace (L : LiteralEvents) (S : List Nat) (g : Nat→Nat→Bool) : ProductSpace where
  coords:=S
  atoms:=fun p=>(L.space.atoms p).filter (g p)
  weight:=fun _ _=>1

def atomQuery (r : Assignment) (p y : Nat) : Bool := decide (y=r p)

theorem atomQuery_laminar (L : LiteralEvents) (r : Assignment) (e p : Nat) :
    LaminarSets (atomQuery r p) (localGate L e p) := by
  cases h:localGate L e p (r p)
  · right; right
    intro y hy
    have he:y=r p := by simpa [atomQuery] using hy
    simpa [he] using h
  · left
    intro y hy
    have he:y=r p := by simpa [atomQuery] using hy
    simpa [he] using h

theorem lop_filter_sum (xs : List Nat) (g : Nat→Bool) (w : Nat→Nat) :
    nsum w (xs.filter g)=nsum (fun y=>w y*bInd (g y)) xs := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>cases h:g y <;> simp [nsum,h,bInd] at * <;> omega

theorem atom_choice_count (D : ConflictEventPrices) (S : List Nat) (g : Nat→Nat→Bool) (x : Assignment)
    (p : Nat) (hp : p∈D.L.space.coords) (hx : x p∈D.L.space.atoms p) :
    nsum (fun y=>(rectChoiceSpace D.L S g).weight p y*bInd (decide (x p=y))) ((rectChoiceSpace D.L S g).atoms p)=bInd (g p (x p)) := by
  change nsum (fun y=>1*bInd (decide (x p=y))) ((D.L.space.atoms p).filter (g p)) = _
  by_cases h:g p (x p)=true
  · have hh:x p∈(D.L.space.atoms p).filter (g p) := List.mem_filter.mpr ⟨hx,h⟩
    have he : (fun y=>1*bInd (decide (x p=y)))=(fun y=>if y=x p then 1 else 0) := by
      funext y; by_cases h:y=x p <;> simp [h,bInd,eq_comm]
    rw [he,nsum_single _ _ (fun _=>1) ((D.L.atomsND p hp).sublist List.filter_sublist)]
    simp [hh,h,bInd]
  · have hh:x p∉(D.L.space.atoms p).filter (g p) := fun he=>h (List.mem_filter.mp he).2
    have he : nsum (fun y=>1*bInd (decide (x p=y))) ((D.L.space.atoms p).filter (g p))=nsum (fun _=>0) ((D.L.space.atoms p).filter (g p)) := by
      unfold nsum
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      have hn:x p≠y := by intro h; exact hh (h.symm ▸ hy)
      simp [bInd,hn]
    rw [he]
    have hz : ∀ xs : List Nat,nsum (fun _=>0) xs=0 := by
      intro xs; induction xs with | nil=>rfl | cons a xs ih=>change 0+nsum (fun _=>0) xs=0; rw [ih]
    rw [hz]
    simp [bInd,h]

/-- Every real rectangle, including arbitrary nonlaminar unions, obeys
the original input product cap under the lopsided conditioned measure.
Proved by exact sum of singleton rectangles, no independence of the
conditioned law. -/
theorem literal_conflict_arbitrary_cap (D : ConflictEventPrices) (S : List Nat) (g : Nat→Nat→Bool)
    (hS : S.Nodup) (hSsub : ∀ p∈S,p∈D.L.space.coords)
    (hreal : ∀ p∈S,∀ y,g p y=true→y∈D.L.realAtoms p) :
    mass D.L.space (fun x=>lopRectInd (lopQueryGate S g) D.L.space.coords x*bInd (avoidGate D.L D.events x))*prod D.fDen S≤
      Zmass D.L D.events*prod (conflictAxisNum D.L D.fNum g) S := by
  let W:=rectChoiceSpace D.L S g
  let H : Assignment→Assignment→Nat := fun r x=>lopRectInd (lopQueryGate S (atomQuery r)) D.L.space.coords x*bInd (avoidGate D.L D.events x)
  let C:=prod D.fDen S
  let Z:=Zmass D.L D.events
  have hcap : ∀ r,(∀ p∈S,r p∈W.atoms p)→mass D.L.space (H r)*C≤Z*prod (fun p=>D.fNum p (r p)) S := by
    intro r hr
    have hreal' : ∀ p∈S,∀ y,atomQuery r p y=true→y∈D.L.realAtoms p := by
      intro p hp y hy
      have he:y=r p := by simpa [atomQuery] using hy
      rw [he]
      exact hreal p hp _ (List.mem_filter.mp (hr p hp)).2
    have h:=literal_conflict_conditional_cap D S (atomQuery r) hS hSsub hreal' (fun e p _ _=>atomQuery_laminar D.L r e p)
    have he : ∀ p∈S,conflictAxisNum D.L D.fNum (atomQuery r) p=D.fNum p (r p) := by
      intro p hp
      have hy : r p∈D.L.space.atoms p := (List.mem_filter.mp (hr p hp)).1
      unfold conflictAxisNum
      have hf : (fun y=>D.fNum p y*bInd (atomQuery r p y))=(fun y=>if y=r p then D.fNum p y else 0) := by
        funext y; by_cases h:y=r p <;> simp [h,bInd,atomQuery]
      rw [hf,nsum_single _ _ _ (D.L.atomsND p (hSsub p hp))]
      simp [hy]
    have he' : prod (conflictAxisNum D.L D.fNum (atomQuery r)) S=prod (fun p=>D.fNum p (r p)) S :=
      Nat.le_antisymm (prod_mono _ _ _ (fun p hp=>Nat.le_of_eq (he p hp)))
        (prod_mono _ _ _ (fun p hp=>Nat.le_of_eq (he p hp).symm))
    rw [he'] at h
    exact h
  have hsum := mass_mono_valid W (fun r=>mass D.L.space (H r)*C) (fun r=>Z*prod (fun p=>D.fNum p (r p)) S) hS hcap
  have hscale : mass W (fun r=>mass D.L.space (H r)*C)=mass W (fun r=>mass D.L.space (H r))*C := expect_mul_constant W W.coords _ _ zeroAssignment
  rw [hscale] at hsum
  have hscale2 : mass W (fun r=>Z*prod (fun p=>D.fNum p (r p)) S)=Z*mass W (fun r=>prod (fun p=>D.fNum p (r p)) S) := by
    simpa [mass,Nat.mul_comm] using expect_mul_constant W W.coords (fun r=>prod (fun p=>D.fNum p (r p)) S) Z zeroAssignment
  rw [hscale2] at hsum
  have hright : mass W (fun r=>prod (fun p=>D.fNum p (r p)) S)=prod (conflictAxisNum D.L D.fNum g) S := by
    unfold mass
    change expect W S (fun r=>prod (fun p=>D.fNum p (r p)) S) zeroAssignment=_
    rw [lop_product_expect W S D.fNum zeroAssignment hS]
    apply Nat.le_antisymm <;> apply prod_mono _ _ _ <;> intro p hp
    all_goals simp [W,rectChoiceSpace,conflictAxisNum,lop_filter_sum]
  rw [hright] at hsum
  have hleft : mass W (fun r=>mass D.L.space (H r))=
    mass D.L.space (fun x=>lopRectInd (lopQueryGate S g) D.L.space.coords x*bInd (avoidGate D.L D.events x)) := by
    unfold mass at ⊢
    -- First commute outer choice sum with the actual finite measure.
    change expect W S (fun r=>mass D.L.space (H r)) zeroAssignment=_
    rw [lop_fubini D.L.space W S zeroAssignment H]
    change mass D.L.space _=mass D.L.space _
    have hv : ∀ x,(∀ p∈D.L.space.coords,x p∈D.L.space.atoms p)→
      expect W S (fun r=>H r x) zeroAssignment=
        lopRectInd (lopQueryGate S g) D.L.space.coords x*bInd (avoidGate D.L D.events x) := by
      intro x hx
      have he : (fun r=>H r x)=(fun r=>prod (fun p=>bInd (decide (x p=r p))) S*bInd (avoidGate D.L D.events x)) := by
        funext r
        unfold H
        rw [lop_query_support_eq D.L S (atomQuery r) x hSsub]
        rw [←lopRectInd_bool (atomQuery r) S x]
        rfl
      rw [he,expect_mul_constant W S _ _ zeroAssignment,lop_product_expect W S (fun p y=>bInd (decide (x p=y))) zeroAssignment hS]
      have ht : prod (fun p=>nsum (fun y=>W.weight p y*bInd (decide (x p=y))) (W.atoms p)) S=prod (fun p=>bInd (g p (x p))) S :=
        Nat.le_antisymm (prod_mono _ _ _ (fun p hp=>Nat.le_of_eq (atom_choice_count D S g x p (hSsub p hp) (hx p (hSsub p hp)))))
          (prod_mono _ _ _ (fun p hp=>Nat.le_of_eq (atom_choice_count D S g x p (hSsub p hp) (hx p (hSsub p hp))).symm))
      rw [ht,lop_query_support_eq D.L S g x hSsub]
      rw [←lopRectInd_bool g S x]
      rfl
    exact Nat.le_antisymm (mass_mono_valid _ _ _ D.L.coordsND (fun x hx=>Nat.le_of_eq (hv x hx)))
      (mass_mono_valid _ _ _ D.L.coordsND (fun x hx=>Nat.le_of_eq (hv x hx).symm))
  rw [hleft] at hsum
  exact hsum

#print axioms lop_fubini
#print axioms literal_conflict_arbitrary_cap
end EP273.CliqueLLL
