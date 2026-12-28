import OuterWeightedAdaptive273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem nsum_filter_eq (f : Nat→Bool) (a : Nat→Nat) (xs : List Nat) :
    nsum a (xs.filter f)=nsum (fun y=>if f y then a y else 0) xs := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>
    cases h:f y <;> simp [nsum,h] at * <;> omega

def realPrice (A : Adaptive) (g : Nat→Bool) : Nat :=
  nsum (fun y=>A.a y*bInd (g y)) A.atoms

theorem weighted_single_cap (D : weighted_AdaptiveLiteral) (p : Nat)
    (hp : p∈D.L.space.coords) (g : Nat→Bool) :
    nsum (fun y=>D.L.space.weight p y*bInd ((D.L.realAtoms p).contains y && g y)) (D.L.space.atoms p)*
      (D.A p).tNum*(D.A p).C≤
    coordMass D.L.space p*(D.A p).tDen*realPrice (D.A p) g := by
  let A:=D.A p
  let f : Nat→Bool := fun y=>(D.L.realAtoms p).contains y && g y
  have hsum : nsum (fun y=>D.L.space.weight p y*bInd (f y)) (D.L.space.atoms p)≤
      nsum (fun y=>A.muNum y*bInd (g y)) A.atoms := by
    have he : (fun y=>D.L.space.weight p y*bInd (f y))=(fun y=>if f y then D.L.space.weight p y else 0) := by
      funext y; cases f y <;> simp [bInd]
    have he2 : (fun y=>A.muNum y*bInd (g y))=(fun y=>if g y then A.muNum y else 0) := by
      funext y; cases g y <;> simp [bInd]
    rw [he,he2,←nsum_filter_eq,←nsum_filter_eq]
    have hsub : ∀ y∈(D.L.space.atoms p).filter f,y∈A.atoms.filter g := by
      intro y hy
      have hh := (List.mem_filter.mp hy).2
      have hf : (D.L.realAtoms p).contains y=true ∧ g y=true := by simpa [f,Bool.and_eq_true] using hh
      exact List.mem_filter.mpr ⟨by change y∈(D.A p).atoms; rw [←D.real_eq p]; exact List.contains_iff_mem.mp hf.1,hf.2⟩
    have hw : nsum (D.L.space.weight p) ((D.L.space.atoms p).filter f)=
        nsum A.muNum ((D.L.space.atoms p).filter f) := by
      unfold nsum
      apply congrArg List.sum
      apply List.map_congr_left
      intro y hy
      exact D.weightReal p y (List.mem_filter.mp (hsub y hy)).1
    rw [hw]
    exact nsum_subset_le _ _ _ ((D.L.atomsND p hp).sublist List.filter_sublist) hsub
  have hb := nsum_mono (fun y=>A.muNum y*A.tNum*A.C*bInd (g y))
      (fun y=>A.a y*A.muDen*A.tDen*bInd (g y)) A.atoms
      (fun y _=>Nat.mul_le_mul_right _ (adaptive_final_atom_cap A y))
  have he1 : (fun y=>A.muNum y*A.tNum*A.C*bInd (g y))=
      (fun y=>(A.muNum y*bInd (g y))*(A.tNum*A.C)) := by funext y; ac_rfl
  have he2 : (fun y=>A.a y*A.muDen*A.tDen*bInd (g y))=
      (fun y=>(A.a y*bInd (g y))*(A.muDen*A.tDen)) := by funext y; ac_rfl
  rw [he1,he2,nsum_mul,nsum_mul] at hb
  rw [D.coordMass_eq p]
  change nsum (fun y=>D.L.space.weight p y*bInd (f y)) _*A.tNum*A.C≤A.muDen*A.tDen*realPrice A g
  calc
    _≤nsum (fun y=>A.muNum y*bInd (g y)) A.atoms*A.tNum*A.C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsum)
    _=nsum (fun y=>A.muNum y*bInd (g y)) A.atoms*(A.tNum*A.C) := by ac_rfl
    _≤nsum (fun y=>A.a y*bInd (g y)) A.atoms*(A.muDen*A.tDen) := hb
    _=_ := by unfold realPrice; ac_rfl

def weightedQuery (D : weighted_AdaptiveLiteral) (ps : List Nat)
    (hps : ∀ p∈ps,p∈D.L.space.coords) (g : Nat→Nat→Bool) : LiteralEvents :=
  { D.L with support:=fun _=>ps, cyl:=fun _=>g, supportCoords:=fun _=>hps }

theorem weighted_arbitrary_rectangle (D : weighted_AdaptiveLiteral)
    (ps : List Nat) (hnd : ps.Nodup) (hps : ∀ p∈ps,p∈D.L.space.coords)
    (g : Nat→Nat→Bool) :
    mass D.L.space (fun x=>bInd (gateOver (weightedQuery D ps hps g) 0 ps x)*bInd (weighted_adaptiveGoodGate D x))*
      prod (fun p=>(D.A p).C) ps≤
    Zmass D.L D.events*prod (fun p=>realPrice (D.A p) (g p)) ps := by
  let Q:=weightedQuery D ps hps g
  let q : Assignment→Nat := fun x=>bInd (gateOver Q 0 ps x)
  let J:=mass D.L.space (fun x=>q x*bInd (avoidGate D.L D.events x))
  let Z:=Zmass D.L D.events
  let Tot:=totalMass D.L.space D.L.space.coords
  let C:=prod (fun p=>(D.A p).C) ps
  let T:=prod (fun p=>(D.A p).tNum) ps
  let U:=prod (fun p=>(D.A p).tDen) ps
  let B:=prod (coordMass D.L.space) ps
  let S:=prod (singleGateNum Q 0) ps
  let R:=prod (fun p=>realPrice (D.A p) (g p)) ps
  have hquery := weighted_adaptive_literal_query D ps q (gateOver_depends Q 0 ps)
  change (J*Tot)*U≤(mass D.L.space q*Z)*T at hquery
  have hprod:=gate_mass_product Q 0 ps hnd (by exact hps)
  change mass D.L.space q*B=Tot*S at hprod
  have hcaps := prod_mono (fun p=>singleGateNum Q 0 p*(D.A p).tNum*(D.A p).C)
    (fun p=>coordMass D.L.space p*(D.A p).tDen*realPrice (D.A p) (g p)) ps
    (fun p hp=>weighted_single_cap D p (hps p hp) (g p))
  simp only [prod_mul] at hcaps
  change S*T*C≤B*U*R at hcaps
  have hBU : 0<Tot*U*B := Nat.mul_pos (Nat.mul_pos D.L.massPos
    (prod_pos _ _ (fun p _=>adaptive_h_pos (D.A p))))
    (prod_pos _ _ (fun p _=>by rw [D.coordMass_eq p]; exact adaptive_muDen_pos _))
  have hJC : J*C≤Z*R := by
    apply Nat.le_of_mul_le_mul_right _ hBU
    calc
      _=((J*Tot)*U)*B*C := by ac_rfl
      _≤((mass D.L.space q*Z)*T)*B*C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hquery)
      _=(mass D.L.space q*B)*Z*T*C := by ac_rfl
      _=(Tot*S)*Z*T*C := by rw [hprod]
      _=(Tot*Z)*(S*T*C) := by ac_rfl
      _≤(Tot*Z)*(B*U*R) := Nat.mul_le_mul_left _ hcaps
      _=_ := by ac_rfl
  apply Nat.le_trans _ hJC
  apply Nat.mul_le_mul_right
  apply mass_mono
  intro x
  change q x*bInd (weighted_adaptiveGoodGate D x)≤q x*bInd (avoidGate D.L D.events x)
  apply Nat.mul_le_mul_left
  unfold weighted_adaptiveGoodGate
  cases avoidGate D.L D.events x <;> cases (D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p))) <;> decide

#print axioms weighted_single_cap
#print axioms weighted_arbitrary_rectangle
end EP273.CliqueLLL
