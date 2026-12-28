import OuterRectangleProduct273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem nsum_perm (f : Nat→Nat) (xs ys : List Nat) (h : List.Perm xs ys) :
    nsum f xs=nsum f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [nsum] at *; rw [ih]
  | swap x y xs => simp only [nsum,List.map_cons,List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem nsum_subset_le (f : Nat→Nat) (xs ys : List Nat) (hnd : xs.Nodup)
    (hsub : ∀ x∈xs,x∈ys) : nsum f xs≤nsum f ys := by
  induction xs generalizing ys with
  | nil => simp [nsum]
  | cons x xs ih =>
    have hx : x∈ys := hsub x (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have hh : ∀ y∈xs,y∈ys.erase x := by
      intro y hy
      have hne : y≠x := fun he=>hnd'.1 (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (by simp [hy]))
    have h := ih (ys.erase x) hnd'.2 hh
    rw [nsum_perm f ys (x::ys.erase x) (List.perm_cons_erase hx)]
    change f x+nsum f xs≤f x+nsum f (ys.erase x)
    omega

structure AdaptiveLiteral where
  L : LiteralEvents
  events : List Nat
  A : Nat→Adaptive
  dummy : Nat→Nat
  a0 : Nat→Nat
  atomN : Nat→Nat
  capNum : Nat→Nat→Nat
  capDen : Nat→Nat→Nat
  partnerWeight : Nat→Nat→Nat
  eventND : events.Nodup
  supportND : ∀ e,(L.support e).Nodup
  supportNE : ∀ e∈events,L.support e≠[]
  realCoords : ∀ p y,y∈L.realAtoms p→p∈L.space.coords
  atomNPos : ∀ p,0<atomN p
  coordMass_eq : ∀ p,coordMass L.space p=(A p).muDen
  real_eq : ∀ p,L.realAtoms p=(A p).atoms
  uniform : ∀ p y,y∈(A p).atoms→(A p).a y=a0 p
  weightReal : ∀ p y,y∈(A p).atoms→L.space.weight p y=(A p).muNum y
  weightDummy : ∀ p,L.space.weight p (dummy p)=(A p).dummy
  dummyMem : ∀ p,dummy p∈L.space.atoms p
  realOrDummy : ∀ p∈L.space.coords,∀ y∈L.space.atoms p,y∈L.realAtoms p ∨ y=dummy p
  capDenPos : ∀ e p,0<capDen e p
  axisCap : ∀ e∈events,∀ p∈L.support e,
    singleGateNum L e p*(A p).tNum*capDen e p≤
      coordMass L.space p*(A p).tDen*capNum e p
  partnerWeightCap : ∀ e∈events,∀ p∈L.support e,
    prod (capNum e) ((L.support e).erase p)*(A p).Z≤
      prod (capDen e) ((L.support e).erase p)*partnerWeight e p
  saturation_eq : ∀ p y,y∈(A p).atoms→
    (A p).z y=min (A p).Z
      (nsum (fun e=>if localGate L e p y then partnerWeight e p else 0)
         (clique L.support p events))

theorem adaptive_literal_budget (D : AdaptiveLiteral) (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ e∈F,e∈D.events) (p : Nat) :
    nsum (fun y=>min (D.A p).Z
      (nsum (fun e=>if localGate D.L e p y then D.partnerWeight e p else 0)
        (clique D.L.support p F))) (D.L.realAtoms p)*
      (D.a0 p*(D.A p).Z*D.atomN p)*(D.A p).tNum≤
      (D.A p).Z*D.atomN p*(D.A p).muDen*((D.A p).tNum-(D.A p).tDen) := by
  rw [D.real_eq p]
  apply adaptive_uniform_saturated_budget (D.A p) (D.a0 p) (D.atomN p) (D.uniform p)
  intro y hy
  rw [D.saturation_eq p y hy]
  have hle : nsum (fun e=>if localGate D.L e p y then D.partnerWeight e p else 0) (clique D.L.support p F)≤
      nsum (fun e=>if localGate D.L e p y then D.partnerWeight e p else 0) (clique D.L.support p D.events) := by
    apply nsum_subset_le
    · exact hnd.sublist List.filter_sublist
    · intro e he
      obtain ⟨heF,hep⟩ := (clique_mem _ _ _ _).mp he
      exact (clique_mem _ _ _ _).mpr ⟨hsub e heF,hep⟩
  omega

def adaptiveLiteralData (D : AdaptiveLiteral) : LiteralSatData where
  literal := D.L
  events := D.events
  atomN := D.atomN
  dNum := fun p=>D.a0 p*(D.A p).Z*D.atomN p
  dDen := fun p=>(D.A p).muDen
  tNum := fun p=>(D.A p).tNum
  tDen := fun p=>(D.A p).tDen
  partnerDen := fun p=>(D.A p).Z
  partnerWeight := D.partnerWeight
  supportND := D.supportND
  supportNE := D.supportNE
  realCoords := D.realCoords
  atomNPos := D.atomNPos
  coordMassPos := fun p=>by rw [D.coordMass_eq]; exact adaptive_muDen_pos _
  dDenPos := fun p=>adaptive_muDen_pos _
  tDenPos := fun p=>adaptive_h_pos _
  tDenLE := fun p=>by unfold Adaptive.tNum Adaptive.tDen Adaptive.muDen; omega
  partnerDenPos := fun p=>(D.A p).hZ
  uniformDensity := by
    intro p y hy
    have hyA : y∈(D.A p).atoms := by rwa [←D.real_eq p]
    rw [D.weightReal p y hyA,D.coordMass_eq p]
    exact Nat.le_of_eq (adaptive_uniform_density_exact _ _ _ _ (D.uniform p y hyA))
  partnerBudget := by
    intro e he p hp
    apply partnerBudget_from_rectangles D.L (fun r=>(D.A r).tNum) (fun r=>(D.A r).tDen)
      (D.capNum e) (D.capDen e) (D.partnerWeight e p) (D.A p).Z e p (D.supportND e)
      (fun r hr=>by rw [D.coordMass_eq]; exact adaptive_muDen_pos _)
      (fun r=>adaptive_h_pos _) (D.capDenPos e)
    · intro r hr
      exact D.axisCap e he r (List.mem_of_mem_erase hr)
    · exact D.partnerWeightCap e he p hp
  saturation := adaptive_literal_budget D

theorem adaptive_literal_ratio (D : AdaptiveLiteral) :
    0<Zmass D.L D.events ∧ ∀ p,
      Zmass D.L (remove D.L.support p D.events)*(D.A p).tDen≤
        Zmass D.L D.events*(D.A p).tNum :=
  literal_saturated_lll (adaptiveLiteralData D) D.events D.eventND (fun e he=>he)

theorem adaptive_literal_query (D : AdaptiveLiteral) (ps : List Nat) (q : Assignment→Nat)
    (hq : Depends q ps) :
    (mass D.L.space (fun x=>q x*bInd (avoidGate D.L D.events x))*
      totalMass D.L.space D.L.space.coords)*prod (fun p=>(D.A p).tDen) ps≤
    (mass D.L.space q*Zmass D.L D.events)*prod (fun p=>(D.A p).tNum) ps :=
  literal_query_cap (adaptiveLiteralData D) D.events ps q hq D.eventND (fun e he=>he)

#print axioms adaptive_literal_ratio
#print axioms adaptive_literal_query
end EP273.CliqueLLL

namespace EP273.CliqueLLL
set_option autoImplicit false

def adaptiveDummyJoint (D : AdaptiveLiteral) (p : Nat) : Nat :=
  mass D.L.space (fun x=>atomIndicator p (D.dummy p) x*bInd (avoidGate D.L D.events x))

theorem adaptive_dummy_loss_simple (P : Adaptive) :
    P.dummy*P.base=(P.base-P.good)*P.h := by
  unfold Adaptive.dummy
  by_cases hg : P.good≤P.base
  · rw [show P.h=P.base from Nat.max_eq_left hg]
  · rw [show P.h=P.good from Nat.max_eq_right (by omega),show P.base-P.good=0 by omega]
    simp

theorem adaptive_dummy_joint_bound (D : AdaptiveLiteral) (p : Nat)
    (hp : p∈D.L.space.coords) :
    adaptiveDummyJoint D p*(D.A p).base≤
      ((D.A p).base-(D.A p).good)*Zmass D.L D.events := by
  let P:=D.A p
  let Tot:=totalMass D.L.space D.L.space.coords
  let Z:=Zmass D.L D.events
  let J:=adaptiveDummyJoint D p
  have hq := adaptive_literal_query D [p] (atomIndicator p (D.dummy p)) (atom_depends _ _)
  simp only [prod,Nat.mul_one] at hq
  change (J*Tot)*P.tDen≤(mass D.L.space (atomIndicator p (D.dummy p))*Z)*P.tNum at hq
  have ha := atom_mass_ratio D.L.space p (D.dummy p) D.L.coordsND hp
    (D.L.atomsND p hp) (D.dummyMem p)
  rw [D.coordMass_eq p,D.weightDummy p] at ha
  change mass D.L.space (atomIndicator p (D.dummy p))*P.tNum=Tot*P.dummy at ha
  have hJ : J*P.h≤P.dummy*Z := by
    apply Nat.le_of_mul_le_mul_right _ D.L.massPos
    calc
      _ = (J*Tot)*P.tDen := by unfold Adaptive.tDen; dsimp [Tot]; ac_rfl
      _ ≤ (mass D.L.space (atomIndicator p (D.dummy p))*Z)*P.tNum := hq
      _ = (mass D.L.space (atomIndicator p (D.dummy p))*P.tNum)*Z := by ac_rfl
      _ = _ := by rw [ha]; dsimp [Tot]; ac_rfl
  change J*P.base≤(P.base-P.good)*Z
  apply Nat.le_of_mul_le_mul_right _ (adaptive_h_pos P)
  calc
    _ = (J*P.h)*P.base := by ac_rfl
    _ ≤ (P.dummy*Z)*P.base := Nat.mul_le_mul_right _ hJ
    _ = (P.dummy*P.base)*Z := by ac_rfl
    _ = _ := by rw [adaptive_dummy_loss_simple]; ac_rfl

theorem expect_mono_valid (P : ProductSpace) (ps : List Nat) (f g : Assignment→Nat)
    (x : Assignment) (hnd : ps.Nodup)
    (h : ∀ z, (∀ p∈ps,z p∈P.atoms p)→(∀ p∉ps,z p=x p)→f z≤g z) :
    expect P ps f x≤expect P ps g x := by
  induction ps generalizing x with
  | nil => exact h x (by simp) (fun p hp=>rfl)
  | cons p ps ih =>
    have hnd' := List.nodup_cons.mp hnd
    apply nsum_mono
    intro y hy
    apply Nat.mul_le_mul_left
    apply ih (update x p y) hnd'.2
    intro z hz hfix
    apply h z
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · have he := hfix q hnd'.1
        simp [update] at he
        rw [he]; exact hy
      · exact hz q hq
    · intro q hq
      have hne : q≠p := fun he=>hq (by simp [he])
      have hnot : q∉ps := fun he=>hq (by simp [he])
      rw [hfix q hnot]
      simp [update,hne]

theorem mass_mono_valid (P : ProductSpace) (f g : Assignment→Nat) (hnd : P.coords.Nodup)
    (h : ∀ z,(∀ p∈P.coords,z p∈P.atoms p)→f z≤g z) :
    mass P f≤mass P g := expect_mono_valid P P.coords f g zeroAssignment hnd (fun z hz _=>h z hz)

def adaptiveGoodGate (D : AdaptiveLiteral) (x : Assignment) : Bool :=
  avoidGate D.L D.events x && (D.L.space.coords.all (fun p=>(D.L.realAtoms p).contains (x p)))
def adaptiveGoodMass (D : AdaptiveLiteral) : Nat :=
  mass D.L.space (fun x=>bInd (adaptiveGoodGate D x))

theorem adaptive_dummy_union (D : AdaptiveLiteral) :
    Zmass D.L D.events≤adaptiveGoodMass D+nsum (adaptiveDummyJoint D) D.L.space.coords := by
  have hpoint : ∀ x,(∀ p∈D.L.space.coords,x p∈D.L.space.atoms p)→
      bInd (avoidGate D.L D.events x)≤bInd (adaptiveGoodGate D x)+
        nsum (fun p=>atomIndicator p (D.dummy p) x*bInd (avoidGate D.L D.events x)) D.L.space.coords := by
    intro x hx
    by_cases ha : avoidGate D.L D.events x=true
    · by_cases hg : adaptiveGoodGate D x=true
      · simp [bInd,ha,hg]
      · have hex : ∃ p∈D.L.space.coords,x p∉D.L.realAtoms p := by
          by_cases h : ∃ p∈D.L.space.coords,x p∉D.L.realAtoms p
          · exact h
          · exfalso
            apply hg
            unfold adaptiveGoodGate
            rw [ha,Bool.true_and]
            apply List.all_eq_true.mpr
            intro p hp
            apply List.contains_iff_mem.mpr
            by_cases hh : x p∈D.L.realAtoms p
            · exact hh
            · exact False.elim (h ⟨p,hp,hh⟩)
        obtain ⟨p,hp,hnot⟩ := hex
        have hreal := D.realOrDummy p hp (x p) (hx p hp)
        have hdum := hreal.resolve_left hnot
        have hn := nsum_term_le D.L.space.coords
          (fun p=>atomIndicator p (D.dummy p) x*bInd (avoidGate D.L D.events x)) p hp
        simp [atomIndicator,hdum,bInd,ha] at hn
        have hg0 : adaptiveGoodGate D x=false := by cases h:adaptiveGoodGate D x <;> simp_all
        simp [bInd,ha,hg0]
        simpa [atomIndicator] using hn
    · have ha0 : avoidGate D.L D.events x=false := by cases h:avoidGate D.L D.events x <;> simp_all
      simp [bInd,ha0]
  have hh := mass_mono_valid D.L.space _ _ D.L.coordsND hpoint
  unfold Zmass adaptiveGoodMass
  change _≤mass D.L.space (fun x=>bInd (adaptiveGoodGate D x)+
    (D.L.space.coords.map (fun p=>atomIndicator p (D.dummy p) x*bInd (avoidGate D.L D.events x))).sum) at hh
  unfold mass at hh ⊢
  rw [expect_add] at hh
  have hsum := mass_sum D.L.space D.L.space.coords (fun p x=>atomIndicator p (D.dummy p) x*bInd (avoidGate D.L D.events x))
  unfold mass at hsum
  rw [hsum] at hh
  exact hh

/-- Exact adaptive survival guarantee. Loss weights are any common
denominator upper rounding of the per-coordinate deficit (1−g_p)_+;
the inequality is strict enough to produce a real assignment. -/
theorem adaptive_survival (D : AdaptiveLiteral) (K : Nat) (loss : Nat→Nat)
    (hK : 0<K)
    (hloss : ∀ p∈D.L.space.coords,((D.A p).base-(D.A p).good)*K≤
      loss p*(D.A p).base)
    (hbudget : nsum loss D.L.space.coords<K) :
    0<adaptiveGoodMass D ∧ ∃ x,adaptiveGoodGate D x=true := by
  have hZ := (adaptive_literal_ratio D).1
  have hDummy : ∀ p∈D.L.space.coords,adaptiveDummyJoint D p*K≤Zmass D.L D.events*loss p := by
    intro p hp
    have hh := adaptive_dummy_joint_bound D p hp
    apply Nat.le_of_mul_le_mul_right _ (adaptive_base_pos (D.A p))
    calc
      _ = (adaptiveDummyJoint D p*(D.A p).base)*K := by ac_rfl
      _ ≤ (((D.A p).base-(D.A p).good)*Zmass D.L D.events)*K := Nat.mul_le_mul_right _ hh
      _ = (((D.A p).base-(D.A p).good)*K)*Zmass D.L D.events := by ac_rfl
      _ ≤ (loss p*(D.A p).base)*Zmass D.L D.events := Nat.mul_le_mul_right _ (hloss p hp)
      _ = _ := by ac_rfl
  have hgood := dummy_union_survival K (Zmass D.L D.events) (adaptiveGoodMass D)
    D.L.space.coords (adaptiveDummyJoint D) loss (adaptive_dummy_union D) hDummy
  have hp : 0<Zmass D.L D.events*(K-nsum loss D.L.space.coords) := Nat.mul_pos hZ (by omega)
  have hg : 0<adaptiveGoodMass D := by
    by_cases he : adaptiveGoodMass D=0
    · rw [he,Nat.zero_mul] at hgood; omega
    · omega
  refine ⟨hg,?_⟩
  by_cases h : ∃ x,adaptiveGoodGate D x=true
  · exact h
  · exfalso
    have he : adaptiveGoodMass D=0 := by
      unfold adaptiveGoodMass mass
      have hfn : (fun x=>bInd (adaptiveGoodGate D x))=(fun _=>0) := by
        funext x
        cases hx : adaptiveGoodGate D x
        · rfl
        · exact False.elim (h ⟨x,hx⟩)
      rw [hfn,expect_const,Nat.mul_zero]
    omega

#print axioms adaptive_dummy_joint_bound
#print axioms adaptive_survival
end EP273.CliqueLLL
