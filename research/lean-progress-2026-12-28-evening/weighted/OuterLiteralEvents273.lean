import OuterFiniteProduct273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

def bInd (b : Bool) : Nat := if b then 1 else 0

structure LiteralEvents where
  space : ProductSpace
  support : Nat→List Nat
  realAtoms : Nat→List Nat
  cyl : Nat→Nat→Nat→Bool
  coordsND : space.coords.Nodup
  atomsND : ∀ p∈space.coords,(space.atoms p).Nodup
  supportCoords : ∀ e p,p∈support e→p∈space.coords
  realSubset : ∀ p y,y∈realAtoms p→y∈space.atoms p
  massPos : 0<totalMass space space.coords

def localGate (L : LiteralEvents) (e p y : Nat) : Bool :=
  (L.realAtoms p).contains y && L.cyl e p y

def gateOver (L : LiteralEvents) (e : Nat) (ps : List Nat) (x : Assignment) : Bool :=
  ps.all (fun p=>localGate L e p (x p))

def eventGate (L : LiteralEvents) (e : Nat) (x : Assignment) : Bool :=
  gateOver L e (L.support e) x
def partnerGate (L : LiteralEvents) (e p : Nat) (x : Assignment) : Bool :=
  gateOver L e ((L.support e).erase p) x

def avoidGate (L : LiteralEvents) (F : List Nat) (x : Assignment) : Bool :=
  F.all (fun e=> !eventGate L e x)

def allSupport (L : LiteralEvents) (F : List Nat) : List Nat := F.flatMap L.support

def Zmass (L : LiteralEvents) (F : List Nat) : Nat :=
  mass L.space (fun x=>bInd (avoidGate L F x))
def literalEventMass (L : LiteralEvents) (e : Nat) : Nat :=
  mass L.space (fun x=>bInd (eventGate L e x))
def literalJoint (L : LiteralEvents) (e : Nat) (F : List Nat) : Nat :=
  mass L.space (fun x=>bInd (eventGate L e x)*bInd (avoidGate L F x))
def literalPartnerMass (L : LiteralEvents) (e p : Nat) : Nat :=
  mass L.space (fun x=>bInd (partnerGate L e p x))
def literalPartnerJoint (L : LiteralEvents) (e p : Nat) (F : List Nat) : Nat :=
  mass L.space (fun x=>bInd (partnerGate L e p x)*bInd (avoidGate L F x))

def someIncidentGate (L : LiteralEvents) (p : Nat) (F : List Nat) (x : Assignment) : Bool :=
  (clique L.support p F).any (fun e=>eventGate L e x)

def literalBad (L : LiteralEvents) (p : Nat) (F : List Nat) (y : Nat) : Nat :=
  mass L.space (fun x=>atomIndicator p y x*
    bInd (avoidGate L (remove L.support p F) x)*bInd (someIncidentGate L p F x))

theorem gateOver_congr (L : LiteralEvents) (e : Nat) (ps : List Nat)
    (x y : Assignment) (h : ∀ p∈ps,x p=y p) :
    gateOver L e ps x=gateOver L e ps y := by
  apply Bool.eq_iff_iff.mpr
  simp only [gateOver,List.all_eq_true]
  constructor
  · intro hg p hp
    rw [←h p hp]; exact hg p hp
  · intro hg p hp
    rw [h p hp]; exact hg p hp

theorem event_depends (L : LiteralEvents) (e : Nat) :
    Depends (fun x=>bInd (eventGate L e x)) (L.support e) := by
  intro x y h
  change bInd (gateOver L e (L.support e) x)=bInd (gateOver L e (L.support e) y)
  rw [gateOver_congr _ _ _ _ _ h]

theorem partner_depends (L : LiteralEvents) (e p : Nat) :
    Depends (fun x=>bInd (partnerGate L e p x)) ((L.support e).erase p) := by
  intro x y h
  change bInd (gateOver L e ((L.support e).erase p) x)=bInd (gateOver L e ((L.support e).erase p) y)
  rw [gateOver_congr _ _ _ _ _ h]

theorem avoid_depends (L : LiteralEvents) (F : List Nat) :
    Depends (fun x=>bInd (avoidGate L F x)) (allSupport L F) := by
  intro x y h
  have he : avoidGate L F x=avoidGate L F y := by
    apply Bool.eq_iff_iff.mpr
    simp only [avoidGate,List.all_eq_true]
    constructor
    · intro ho e he
      have hxy : eventGate L e x=eventGate L e y := by
        apply gateOver_congr
        intro p hp
        exact h p (List.mem_flatMap.mpr ⟨e,he,hp⟩)
      rw [←hxy]; exact ho e he
    · intro ho e he
      have hxy : eventGate L e x=eventGate L e y := by
        apply gateOver_congr
        intro p hp
        exact h p (List.mem_flatMap.mpr ⟨e,he,hp⟩)
      rw [hxy]; exact ho e he
  change bInd (avoidGate L F x)=bInd (avoidGate L F y)
  rw [he]

theorem depends_mul (f g : Assignment→Nat) (U W : List Nat)
    (hf : Depends f U) (hg : Depends g W) :
    Depends (fun x=>f x*g x) (U++W) := by
  intro x y h
  change f x*g x=f y*g y
  rw [hf x y (fun p hp=>h p (List.mem_append.mpr (Or.inl hp))),
      hg x y (fun p hp=>h p (List.mem_append.mpr (Or.inr hp)))]

theorem avoid_subset (L : LiteralEvents) (F T : List Nat) (x : Assignment)
    (h : ∀ e∈T,e∈F) :
    bInd (avoidGate L F x)≤bInd (avoidGate L T x) := by
  by_cases hF : avoidGate L F x=true
  · have hT : avoidGate L T x=true := by
      apply List.all_eq_true.mpr
      intro e he
      exact List.all_eq_true.mp hF e (h e he)
    simp [bInd,hF,hT]
  · cases he : avoidGate L F x <;> simp_all [bInd]

theorem support_disjoint_removed (L : LiteralEvents) (S F : List Nat) :
    ∀ p∈S,p∉allSupport L (removeMany L.support S F) := by
  intro p hp hm
  obtain ⟨e,he,hpe⟩ := List.mem_flatMap.mp hm
  exact ((removeMany_mem L.support S F e).mp he).2 p hp hpe

theorem literal_joint_independent_bound (L : LiteralEvents) (e : Nat) (F : List Nat) :
    literalJoint L e F*totalMass L.space L.space.coords≤
      literalEventMass L e*Zmass L (removeMany L.support (L.support e) F) := by
  let T:=removeMany L.support (L.support e) F
  have hsub : ∀ e∈T,e∈F := fun e he=>(removeMany_sublist L.support _ _).subset he
  have hmono : literalJoint L e F≤literalJoint L e T := by
    apply mass_mono
    intro x
    exact Nat.mul_le_mul_left _ (avoid_subset L F T x hsub)
  have hprod := mass_disjoint_product L.space (L.support e) (allSupport L T)
    (fun x=>bInd (eventGate L e x)) (fun x=>bInd (avoidGate L T x))
    (event_depends L e) (avoid_depends L T) (support_disjoint_removed L _ _)
  change literalJoint L e T*totalMass L.space L.space.coords=literalEventMass L e*Zmass L T at hprod
  rw [←hprod]
  exact Nat.mul_le_mul_right _ hmono

theorem literal_partner_independent_bound (L : LiteralEvents) (e p : Nat) (F : List Nat) :
    literalPartnerJoint L e p F*totalMass L.space L.space.coords≤
      literalPartnerMass L e p*Zmass L (removeMany L.support ((L.support e).erase p) F) := by
  let S:=(L.support e).erase p
  let T:=removeMany L.support S F
  have hsub : ∀ e∈T,e∈F := fun e he=>(removeMany_sublist L.support _ _).subset he
  have hmono : literalPartnerJoint L e p F≤literalPartnerJoint L e p T := by
    apply mass_mono
    intro x
    exact Nat.mul_le_mul_left _ (avoid_subset L F T x hsub)
  have hprod := mass_disjoint_product L.space S (allSupport L T)
    (fun x=>bInd (partnerGate L e p x)) (fun x=>bInd (avoidGate L T x))
    (partner_depends L e p) (avoid_depends L T) (support_disjoint_removed L _ _)
  change literalPartnerJoint L e p T*totalMass L.space L.space.coords=literalPartnerMass L e p*Zmass L T at hprod
  rw [←hprod]
  exact Nat.mul_le_mul_right _ hmono

theorem avoid_removed_no_p (L : LiteralEvents) (p : Nat) (F : List Nat) :
    p∉allSupport L (remove L.support p F) := by
  intro h
  obtain ⟨e,he,hpe⟩ := List.mem_flatMap.mp h
  exact ((remove_mem L.support p F e).mp he).2 hpe

/-- Product atom/other-coordinate factorization, with the exact local
coordinate denominator rather than the full product denominator. -/
theorem mass_atom_independent (L : LiteralEvents) (p y : Nat) (f : Assignment→Nat)
    (S : List Nat) (hf : Depends f S) (hpS : p∉S)
    (hp : p∈L.space.coords) (hy : y∈L.space.atoms p) :
    mass L.space (fun x=>atomIndicator p y x*f x)*coordMass L.space p=
      L.space.weight p y*mass L.space f := by
  have h1 := mass_disjoint_product L.space [p] S (atomIndicator p y) f
    (atom_depends p y) hf (fun r hr=>by
      have he : r=p := by simpa using hr
      simpa [he] using hpS)
  have h2 := atom_mass_ratio L.space p y L.coordsND hp (L.atomsND p hp) hy
  apply Nat.eq_of_mul_eq_mul_right L.massPos
  calc
    _ = (mass L.space (fun x=>atomIndicator p y x*f x)*totalMass L.space L.space.coords)*coordMass L.space p := by ac_rfl
    _ = (mass L.space (atomIndicator p y)*mass L.space f)*coordMass L.space p := by rw [h1]
    _ = (mass L.space (atomIndicator p y)*coordMass L.space p)*mass L.space f := by ac_rfl
    _ = _ := by rw [h2]; ac_rfl

theorem literal_atom_whole (L : LiteralEvents) (p : Nat) (F : List Nat) (y : Nat)
    (hp : p∈L.space.coords) (hy : y∈L.realAtoms p) :
    literalBad L p F y*coordMass L.space p≤
      L.space.weight p y*Zmass L (remove L.support p F) := by
  let T:=remove L.support p F
  have hmono : literalBad L p F y≤mass L.space (fun x=>atomIndicator p y x*bInd (avoidGate L T x)) := by
    apply mass_mono
    intro x
    have hh : bInd (someIncidentGate L p F x)≤1 := by cases someIncidentGate L p F x <;> simp [bInd]
    change _*bInd (someIncidentGate L p F x)≤_
    simpa using Nat.mul_le_mul_left (atomIndicator p y x*bInd (avoidGate L T x)) hh
  have hprod := mass_atom_independent L p y (fun x=>bInd (avoidGate L T x))
    (allSupport L T) (avoid_depends L T) (avoid_removed_no_p L p F) hp (L.realSubset p y hy)
  change mass L.space (fun x=>atomIndicator p y x*bInd (avoidGate L T x))*coordMass L.space p=
    L.space.weight p y*Zmass L T at hprod
  change literalBad L p F y*coordMass L.space p≤L.space.weight p y*Zmass L T
  rw [←hprod]
  exact Nat.mul_le_mul_right _ hmono

theorem nsum_term_le (xs : List Nat) (f : Nat→Nat) (q : Nat) (hq : q∈xs) :
    f q≤nsum f xs := by
  induction xs with
  | nil => simp at hq
  | cons x xs ih =>
    change f q≤f x+nsum f xs
    rcases List.mem_cons.mp hq with rfl|hq
    · omega
    · have h := ih hq; omega

theorem gate_partner_true (L : LiteralEvents) (e p : Nat) (x : Assignment)
    (he : eventGate L e x=true) : partnerGate L e p x=true := by
  apply List.all_eq_true.mpr
  intro q hq
  exact List.all_eq_true.mp he q (List.mem_of_mem_erase hq)

theorem literal_outer_union (L : LiteralEvents) (p : Nat) (F : List Nat) :
    Zmass L (remove L.support p F)≤Zmass L F+nsum (literalBad L p F) (L.realAtoms p) := by
  let T:=remove L.support p F
  have hpoint : ∀ x,bInd (avoidGate L T x)≤bInd (avoidGate L F x)+
      nsum (fun y=>atomIndicator p y x*bInd (avoidGate L T x)*bInd (someIncidentGate L p F x)) (L.realAtoms p) := by
    intro x
    by_cases ht : avoidGate L T x=true
    · by_cases hf : avoidGate L F x=true
      · simp [bInd,ht,hf]
      · have hex : ∃ e∈F,eventGate L e x=true := by
          by_cases h : ∃ e∈F,eventGate L e x=true
          · exact h
          · exfalso; apply hf
            apply List.all_eq_true.mpr
            intro e he
            cases hgate : eventGate L e x
            · rfl
            · exact False.elim (h ⟨e,he,hgate⟩)
        obtain ⟨e,he,hgate⟩ := hex
        have hep : p∈L.support e := by
          by_cases h : p∈L.support e
          · exact h
          · have heT := (remove_mem L.support p F e).mpr ⟨he,h⟩
            have hh := List.all_eq_true.mp ht e heT
            simp [hgate] at hh
        have hpReal : x p∈L.realAtoms p := by
          have hh := List.all_eq_true.mp hgate p hep
          simp only [localGate,Bool.and_eq_true,List.contains_iff_mem] at hh
          exact hh.1
        have hsome : someIncidentGate L p F x=true :=
          List.any_eq_true.mpr ⟨e,(clique_mem _ _ _ _).mpr ⟨he,hep⟩,hgate⟩
        have hn := nsum_term_le (L.realAtoms p)
          (fun y=>atomIndicator p y x*bInd (avoidGate L T x)*bInd (someIncidentGate L p F x)) (x p) hpReal
        simp [atomIndicator,bInd,ht,hsome] at hn
        have hf0 : avoidGate L F x=false := by cases h : avoidGate L F x <;> simp_all
        simp [bInd,ht,hf0]
        simpa [atomIndicator,hsome] using hn
    · cases ht' : avoidGate L T x <;> simp_all [bInd]
  have hm := mass_mono L.space _ _ hpoint
  unfold Zmass
  rw [show (fun x=>bInd (avoidGate L F x)+nsum (fun y=>atomIndicator p y x*bInd (avoidGate L T x)*bInd (someIncidentGate L p F x)) (L.realAtoms p))=
    (fun x=>bInd (avoidGate L F x)+nsum (fun y=>atomIndicator p y x*bInd (avoidGate L (remove L.support p F) x)*bInd (someIncidentGate L p F x)) (L.realAtoms p)) from rfl] at hm
  unfold mass at hm ⊢
  rw [expect_add] at hm
  have hsum := mass_sum L.space (L.realAtoms p) (fun y x=>atomIndicator p y x*bInd (avoidGate L (remove L.support p F) x)*bInd (someIncidentGate L p F x))
  unfold mass at hsum
  unfold nsum at *
  rw [hsum] at hm
  exact hm

#print axioms literal_partner_independent_bound
#print axioms literal_atom_whole
#print axioms literal_outer_union
end EP273.CliqueLLL

namespace EP273.CliqueLLL
set_option autoImplicit false

theorem literal_atom_union (L : LiteralEvents) (p : Nat) (F : List Nat) (y : Nat)
    (hp : p∈L.space.coords) (hy : y∈L.realAtoms p)
    (hnd : ∀ e,(L.support e).Nodup) :
    literalBad L p F y*coordMass L.space p≤L.space.weight p y*
      nsum (fun e=>if localGate L e p y then literalPartnerJoint L e p (remove L.support p F) else 0)
        (clique L.support p F) := by
  let T := remove L.support p F
  let es := clique L.support p F
  let f : Nat→Assignment→Nat := fun e x=>
    if localGate L e p y then atomIndicator p y x*bInd (partnerGate L e p x)*bInd (avoidGate L T x) else 0
  have hpoint : ∀ x, atomIndicator p y x*bInd (avoidGate L T x)*bInd (someIncidentGate L p F x)≤
      nsum (fun e=>f e x) es := by
    intro x
    by_cases hx : x p=y
    · by_cases ht : avoidGate L T x=true
      · by_cases hi : someIncidentGate L p F x=true
        · obtain ⟨e,he,hgate⟩ := List.any_eq_true.mp hi
          have hp' : p∈L.support e := ((clique_mem L.support p F e).mp he).2
          have hl := List.all_eq_true.mp hgate p hp'
          rw [hx] at hl
          have hpartner := gate_partner_true L e p x hgate
          have hn := nsum_term_le es (fun e=>f e x) e he
          simp [f,hl,atomIndicator,hx,bInd,ht,hpartner] at hn
          simp [atomIndicator,hx,bInd,ht,hi]
          simpa [f,atomIndicator,hx,bInd,ht] using hn
        · have hi0 : someIncidentGate L p F x=false := by cases h:someIncidentGate L p F x <;> simp_all
          simp [bInd,hi0]
      · have ht0 : avoidGate L T x=false := by cases h:avoidGate L T x <;> simp_all
        simp [bInd,ht0]
    · simp [atomIndicator,hx]
  have hmass := mass_mono L.space _ _ hpoint
  have hsum := mass_sum L.space es f
  change literalBad L p F y≤mass L.space (fun x=>nsum (fun e=>f e x) es) at hmass
  unfold nsum at hmass
  rw [hsum] at hmass
  have hscaled := Nat.mul_le_mul_right (coordMass L.space p) hmass
  unfold nsum
  have hterms : ((es.map (fun e=>mass L.space (f e))).sum)*coordMass L.space p=
      L.space.weight p y*(es.map (fun e=>if localGate L e p y then literalPartnerJoint L e p T else 0)).sum := by
    change nsum (fun e=>mass L.space (f e)) es*coordMass L.space p=
      L.space.weight p y*nsum (fun e=>if localGate L e p y then literalPartnerJoint L e p T else 0) es
    rw [←nsum_mul,←nsum_mul_left]
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    by_cases hl : localGate L e p y=true
    · have hdep := depends_mul (fun x=>bInd (partnerGate L e p x)) (fun x=>bInd (avoidGate L T x))
        ((L.support e).erase p) (allSupport L T) (partner_depends L e p) (avoid_depends L T)
      have hnot : p∉(L.support e).erase p++allSupport L T := by
        simp only [List.mem_append,not_or]
        refine ⟨?_,avoid_removed_no_p L p F⟩
        intro hm
        exact ((List.Nodup.mem_erase_iff (hnd e)).mp hm).1 rfl
      have hh := mass_atom_independent L p y
        (fun x=>bInd (partnerGate L e p x)*bInd (avoidGate L T x))
        ((L.support e).erase p++allSupport L T) hdep hnot hp (L.realSubset p y hy)
      have hf : f e=(fun x=>atomIndicator p y x*(bInd (partnerGate L e p x)*bInd (avoidGate L T x))) := by
        funext x
        simp [f,hl,Nat.mul_assoc]
      rw [hf]
      simpa [hl,literalPartnerJoint] using hh
    · simp [f,hl,mass,expect_const]
  rw [hterms] at hscaled
  exact hscaled

theorem literal_empty_Z (L : LiteralEvents) :
    Zmass L []=totalMass L.space L.space.coords := by
  change expect L.space L.space.coords (fun x=>bInd (avoidGate L [] x)) zeroAssignment=_
  change expect L.space L.space.coords (fun _=>1) zeroAssignment=_
  rw [expect_const,Nat.mul_one]

#print axioms literal_atom_union
#print axioms literal_empty_Z
end EP273.CliqueLLL
