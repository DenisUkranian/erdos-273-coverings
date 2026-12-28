import OuterAdaptiveNormalization273
namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

abbrev Assignment := Nat→Nat

structure ProductSpace where
  coords : List Nat
  atoms : Nat→List Nat
  weight : Nat→Nat→Nat

def update (x : Assignment) (p y : Nat) : Assignment := fun q=>if q=p then y else x q

def expect (P : ProductSpace) : List Nat→(Assignment→Nat)→Assignment→Nat
  | [],f,x=>f x
  | p::ps,f,x=>nsum (fun y=>P.weight p y*expect P ps f (update x p y)) (P.atoms p)

def coordMass (P : ProductSpace) (p : Nat) : Nat := nsum (P.weight p) (P.atoms p)
def totalMass (P : ProductSpace) (ps : List Nat) : Nat := prod (coordMass P) ps
def zeroAssignment : Assignment := fun _=>0
def mass (P : ProductSpace) (f : Assignment→Nat) : Nat := expect P P.coords f zeroAssignment

def Depends (f : Assignment→Nat) (S : List Nat) : Prop :=
  ∀ x y,(∀ p∈S,x p=y p)→f x=f y

theorem expect_depends (P : ProductSpace) (ps S : List Nat) (f : Assignment→Nat)
    (h : Depends f S) : Depends (expect P ps f) S := by
  induction ps with
  | nil => exact h
  | cons p ps ih =>
    intro x y hxy
    change nsum (fun z=>P.weight p z*expect P ps f (update x p z)) (P.atoms p)=
      nsum (fun z=>P.weight p z*expect P ps f (update y p z)) (P.atoms p)
    unfold nsum
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    rw [ih (update x p z) (update y p z) (by
      intro q hq
      unfold update
      by_cases he : q=p <;> simp [he,hxy q hq])]

theorem expect_update_outside (P : ProductSpace) (ps S : List Nat) (f : Assignment→Nat)
    (h : Depends f S) (x : Assignment) (p z : Nat) (hp : p∉S) :
    expect P ps f (update x p z)=expect P ps f x :=
  expect_depends P ps S f h _ _ (fun q hq=>by
    have hne : q≠p := fun he=>hp (he ▸ hq)
    simp [update,hne])

theorem nsum_mul_left (f : Nat→Nat) (xs : List Nat) (k : Nat) :
    nsum (fun x=>k*f x) xs=k*nsum f xs := by
  have h := nsum_mul f xs k
  simpa [Nat.mul_comm] using h

theorem expect_const (P : ProductSpace) (ps : List Nat) (k : Nat) (x : Assignment) :
    expect P ps (fun _=>k) x=totalMass P ps*k := by
  induction ps generalizing x with
  | nil => simp [expect,totalMass,prod]
  | cons p ps ih =>
    change nsum (fun y=>P.weight p y*expect P ps (fun _=>k) (update x p y)) (P.atoms p)=
      coordMass P p*totalMass P ps*k
    have he : (fun y=>P.weight p y*expect P ps (fun _=>k) (update x p y))=
      (fun y=>P.weight p y*(totalMass P ps*k)) := by funext y; rw [ih]
    rw [he,nsum_mul]
    unfold coordMass
    ac_rfl

theorem expect_mono (P : ProductSpace) (ps : List Nat) (f g : Assignment→Nat)
    (h : ∀ x,f x≤g x) (x : Assignment) :
    expect P ps f x≤expect P ps g x := by
  induction ps generalizing x with
  | nil => exact h x
  | cons p ps ih =>
    exact nsum_mono _ _ _ (fun y hy=>Nat.mul_le_mul_left _ (ih (update x p y)))

theorem expect_add (P : ProductSpace) (ps : List Nat) (f g : Assignment→Nat) (x : Assignment) :
    expect P ps (fun z=>f z+g z) x=expect P ps f x+expect P ps g x := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [expect]
    have he : (fun y=>P.weight p y*expect P ps (fun z=>f z+g z) (update x p y))=
      (fun y=>P.weight p y*expect P ps f (update x p y)+P.weight p y*expect P ps g (update x p y)) := by
      funext y
      rw [ih,Nat.mul_add]
    rw [he,nsum_add]

theorem expect_mul_constant (P : ProductSpace) (ps : List Nat) (f : Assignment→Nat)
    (k : Nat) (x : Assignment) :
    expect P ps (fun z=>f z*k) x=expect P ps f x*k := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    simp only [expect]
    have he : (fun y=>P.weight p y*expect P ps (fun z=>f z*k) (update x p y))=
      (fun y=>(P.weight p y*expect P ps f (update x p y))*k) := by
      funext y; rw [ih,Nat.mul_assoc]
    rw [he,nsum_mul]

/-- Exact finite product independence. The two arbitrary functions may
depend on any disjoint coordinate supports, with no restriction on their
internal correlation or shape. The identity has common denominator
totalMass, so no rational division is required. -/
theorem expect_disjoint_product (P : ProductSpace) (ps U W : List Nat)
    (f g : Assignment→Nat) (hf : Depends f U) (hg : Depends g W)
    (hdis : ∀ p∈U,p∉W) (x : Assignment) :
    expect P ps (fun z=>f z*g z) x*totalMass P ps=
      expect P ps f x*expect P ps g x := by
  induction ps generalizing x with
  | nil => simp [expect,totalMass,prod]
  | cons p ps ih =>
    have hdivide : ∀ y,
      expect P ps (fun z=>f z*g z) (update x p y)*totalMass P ps=
        expect P ps f (update x p y)*expect P ps g (update x p y) := fun y=>ih (update x p y)
    by_cases hp : p∈U
    · have hpW := hdis p hp
      have he : ∀ y,expect P ps g (update x p y)=expect P ps g x :=
        fun y=>expect_update_outside P ps W g hg x p y hpW
      simp only [expect,totalMass,prod]
      let F:=nsum (fun y=>P.weight p y*expect P ps f (update x p y)) (P.atoms p)
      let G:=expect P ps g x
      let H:=nsum (fun y=>P.weight p y*expect P ps (fun z=>f z*g z) (update x p y)) (P.atoms p)
      let C:=coordMass P p
      let D:=totalMass P ps
      have hG : nsum (fun y=>P.weight p y*expect P ps g (update x p y)) (P.atoms p)=C*G := by
        have hfn : (fun y=>P.weight p y*expect P ps g (update x p y))=
            (fun y=>P.weight p y*G) := by funext y; rw [he]
        rw [hfn,nsum_mul]
        rfl
      rw [hG]
      change H*(C*D)=F*(C*G)
      have hHD : H*D=F*G := by
        unfold H F G D
        rw [←nsum_mul,←nsum_mul]
        unfold nsum
        apply congrArg List.sum
        apply List.map_congr_left
        intro y hy
        rw [Nat.mul_assoc,Nat.mul_assoc,hdivide y,he y]
      calc
        _ = (H*D)*C := by ac_rfl
        _ = (F*G)*C := by rw [hHD]
        _ = _ := by ac_rfl
    · have he : ∀ y,expect P ps f (update x p y)=expect P ps f x :=
        fun y=>expect_update_outside P ps U f hf x p y hp
      simp only [expect,totalMass,prod]
      let F:=expect P ps f x
      let G:=nsum (fun y=>P.weight p y*expect P ps g (update x p y)) (P.atoms p)
      let H:=nsum (fun y=>P.weight p y*expect P ps (fun z=>f z*g z) (update x p y)) (P.atoms p)
      let C:=coordMass P p
      let D:=totalMass P ps
      have hF : nsum (fun y=>P.weight p y*expect P ps f (update x p y)) (P.atoms p)=C*F := by
        have hfn : (fun y=>P.weight p y*expect P ps f (update x p y))=
            (fun y=>P.weight p y*F) := by funext y; rw [he]
        rw [hfn,nsum_mul]; rfl
      rw [hF]
      change H*(C*D)=(C*F)*G
      have hHD : H*D=F*G := by
        unfold H F G D
        rw [←nsum_mul,←nsum_mul_left]
        unfold nsum
        apply congrArg List.sum
        apply List.map_congr_left
        intro y hy
        rw [Nat.mul_assoc,hdivide y,he y]
        ac_rfl
      calc
        _ = (H*D)*C := by ac_rfl
        _ = (F*G)*C := by rw [hHD]
        _ = _ := by ac_rfl

theorem mass_disjoint_product (P : ProductSpace) (U W : List Nat)
    (f g : Assignment→Nat) (hf : Depends f U) (hg : Depends g W)
    (hdis : ∀ p∈U,p∉W) :
    mass P (fun z=>f z*g z)*totalMass P P.coords=mass P f*mass P g :=
  expect_disjoint_product P P.coords U W f g hf hg hdis zeroAssignment

#print axioms mass_disjoint_product
end EP273.CliqueLLL

namespace EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

theorem expect_outside_const (P : ProductSpace) (ps S : List Nat) (f : Assignment→Nat)
    (hf : Depends f S) (hps : ∀ q∈ps,q∉S) (x : Assignment) :
    expect P ps f x=totalMass P ps*f x := by
  induction ps generalizing x with
  | nil => simp [expect,totalMass,prod]
  | cons p ps ih =>
    change nsum (fun y=>P.weight p y*expect P ps f (update x p y)) (P.atoms p)=
      coordMass P p*totalMass P ps*f x
    have he : ∀ y,f (update x p y)=f x := by
      intro y
      apply hf
      intro q hq
      have hne : q≠p := by intro h; subst q; exact hps p (by simp) hq
      simp [update,hne]
    have hfn : (fun y=>P.weight p y*expect P ps f (update x p y))=
        (fun y=>P.weight p y*(totalMass P ps*f x)) := by
      funext y
      rw [ih (fun q hq=>hps q (by simp [hq])),he]
    rw [hfn,nsum_mul]
    unfold coordMass
    ac_rfl

def atomIndicator (p y : Nat) (x : Assignment) : Nat :=
  if x p=y then 1 else 0

theorem atom_depends (p y : Nat) : Depends (atomIndicator p y) [p] := by
  intro x z h
  unfold atomIndicator
  rw [h p (by simp)]

theorem nsum_single (xs : List Nat) (q : Nat) (f : Nat→Nat) (hnd : xs.Nodup) :
    nsum (fun x=>if x=q then f x else 0) xs=if q∈xs then f q else 0 := by
  induction xs with
  | nil => simp [nsum]
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hnd
    change (if x=q then f x else 0)+nsum (fun x=>if x=q then f x else 0) xs=_
    rw [ih hh.2]
    by_cases he : x=q
    · subst x; simp [hh.1]
    · simp [he,Ne.symm he]

theorem atom_expect_ratio (P : ProductSpace) (ps : List Nat) (p y : Nat)
    (hnd : ps.Nodup) (hp : p∈ps) (ha : (P.atoms p).Nodup) (hy : y∈P.atoms p)
    (x : Assignment) :
    expect P ps (atomIndicator p y) x*coordMass P p=
      totalMass P ps*P.weight p y := by
  induction ps generalizing x with
  | nil => simp at hp
  | cons q qs ih =>
    have hnd' := List.nodup_cons.mp hnd
    by_cases he : q=p
    · subst q
      have hps : ∀ q∈qs,q∉[p] := by
        intro q hq hm
        have he : q=p := by simpa using hm
        subst q; exact hnd'.1 hq
      have hfn : (fun z=>P.weight p z*expect P qs (atomIndicator p y) (update x p z))=
          (fun z=>(if z=y then P.weight p z else 0)*totalMass P qs) := by
        funext z
        rw [expect_outside_const P qs [p] _ (atom_depends p y) hps]
        unfold atomIndicator update
        simp
        split <;> simp [Nat.mul_comm]
      simp only [expect,totalMass,prod]
      rw [hfn,nsum_mul,nsum_single _ _ _ ha,if_pos hy]
      ac_rfl
    · have hp' : p∈qs := (List.mem_cons.mp hp).resolve_left (Ne.symm he)
      have hf : ∀ z,expect P qs (atomIndicator p y) (update x q z)*coordMass P p=
          totalMass P qs*P.weight p y := fun z=>ih hnd'.2 hp' (update x q z)
      simp only [expect,totalMass,prod]
      rw [←nsum_mul]
      have hfn : (fun z=>P.weight q z*expect P qs (atomIndicator p y) (update x q z)*coordMass P p)=
          (fun z=>P.weight q z*(totalMass P qs*P.weight p y)) := by
        funext z; rw [Nat.mul_assoc,hf]
      rw [hfn,nsum_mul]
      unfold coordMass
      ac_rfl

theorem atom_mass_ratio (P : ProductSpace) (p y : Nat)
    (hnd : P.coords.Nodup) (hp : p∈P.coords) (ha : (P.atoms p).Nodup) (hy : y∈P.atoms p) :
    mass P (atomIndicator p y)*coordMass P p=totalMass P P.coords*P.weight p y :=
  atom_expect_ratio P P.coords p y hnd hp ha hy zeroAssignment

theorem mass_sum {α : Type} (P : ProductSpace) (xs : List α) (f : α→Assignment→Nat) :
    mass P (fun x=>(xs.map (fun a=>f a x)).sum)=(xs.map (fun a=>mass P (f a))).sum := by
  induction xs with
  | nil =>
    change expect P P.coords (fun _=>0) zeroAssignment=0
    rw [expect_const,Nat.mul_zero]
  | cons a xs ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold mass at *
    rw [expect_add,ih]

theorem mass_congr (P : ProductSpace) (f g : Assignment→Nat) (h : ∀ x,f x=g x) :
    mass P f=mass P g := by rw [funext h]

theorem mass_mono (P : ProductSpace) (f g : Assignment→Nat) (h : ∀ x,f x≤g x) :
    mass P f≤mass P g := expect_mono P P.coords f g h zeroAssignment

#print axioms atom_mass_ratio
end EP273.CliqueLLL
