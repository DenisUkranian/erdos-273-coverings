import EvenResidueOrbit
import FiniteFiberCounts
import ProjectionCRT273
namespace EP273.PeriodicOrbitDensity
open EP273.Reduction EP273.PrimePowerCoordinates EP273.FiniteFiberCounts EP273.EvenResidueOrbit
set_option autoImplicit false
set_option maxHeartbeats 0

def hit (a : Nat×Nat) (x : Nat) : Bool := decide (x%a.1=a.2%a.1)
def covered (xs : List (Nat×Nat)) (x : Nat) : Bool := xs.any (fun a=>hit a x)
def move (G : Nat→Nat) (a : Nat×Nat) : Nat×Nat := (a.1,G a.2%a.1)
def residual (P : Nat) (xs : List (Nat×Nat)) : Nat := count (List.range P) (fun x=> !(covered xs x))

theorem count_bijection (P : Nat) (G : Nat→Nat) (f g : Nat→Bool)
    (hb : ∀ x<P,G x<P) (hs : ∀ y<P,∃ x<P,G x=y) (hi : ∀ x<P,∀ y<P,G x=G y→x=y)
    (he : ∀ x<P,g (G x)=f x) : count (List.range P) f=count (List.range P) g := by
  unfold count
  have hp : (((List.range P).filter f).map G).Perm ((List.range P).filter g) := by
    apply perm_nodup_same_mem
    · apply nodup_map_on
      · exact List.Nodup.sublist List.filter_sublist List.nodup_range
      · intro x hx y hy hxy
        exact hi x (List.mem_range.mp (List.mem_filter.mp hx).1) y (List.mem_range.mp (List.mem_filter.mp hy).1) hxy
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
    · intro y
      constructor
      · rintro hy
        obtain ⟨x,hx,heq⟩:=List.mem_map.mp hy
        obtain ⟨hxP,hxf⟩:=List.mem_filter.mp hx
        have hxlt:=List.mem_range.mp hxP
        subst y
        exact List.mem_filter.mpr ⟨List.mem_range.mpr (hb x hxlt),by rwa [he x hxlt]⟩
      · rintro hy
        obtain ⟨hyP,hyg⟩:=List.mem_filter.mp hy
        obtain ⟨x,hxP,hxy⟩:=hs y (List.mem_range.mp hyP)
        exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hxP,by rw [←he x hxP,hxy];exact hyg⟩,hxy⟩
  simpa using hp.length_eq

theorem move_hit (G : Nat→Nat) (a : Nat×Nat) (x : Nat)
    (hc:∀ x y,G x%a.1=G y%a.1↔x%a.1=y%a.1) : hit (move G a) (G x)=hit a x := by
  unfold move hit
  simp only [Nat.mod_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact hc x a.2

theorem move_covered (G : Nat→Nat) (xs : List (Nat×Nat)) (x : Nat)
    (hc:∀ a∈xs,∀ x y,G x%a.1=G y%a.1↔x%a.1=y%a.1) :
    covered (xs.map (move G)) (G x)=covered xs x := by
  unfold covered
  induction xs with
  | nil=>rfl
  | cons a as ih=>
    simp only [List.map_cons,List.any_cons,move_hit G a x (hc a (by simp)),ih (fun a ha=>hc a (by simp [ha]))]

theorem fixed_covered (G : Nat→Nat) (prev : List (Nat×Nat)) (x : Nat)
    (hf:∀ a∈prev,∀ x,G x%a.1=a.2%a.1↔x%a.1=a.2%a.1) : covered prev (G x)=covered prev x := by
  unfold covered
  induction prev with
  | nil=>rfl
  | cons a as ih=>
    have he:hit a (G x)=hit a x := by
      unfold hit;apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];exact hf a (by simp) x
    simp only [List.any_cons,he,ih (fun a ha=>hf a (by simp [ha]))]

/-- Source phase orbit maps preserve exact remaining cardinality, not only
whether a covering exists. All actual even tail labels are transported
without changing their moduli, and every previous cylinder stays fixed. -/
theorem orbit_residual_transport (fs : List (Nat×Nat)) (hAxes:GoodAxes fs) (hN:0<axisProd fs)
    (m r s : Nat) (hmpos:0<m) (hmeven:m%2=0) (hm:m/2∣axisProd fs) (hpar:r%2=s%2)
    (prev tail : List (Nat×Nat))
    (hd:∀ u∈prev,0<u.1 ∧ u.1%2=0 ∧ u.1/2∣axisProd fs)
    (ht:∀ u∈tail,0<u.1 ∧ u.1%2=0 ∧ u.1/2∣axisProd fs)
    (hsig:∀ u∈prev,cppSignature m r u.1 u.2=cppSignature m s u.1 u.2) :
    ∃ tail',tail'.map Prod.fst=tail.map Prod.fst ∧ residual (2*axisProd fs) (prev++(m,s)::tail')=
      residual (2*axisProd fs) (prev++(m,r)::tail) := by
  obtain ⟨G,hb,hs,hcon,htr,hfix⟩:=cpp_signature_even_orbit fs hAxes hN m r s hmpos hmeven hm hpar prev hd hsig
  let P:=2*axisProd fs
  have hP:0<P := Nat.mul_pos (by decide) hN
  have heven:P%2=0 := by unfold P;omega
  have hhalf:P/2∣axisProd fs := by unfold P;rw [Nat.mul_div_cancel_left _ (by decide : 0<2)];exact Nat.dvd_refl _
  have hinj:∀ x<P,∀ y<P,G x=G y→x=y := by
    intro x hx y hy he
    have eg: G x%P=G y%P := congrArg (fun z=>z%P) he
    have hh:=(hcon P hP heven hhalf x y).mp eg
    rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hh
  refine ⟨tail.map (move G),?_,?_⟩
  · simp [List.map_map,Function.comp_def,move]
  unfold residual
  symm
  apply count_bijection P G _ _ (fun x _=>hb x) hs hinj
  intro x hx
  have hmove:=move_covered G tail x (fun a ha=>hcon a.1 (ht a ha).1 (ht a ha).2.1 (ht a ha).2.2)
  have hfixed:=fixed_covered G prev x hfix
  have hbranch:hit (m,s) (G x)=hit (m,r) x := by
    unfold hit
    change decide (G x%m=s%m)=decide (x%m=r%m)
    rw [←htr]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact hcon m hmpos hmeven hm x r
  simp only [covered,List.any_append,List.any_cons] at hmove hfixed ⊢
  rw [hmove,hfixed,hbranch]
end EP273.PeriodicOrbitDensity
#print axioms EP273.PeriodicOrbitDensity.orbit_residual_transport
