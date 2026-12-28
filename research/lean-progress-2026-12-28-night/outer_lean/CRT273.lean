import Reduction273
namespace EP273.Reduction
set_option autoImplicit false

/-- Residue equality implies divisibility of truncated difference; no positivity assumption needed. -/
theorem mod_eq_dvd_sub (m x y : Nat) (h : x%m=y%m) : m∣x-y := by
  have hx : m∣x-x%m := ⟨x/m,(Nat.mul_div_self_eq_mod_sub_self).symm⟩
  have hy : m∣y-y%m := ⟨y/m,(Nat.mul_div_self_eq_mod_sub_self).symm⟩
  have he : x-y=(x-x%m)-(y-y%m) := by
    have := Nat.mod_le x m
    have := Nat.mod_le y m
    omega
  rw [he]
  exact Nat.dvd_sub hx hy

theorem residues_injective (a b x y : Nat) (ha : 0<a) (hb : 0<b)
    (hc : a.gcd b=1) (hx : x<a*b) (hy : y<a*b)
    (h1 : x%a=y%a) (h2 : x%b=y%b) : x=y := by
  have hl := Nat.gcd_mul_lcm a b
  rw [hc,Nat.one_mul] at hl
  have hxy : a*b∣x-y := by
    rw [←hl]
    exact Nat.lcm_dvd (mod_eq_dvd_sub a x y h1) (mod_eq_dvd_sub b x y h2)
  have hyx : a*b∣y-x := by
    rw [←hl]
    exact Nat.lcm_dvd (mod_eq_dvd_sub a y x h1.symm) (mod_eq_dvd_sub b y x h2.symm)
  by_cases h : x<y
  · have hd := Nat.le_of_dvd (by omega : 0<y-x) hyx
    omega
  · by_cases h' : y<x
    · have hd := Nat.le_of_dvd (by omega : 0<x-y) hxy
      omega
    · omega

/-- Elementary finite pigeonhole argument via erasing the first element. -/
theorem nodup_subset_length (xs ys : List Nat) (hx : xs.Nodup)
    (h : ∀ a∈xs, a∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hm : a∈ys := h a (by simp)
    have hnd := List.nodup_cons.mp hx
    have hr : ∀ b∈xs, b∈ys.erase a := by
      intro b hb
      have hne : b≠a := by intro he; subst b; exact hnd.1 hb
      exact (List.mem_erase_of_ne hne).mpr (h b (by simp [hb]))
    have hh := ih (ys.erase a) hnd.2 hr
    rw [List.length_erase_of_mem hm] at hh
    have hp : 0<ys.length := by cases ys <;> simp_all
    simpa only [List.length_cons] using (by omega : xs.length+1≤ys.length)

theorem nodup_map_local (xs : List Nat) (f : Nat→Nat) (h : xs.Nodup)
    (hinj : ∀ a∈xs, ∀ b∈xs, f a=f b→a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have he' := hinj b (by simp [hb]) a (by simp) he
      exact hh.1 (by simpa [he'] using hb)
    · exact ih hh.2 (fun a ha b hb he => hinj a (by simp [ha]) b (by simp [hb]) he)

/-- An injective map from {0,...,n−1} to itself is surjective. -/
theorem finite_inj_surj (n : Nat) (f : Nat→Nat)
    (hr : ∀ x<n,f x<n) (hi : ∀ x<n, ∀ y<n, f x=f y→x=y) :
    ∀ z<n, ∃ x<n, f x=z := by
  intro z hz
  let ys := List.range n
  let xs := ys.map f
  have hnd : xs.Nodup := nodup_map_local ys f List.nodup_range (fun a ha b hb he =>
    hi a (List.mem_range.mp ha) b (List.mem_range.mp hb) he)
  have hlen : xs.length=n := by simp [xs,ys]
  have hzmem : z∈ys := List.mem_range.mpr hz
  by_cases hm : z∈xs
  · obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    exact ⟨x,List.mem_range.mp hx,he⟩
  · have hsub : ∀ a∈xs,a∈ys.erase z := by
      intro a ha
      obtain ⟨x,hx,he⟩ := List.mem_map.mp ha
      have hne : a≠z := fun hh => hm (hh ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (he ▸ hr x (List.mem_range.mp hx)))
    have hh := nodup_subset_length xs (ys.erase z) hnd hsub
    rw [hlen,List.length_erase_of_mem hzmem] at hh
    have hylen : ys.length=n := List.length_range
    omega

/-- Two-dimensional CRT, proved without an external CRT axiom. -/
theorem crt_pair (a b : Nat) (ha : 0<a) (hb : 0<b) (hc : a.gcd b=1)
    (r s : Nat) (hr : r<a) (hs : s<b) : ∃ x<a*b, x%a=r ∧ x%b=s := by
  let f := fun x : Nat => (x%a)*b + x%b
  have fr : ∀ x<a*b, f x<a*b := by
    intro x hx
    have h1 := Nat.mod_lt x ha
    have h2 := Nat.mod_lt x hb
    have h3 := Nat.mul_le_mul_right b (show x%a+1≤a by omega)
    rw [Nat.add_mul,Nat.one_mul] at h3
    dsimp [f]; omega
  have fdiv (x : Nat) : f x/b=x%a := by
    dsimp [f]
    rw [Nat.mul_comm (x%a) b,Nat.mul_add_div hb,Nat.div_eq_of_lt (Nat.mod_lt x hb),Nat.add_zero]
  have fmod (x : Nat) : f x%b=x%b := by
    dsimp [f]
    rw [Nat.mul_comm (x%a) b,Nat.mul_add_mod,Nat.mod_mod]
  have fi : ∀ x<a*b, ∀ y<a*b, f x=f y→x=y := by
    intro x hx y hy he
    apply residues_injective a b x y ha hb hc hx hy
    · rw [←fdiv x,←fdiv y,he]
    · rw [←fmod x,←fmod y,he]
  have hcode : r*b+s<a*b := by
    have hh := Nat.mul_le_mul_right b (show r+1≤a by omega)
    rw [Nat.add_mul,Nat.one_mul] at hh
    omega
  obtain ⟨x,hx,he⟩ := finite_inj_surj (a*b) f fr fi (r*b+s) hcode
  refine ⟨x,hx,?_,?_⟩
  · rw [←fdiv x,he,Nat.mul_comm r b,Nat.mul_add_div hb,Nat.div_eq_of_lt hs,Nat.add_zero]
  · rw [←fmod x,he,Nat.mul_comm r b,Nat.mul_add_mod,Nat.mod_eq_of_lt hs]

theorem crt_pair_unique (a b : Nat) (ha : 0<a) (hb : 0<b) (hc : a.gcd b=1)
    (r s x y : Nat) (hx : x<a*b) (hy : y<a*b)
    (hxr : x%a=r) (hxs : x%b=s) (hyr : y%a=r) (hys : y%b=s) : x=y :=
  residues_injective a b x y ha hb hc hx hy (hxr.trans hyr.symm) (hxs.trans hys.symm)

/-- Finite product of coordinate periods. -/
def prodNat : List Nat → Nat
  | [] => 1
  | a::as => a*prodNat as

def CoordinateOK : List Nat → Prop
  | [] => True
  | a::as => 0<a ∧ a.gcd (prodNat as)=1 ∧ CoordinateOK as

inductive ResidueVector : List Nat → List Nat → Prop where
  | nil : ResidueVector [] []
  | cons {a r : Nat} {as rs : List Nat} : r<a → ResidueVector as rs → ResidueVector (a::as) (r::rs)

def coordMap (ds : List Nat) (x : Nat) : List Nat := ds.map (fun d => x%d)

theorem coord_prod_pos (ds : List Nat) (h : CoordinateOK ds) : 0<prodNat ds := by
  induction ds with
  | nil => decide
  | cons a as ih => exact Nat.mul_pos h.1 (ih h.2.2)

theorem coord_dvd_prod (ds : List Nat) (d : Nat) (h : d∈ds) : d∣prodNat ds := by
  induction ds with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.mp h with h|h
    · subst a; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem coordMap_period (ds : List Nat) (x : Nat) : coordMap ds (x%prodNat ds)=coordMap ds x := by
  unfold coordMap
  apply List.map_congr_left
  intro d hd
  exact Nat.mod_mod_of_dvd x (coord_dvd_prod ds d hd)

theorem coord_valid (ds : List Nat) (h : CoordinateOK ds) (x : Nat) : ResidueVector ds (coordMap ds x) := by
  induction ds with
  | nil => exact .nil
  | cons a as ih => exact .cons (Nat.mod_lt x h.1) (ih h.2.2)

theorem crt_list (ds rs : List Nat) (h : CoordinateOK ds) (hr : ResidueVector ds rs) :
    ∃ x<prodNat ds, coordMap ds x=rs := by
  induction hr with
  | nil => exact ⟨0,by decide,rfl⟩
  | @cons a r as rs hr0 hrs ih =>
    obtain ⟨y,hy,he⟩ := ih h.2.2
    obtain ⟨x,hx,hxa,hxy⟩ := crt_pair a (prodNat as) h.1 (coord_prod_pos as h.2.2) h.2.1 r y hr0 hy
    refine ⟨x,hx,?_⟩
    change x%a :: coordMap as x = r::rs
    rw [hxa,←coordMap_period as x,hxy,he]

theorem crt_list_unique (ds : List Nat) (h : CoordinateOK ds) (x y : Nat)
    (hx : x<prodNat ds) (hy : y<prodNat ds) (he : coordMap ds x=coordMap ds y) : x=y := by
  induction ds generalizing x y with
  | nil => simp only [prodNat] at hx hy; omega
  | cons a as ih =>
    have e : x%a :: coordMap as x = y%a :: coordMap as y := he
    obtain ⟨h1,h2⟩ := List.cons.inj e
    have hp := coord_prod_pos as h.2.2
    have hxy : x%prodNat as=y%prodNat as := by
      apply ih h.2.2 _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
      rw [coordMap_period,coordMap_period,h2]
    exact residues_injective a (prodNat as) x y h.1 hp h.2.1 hx hy h1 hxy

/-- A class modulo a product of coordinate divisors is exactly a conjunction of its coordinate conditions. -/
theorem mod_eq_iff_coords (ds : List Nat) (h : CoordinateOK ds) (x y : Nat) :
    x%prodNat ds=y%prodNat ds ↔ coordMap ds x=coordMap ds y := by
  constructor
  · intro he
    rw [←coordMap_period ds x,←coordMap_period ds y,he]
  · intro he
    have hp:=coord_prod_pos ds h
    apply crt_list_unique ds h _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
    rw [coordMap_period,coordMap_period,he]

theorem gcd_prod_eq_one (a : Nat) (ds : List Nat) (h : ∀ d∈ds,a.gcd d=1) :
    a.gcd (prodNat ds)=1 := by
  induction ds with
  | nil => simp [prodNat]
  | cons b bs ih =>
    simp only [prodNat]
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one (h b (by simp))]
    exact ih (fun d hd => h d (by simp [hd]))

theorem coordinate_ok_of_pairwise (ds : List Nat)
    (hp : ∀ d∈ds,0<d) (hc : ds.Pairwise (fun a b => a.gcd b=1)) : CoordinateOK ds := by
  induction ds with
  | nil => trivial
  | cons a as ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hc
    exact ⟨hp a (by simp),gcd_prod_eq_one a as hhead,ih (fun d hd => hp d (by simp [hd])) htail⟩

theorem distinct_primes_gcd (p q : Nat) (hp : PrimeN p) (hq : PrimeN q) (hne : p≠q) : p.gcd q=1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdp hdq
  rcases hp.2 d hdp with h|h
  · exact h
  · rcases hq.2 d hdq with h'|h'
    · exact h'
    · exact False.elim (hne (h.symm.trans h'))

theorem distinct_prime_powers_gcd (p q a b : Nat) (hp : PrimeN p) (hq : PrimeN q) (hne : p≠q) :
    (p^a).gcd (q^b)=1 := Nat.pow_gcd_pow_of_gcd_eq_one (distinct_primes_gcd p q hp hq hne)

/-- Literal nested coordinate enumeration. -/
def enumVec : List Nat → List (List Nat)
  | [] => [[]]
  | a::as => (List.range a).flatMap (fun r => (enumVec as).map (fun t => r::t))

theorem mem_enumVec (ds rs : List Nat) : rs∈enumVec ds ↔ ResidueVector ds rs := by
  induction ds generalizing rs with
  | nil =>
    constructor
    · intro h
      have he : rs=[] := by simpa [enumVec] using h
      subst rs
      exact .nil
    · intro h; cases h; simp [enumVec]
  | cons a as ih =>
    constructor
    · intro h
      obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp h
      obtain ⟨t,ht,he⟩ := List.mem_map.mp ht
      rw [←he]
      exact .cons (List.mem_range.mp hr) ((ih t).mp ht)
    · intro h
      cases h with
      | cons hr ht =>
        apply List.mem_flatMap.mpr
        exact ⟨_,List.mem_range.mpr hr,List.mem_map.mpr ⟨_,(ih _).mpr ht,rfl⟩⟩

theorem nodup_map_on {α β : Type} (xs : List α) (f : α→β) (h : xs.Nodup)
    (hinj : ∀ a∈xs, ∀ b∈xs, f a=f b→a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      have he' := hinj b (by simp [hb]) a (by simp) he
      exact hh.1 (by simpa [he'] using hb)
    · exact ih hh.2 (fun a ha b hb he => hinj a (by simp [ha]) b (by simp [hb]) he)

theorem nodup_prefix_enum (rs : List Nat) (ts : List (List Nat)) (hr : rs.Nodup) (ht : ts.Nodup) :
    (rs.flatMap (fun r => ts.map (fun t => r::t))).Nodup := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    have h := List.nodup_cons.mp hr
    change List.Nodup ((ts.map (fun t => a::t)) ++ rs.flatMap (fun r => ts.map (fun t => r::t)))
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on ts (fun t => a::t) ht (fun x _ y _ he => (List.cons.inj he).2),ih h.2,?_⟩
    intro x hx y hy he
    obtain ⟨u,hu,hx'⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨v,hv,hy'⟩ := List.mem_map.mp hy
    have hh : a::u=b::v := hx'.trans (he.trans hy'.symm)
    exact h.1 ((List.cons.inj hh).1.symm ▸ hb)

theorem enumVec_nodup (ds : List Nat) : (enumVec ds).Nodup := by
  induction ds with
  | nil => simp [enumVec]
  | cons a as ih => exact nodup_prefix_enum (List.range a) (enumVec as) List.nodup_range ih

theorem perm_nodup_same_mem {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ a : α, a∈xs ↔ a∈ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons a ys => exact False.elim (by simpa using (hm a).mpr (by simp))
  | cons a xs ih =>
    have ha : a∈ys := (hm a).mp (by simp)
    obtain ⟨hna,hxt⟩ := List.nodup_cons.mp hx
    have he : ∀ b : α, b∈xs ↔ b∈ys.erase a := by
      intro b
      rw [List.Nodup.mem_erase_iff hy]
      constructor
      · intro hb
        exact ⟨fun hh=>hna (hh▸hb),(hm b).mp (by simp [hb])⟩
      · rintro ⟨hne,hb⟩
        rcases List.mem_cons.mp ((hm b).mpr hb) with h|h
        · exact False.elim (hne h)
        · exact h
    exact (List.Perm.cons a (ih (ys.erase a) hxt (hy.erase a) he)).trans (List.perm_cons_erase ha).symm

/-- The CRT map of uniform residues is a permutation of the Cartesian coordinate enumeration. -/
theorem crt_uniform_perm (ds : List Nat) (h : CoordinateOK ds) :
    ((List.range (prodNat ds)).map (coordMap ds)).Perm (enumVec ds) := by
  apply perm_nodup_same_mem
  · exact nodup_map_on (List.range (prodNat ds)) (coordMap ds) List.nodup_range
      (fun x hx y hy he => crt_list_unique ds h x y (List.mem_range.mp hx) (List.mem_range.mp hy) he)
  · exact enumVec_nodup ds
  · intro rs
    constructor
    · intro hr
      obtain ⟨x,hx,he⟩ := List.mem_map.mp hr
      rw [←he]; exact (mem_enumVec ds _).mpr (coord_valid ds h x)
    · intro hr
      obtain ⟨x,hx,he⟩ := crt_list ds rs h ((mem_enumVec ds rs).mp hr)
      exact List.mem_map.mpr ⟨x,List.mem_range.mpr hx,he⟩

theorem list_sum_perm (xs ys : List Nat) (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [List.sum_cons,ih]
  | swap a b xs => simp [List.sum_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- Exact weighted-count equality between integer residues and independent CRT coordinates. -/
theorem crt_uniform_count (ds : List Nat) (h : CoordinateOK ds) (f : List Nat→Nat) :
    (((List.range (prodNat ds)).map (fun x => f (coordMap ds x))).sum) = ((enumVec ds).map f).sum := by
  have hh := list_sum_perm _ _ ((crt_uniform_perm ds h).map f)
  simpa [List.map_map,Function.comp_def] using hh

end EP273.Reduction
