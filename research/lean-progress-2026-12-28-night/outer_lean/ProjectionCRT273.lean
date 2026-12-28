import CRT273
namespace EP273.Reduction
set_option autoImplicit false

/-- gcd distributes over a product of coprime factors. -/
theorem gcd_coprime_product (m a b : Nat) (hc : a.gcd b=1) :
    m.gcd (a*b) = (m.gcd a)*(m.gcd b) := by
  let d := m.gcd a
  let e := m.gcd b
  have hd : d∣a := Nat.gcd_dvd_right m a
  have he : e∣b := Nat.gcd_dvd_right m b
  have hde : d.gcd e=1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro k hkd hke
    exact (Nat.gcd_eq_one_iff.mp hc) k (Nat.dvd_trans hkd hd) (Nat.dvd_trans hke he)
  have hl := Nat.gcd_mul_lcm d e
  rw [hde,Nat.one_mul] at hl
  have hdm : d∣m := Nat.gcd_dvd_left m a
  have hem : e∣m := Nat.gcd_dvd_left m b
  have hprod : d*e∣m := by rw [←hl]; exact Nat.lcm_dvd hdm hem
  have hproda : d*e∣a*b := by
    obtain ⟨x,hx⟩ := hd
    obtain ⟨y,hy⟩ := he
    refine ⟨x*y,?_⟩
    calc
      a*b = (d*x)*b := congrArg (fun z=>z*b) hx
      _ = (d*x)*(e*y) := congrArg (fun z=>(d*x)*z) hy
      _ = d*e*(x*y) := by ac_rfl
  apply Nat.dvd_antisymm
  · exact Nat.gcd_mul_dvd_mul_gcd m a b
  · exact Nat.dvd_gcd hprod hproda

theorem gcd_coord_product (m : Nat) (ds : List Nat) (h : CoordinateOK ds) :
    m.gcd (prodNat ds)=prodNat (ds.map (Nat.gcd m)) := by
  induction ds with
  | nil => simp [prodNat]
  | cons a as ih =>
    change m.gcd (a*prodNat as)=m.gcd a*prodNat (as.map (Nat.gcd m))
    rw [gcd_coprime_product m a (prodNat as) h.2.1,ih h.2.2]

theorem divisor_coord_product (m : Nat) (ds : List Nat) (h : CoordinateOK ds) (hd : m∣prodNat ds) :
    m=prodNat (ds.map (Nat.gcd m)) := by
  rw [←gcd_coord_product m ds h,Nat.gcd_eq_left hd]

/-- Projection divisor list inherits coprimality and exact residue comprehension. -/
theorem gcd_coordinates_ok (m : Nat) (ds : List Nat) (h : CoordinateOK ds) : CoordinateOK (ds.map (Nat.gcd m)) := by
  induction ds with
  | nil => trivial
  | cons a as ih =>
    change 0<m.gcd a ∧ (m.gcd a).gcd (prodNat (as.map (Nat.gcd m)))=1 ∧ CoordinateOK (as.map (Nat.gcd m))
    have hp : 0<m.gcd a := Nat.gcd_pos_of_pos_right m h.1
    have hc : (m.gcd a).gcd (m.gcd (prodNat as))=1 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro k hka hkb
      exact (Nat.gcd_eq_one_iff.mp h.2.1) k (Nat.dvd_trans hka (Nat.gcd_dvd_right m a))
        (Nat.dvd_trans hkb (Nat.gcd_dvd_right m (prodNat as)))
    refine ⟨hp,?_,ih h.2.2⟩
    rw [←gcd_coord_product m as h.2.2]; exact hc

theorem divisor_coordinate_hit (ds : List Nat) (h : CoordinateOK ds) (m x r : Nat) (hd : m∣prodNat ds) :
    x%m=r%m ↔ coordMap (ds.map (Nat.gcd m)) x=coordMap (ds.map (Nat.gcd m)) r := by
  have he := divisor_coord_product m ds h hd
  simpa only [←he] using (mod_eq_iff_coords _ (gcd_coordinates_ok m ds h) x r)

/-- A noncoprime CRT rectangle has one representative per compatible pair. -/
theorem noncoprime_crt (a b y r : Nat) (ha : 0<a) (hb : 0<b) (hy : y<a) (hr : r<b)
    (hcompat : y%(a.gcd b)=r%(a.gcd b)) : ∃ x<a.lcm b, x%a=y ∧ x%b=r := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left b ha
  have hga : g∣a := Nat.gcd_dvd_left a b
  have hgb : g∣b := Nat.gcd_dvd_right a b
  let A:=a/g
  let B:=b/g
  have hA : a=g*A := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hga).symm
  have hB : b=g*B := by rw [Nat.mul_comm]; exact (Nat.div_mul_cancel hgb).symm
  have hApos : 0<A := Nat.div_gcd_pos_of_pos_left b ha
  have hBpos : 0<B := by
    dsimp [B,g]
    rw [Nat.gcd_comm]
    exact Nat.div_gcd_pos_of_pos_left a hb
  have hc : A.gcd B=1 := Nat.gcd_div_gcd_div_gcd_of_pos_left ha
  have hla : a.lcm b=g*A*B := by
    have hh := Nat.gcd_mul_lcm a b
    change g*a.lcm b=a*b at hh
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g*a.lcm b = a*b := hh
      _ = (g*A)*b := congrArg (fun z=>z*b) hA
      _ = (g*A)*(g*B) := congrArg (fun z=>(g*A)*z) hB
      _ = g*(g*A*B) := by ac_rfl
  have hya : y/g<A := by
    apply (Nat.div_lt_iff_lt_mul hg).2
    rw [Nat.mul_comm]; simpa [hA] using hy
  have hrb : r/g<B := by
    apply (Nat.div_lt_iff_lt_mul hg).2
    rw [Nat.mul_comm]; simpa [hB] using hr
  obtain ⟨z,hz,hzy,hzr⟩ := crt_pair A B hApos hBpos hc (y/g) (r/g) hya hrb
  let t:=y%g
  have ht : t<g := Nat.mod_lt _ hg
  let x:=g*z+t
  have hx : x<a.lcm b := by
    rw [hla]
    have hh := Nat.mul_le_mul_left g (show z+1≤A*B by omega)
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at hh
    dsimp [x]; omega
  have hmod (d z t g : Nat) (hg : 0<g) (hd : 0<d) (ht : t<g) :
      (g*z+t)%(g*d)=g*(z%d)+t := by
    have hlt : g*(z%d)+t<g*d := by
      have h1 := Nat.mod_lt z hd
      have h2 := Nat.mul_le_mul_left g (show z%d+1≤d by omega)
      rw [Nat.mul_add,Nat.mul_one] at h2
      omega
    have he : g*z+t=(g*(z%d)+t)+(g*d)*(z/d) := by
      have h0 := congrArg (fun x=>g*x+t) (Nat.mod_add_div z d)
      change g*(z%d+d*(z/d))+t=g*z+t at h0
      rw [Nat.mul_add,←Nat.mul_assoc] at h0
      omega
    rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
  refine ⟨x,hx,?_,?_⟩
  · dsimp [x,t]
    rw [hA,hmod A z (y%g) g hg hApos ht,hzy,Nat.div_add_mod]
  · dsimp [x,t]
    rw [hB,hmod B z (y%g) g hg hBpos ht,hzr,hcompat,Nat.div_add_mod]

theorem noncoprime_crt_unique (a b x y : Nat) (hx : x<a.lcm b) (hy : y<a.lcm b)
    (ha : x%a=y%a) (hb : x%b=y%b) : x=y := by
  have hd : a.lcm b∣x-y := Nat.lcm_dvd (mod_eq_dvd_sub a x y ha) (mod_eq_dvd_sub b x y hb)
  have hd' : a.lcm b∣y-x := Nat.lcm_dvd (mod_eq_dvd_sub a y x ha.symm) (mod_eq_dvd_sub b y x hb.symm)
  by_cases h : x<y
  · have := Nat.le_of_dvd (by omega : 0<y-x) hd'; omega
  · by_cases h' : y<x
    · have := Nat.le_of_dvd (by omega : 0<x-y) hd; omega
    · omega

theorem noncoprime_compatible (a b x : Nat) :
    (x%a)%(a.gcd b)=(x%b)%(a.gcd b) := by
  rw [Nat.mod_mod_of_dvd x (Nat.gcd_dvd_left a b),Nat.mod_mod_of_dvd x (Nat.gcd_dvd_right a b)]

/-- In one lcm period, living members of a class correspond bijectively to compatible base residues. -/
def classLive (Q m r : Nat) (live : Nat→Bool) : List Nat :=
  (List.range (Q.lcm m)).filter (fun x => decide (x%m=r) && live (x%Q))

def projectedLive (Q m r : Nat) (live : Nat→Bool) : List Nat :=
  (List.range Q).filter (fun y => decide (y%(Q.gcd m)=r%(Q.gcd m)) && live y)

theorem classLive_mem (Q m r x : Nat) (live : Nat→Bool) :
    x∈classLive Q m r live ↔ x<Q.lcm m ∧ x%m=r ∧ live (x%Q)=true := by
  simp [classLive,List.mem_filter,List.mem_range,Bool.and_eq_true]

theorem projectedLive_mem (Q m r y : Nat) (live : Nat→Bool) :
    y∈projectedLive Q m r live ↔ y<Q ∧ y%(Q.gcd m)=r%(Q.gcd m) ∧ live y=true := by
  simp [projectedLive,List.mem_filter,List.mem_range,Bool.and_eq_true]

theorem class_projection_perm (Q m r : Nat) (hQ : 0<Q) (hm : 0<m) (hr : r<m) (live : Nat→Bool) :
    ((classLive Q m r live).map (fun x=>x%Q)).Perm (projectedLive Q m r live) := by
  apply perm_nodup_same_mem
  · apply nodup_map_on
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
    · intro x hx y hy he
      obtain ⟨hx0,hxr,_⟩ := (classLive_mem Q m r x live).mp hx
      obtain ⟨hy0,hyr,_⟩ := (classLive_mem Q m r y live).mp hy
      exact noncoprime_crt_unique Q m x y hx0 hy0 he (hxr.trans hyr.symm)
  · exact List.Nodup.sublist List.filter_sublist List.nodup_range
  · intro y
    constructor
    · intro h
      obtain ⟨x,hx,he⟩ := List.mem_map.mp h
      obtain ⟨hx0,hxr,hl⟩ := (classLive_mem Q m r x live).mp hx
      apply (projectedLive_mem Q m r y live).mpr
      refine ⟨he ▸ Nat.mod_lt _ hQ,?_,he ▸ hl⟩
      rw [←he,←hxr]
      exact noncoprime_compatible Q m x
    · intro h
      obtain ⟨hy,hcompat,hl⟩ := (projectedLive_mem Q m r y live).mp h
      obtain ⟨x,hx,hxy,hxr⟩ := noncoprime_crt Q m y r hQ hm hy hr hcompat
      exact List.mem_map.mpr ⟨x,(classLive_mem Q m r x live).mpr ⟨hx,hxr,hxy.symm ▸ hl⟩,hxy⟩

theorem exact_projected_class_count (Q m r : Nat) (hQ : 0<Q) (hm : 0<m) (hr : r<m) (live : Nat→Bool) :
    (classLive Q m r live).length=(projectedLive Q m r live).length := by
  simpa using (class_projection_perm Q m r hQ hm hr live).length_eq

/-- Density equality, cross-multiplied: class mass = (g/m) × projected live mass. -/
theorem exact_projected_density (Q m r : Nat) (hQ : 0<Q) (hm : 0<m) (hr : r<m) (live : Nat→Bool) :
    (classLive Q m r live).length*(Q*m) = (projectedLive Q m r live).length*((Q.gcd m)*(Q.lcm m)) := by
  rw [exact_projected_class_count Q m r hQ hm hr live,Nat.gcd_mul_lcm]

/-- If a live mask depends only on L0, a chosen Q multiple of L0 represents it exactly. -/
theorem lift_live_period (L0 Q : Nat) (hd : L0∣Q) (live : Nat→Bool) (x : Nat) :
    live ((x%Q)%L0)=live (x%L0) := by rw [Nat.mod_mod_of_dvd x hd]

end EP273.Reduction
