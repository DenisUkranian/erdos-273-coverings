import OuterInnerSurvivorBridge273
namespace EP273.CliqueLLL.ActualAxes
open EP273.Reduction EP273.CliqueLLL
set_option autoImplicit false
set_option maxHeartbeats 0

/- Elementary prime grouping, adapted from the prior PrimePowerCoordinates
module into the lightweight canonical conflict dependency chain. -/

/-- Existence of a prime divisor of any integer n≥2, without a finite cutoff. -/
theorem prime_divisor_exists (n : Nat) (hn : 2≤n) : ∃ p, PrimeN p ∧ p∣n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : PrimeN n
    · exact ⟨n,hp,Nat.dvd_refl n⟩
    · have hbad : ¬ ∀ d : Nat, d∣n → d=1 ∨ d=n := fun h => hp ⟨hn,h⟩
      obtain ⟨d,hd⟩ := Classical.not_forall.mp hbad
      have hdvd : d∣n := by
        by_cases h : d∣n
        · exact h
        · exact False.elim (hd (fun h' => False.elim (h h')))
      have hd1 : d≠1 := fun h => hd (fun _ => Or.inl h)
      have hdn : d≠n := fun h => hd (fun _ => Or.inr h)
      have hdz : d≠0 := by
        intro hz
        subst d
        have hz' : n=0 := by simpa using hdvd
        omega
      have hdle : d≤n := Nat.le_of_dvd (by omega) hdvd
      have hdlt : d<n := by omega
      have hd2 : 2≤d := by omega
      obtain ⟨p,hp,hpd⟩ := ih d hdlt hd2
      exact ⟨p,hp,Nat.dvd_trans hpd hdvd⟩

/-- Strip every occurrence of p from a positive n. The exponent may be zero. -/
theorem strip_power (p n : Nat) (hp : 2≤p) (hn : 0<n) :
    ∃ e r, 0<r ∧ n=p^e*r ∧ ¬p∣r := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : p∣n
    · obtain ⟨m,hm⟩ := hd
      have hmpos : 0<m := by
        by_cases h : m=0
        · simp [h] at hm
          omega
        · omega
      have hmul : m*2 ≤ m*p := Nat.mul_le_mul_left m hp
      have hm_lt : m<n := by rw [hm,Nat.mul_comm p m]; omega
      obtain ⟨e,r,hr,hprod,hnd⟩ := ih m hm_lt hmpos
      refine ⟨e+1,r,hr,?_,hnd⟩
      rw [hm,hprod,Nat.pow_succ]
      ac_rfl
    · exact ⟨0,n,hn,by simp,hd⟩

def axisProd (fs : List (Nat×Nat)) : Nat := prodNat (fs.map (fun pe => pe.1^pe.2))

def GoodAxes (fs : List (Nat×Nat)) : Prop :=
  (∀ x∈fs, PrimeN x.1 ∧ 0<x.2) ∧ (fs.map Prod.fst).Nodup

theorem axis_prod_cons (x : Nat×Nat) (fs : List (Nat×Nat)) :
    axisProd (x::fs) = x.1^x.2 * axisProd fs := rfl

theorem axis_member_prime_dvd (fs : List (Nat×Nat)) (p : Nat)
    (h : GoodAxes fs) (hm : p∈fs.map Prod.fst) : p∣axisProd fs := by
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
  subst p
  have hxp := (h.1 x hx).2
  have hp : x.1∣x.1^x.2 := by
    cases hx2 : x.2 with
    | zero => omega
    | succ e => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  exact Nat.dvd_trans hp (coord_dvd_prod (fs.map (fun pe => pe.1^pe.2)) _ (List.mem_map.mpr ⟨x,hx,rfl⟩))

/-- Constructive-in-Prop grouping by maximal prime powers, without bounding n. -/
theorem prime_power_factorization (n : Nat) (hn : 0<n) :
    ∃ fs, GoodAxes fs ∧ axisProd fs=n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n=1
    · subst n
      exact ⟨[],by simp [GoodAxes],rfl⟩
    · have hn2 : 2≤n := by omega
      obtain ⟨p,hp,hpd⟩ := prime_divisor_exists n hn2
      obtain ⟨e,r,hr,he,hnd⟩ := strip_power p n hp.1 hn
      have hepos : 0<e := by
        by_cases h : e=0
        · simp [h] at he
          exact False.elim (hnd (he ▸ hpd))
        · omega
      have hp2 : 2≤p := hp.1
      have he1 : p≤p^e := by
        have h := Nat.pow_le_pow_right (by omega : 0<p) (show 1≤e from hepos)
        simpa using h
      have hrlt : r<n := by
        have hmul : 2*r ≤ p^e*r := Nat.mul_le_mul_right r (Nat.le_trans hp2 he1)
        omega
      obtain ⟨fs,hgood,hprod⟩ := ih r hrlt hr
      have hnot : p∉fs.map Prod.fst := by
        intro hmem
        exact hnd (hprod ▸ axis_member_prime_dvd fs p hgood hmem)
      refine ⟨(p,e)::fs,?_,?_⟩
      · constructor
        · intro y hy
          rcases List.mem_cons.mp hy with h|h
          · subst y; exact ⟨hp,hepos⟩
          · exact hgood.1 y h
        · exact List.nodup_cons.mpr ⟨hnot,hgood.2⟩
      · rw [axis_prod_cons,hprod,←he]

/-- All grouped coordinate periods are positive and pairwise coprime. -/
theorem grouped_coordinates (fs : List (Nat×Nat)) (h : GoodAxes fs) :
    CoordinateOK (fs.map (fun pe => pe.1^pe.2)) := by
  apply coordinate_ok_of_pairwise
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    have hp := (h.1 x hx).1.1
    exact Nat.pow_pos (by omega)
  · induction fs with
    | nil => simp
    | cons x xs ih =>
      have hn := List.nodup_cons.mp h.2
      have hg : GoodAxes xs := ⟨fun y hy => h.1 y (by simp [hy]),hn.2⟩
      simp only [List.map_cons,List.pairwise_cons]
      refine ⟨?_,ih hg⟩
      intro d hd
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
      have hxp := (h.1 x (by simp)).1
      have hyp := (h.1 y (by simp [hy])).1
      have hne : x.1≠y.1 := by
        intro he
        exact hn.1 (List.mem_map.mpr ⟨y,hy,he.symm⟩)
      exact distinct_prime_powers_gcd x.1 y.1 x.2 y.2 hxp hyp hne


theorem prodNat_perm (a b : List Nat) (h : a.Perm b) :
    prodNat a=prodNat b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [prodNat,ih]
  | swap x y l => simp [prodNat,Nat.mul_comm,Nat.mul_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem axes_perm (a b : List (Nat×Nat)) (h : a.Perm b) (hb : GoodAxes b) :
    GoodAxes a := by
  refine ⟨fun x hx=>hb.1 x (h.mem_iff.mp hx),?_⟩
  exact (h.map Prod.fst).nodup_iff.mpr hb.2

theorem axisProd_perm (a b : List (Nat×Nat)) (h : a.Perm b) :
    axisProd a=axisProd b :=
  prodNat_perm _ _ (h.map (fun pe=>pe.1^pe.2))

def aboveCut (cut : Nat) (pe : Nat×Nat) : Bool := decide (cut<pe.1)

/-- An arbitrary legal original family has a finite CRT axis partition
at any chosen prime cutoff. No bound on the prime values or exponents
is needed; the grouped full product is the exact common period. -/
theorem legal_period_split (xs : List Class) (hl : Legal xs) (cut : Nat) :
    ∃ outer inner : List (Nat×Nat),
      GoodAxes (outer++inner) ∧
      (∀ pe∈outer,cut<pe.1) ∧
      (∀ pe∈inner,pe.1≤cut) ∧
      axisProd (outer++inner)=period xs := by
  have hp : 0<period xs := period_pos xs (fun a ha=>allowed_pos _ (hl.2 a ha))
  obtain ⟨fs,hgood,hexact⟩ := prime_power_factorization (period xs) hp
  let outer:=fs.filter (aboveCut cut)
  let inner:=fs.filter (fun pe=> !aboveCut cut pe)
  have hperm : (outer++inner).Perm fs := List.filter_append_perm (aboveCut cut) fs
  refine ⟨outer,inner,axes_perm _ _ hperm hgood,?_,?_,(axisProd_perm _ _ hperm).trans hexact⟩
  · intro pe hp
    simpa [outer,aboveCut] using (List.mem_filter.mp hp).2
  · intro pe hp
    simpa [inner,aboveCut] using (List.mem_filter.mp hp).2

theorem grouped_dims_nodup (fs : List (Nat×Nat)) (h : GoodAxes fs) :
    (fs.map (fun pe=>pe.1^pe.2)).Nodup := by
  induction fs with
  | nil => simp
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h.2
    have hg : GoodAxes xs := ⟨fun y hy=>h.1 y (by simp [hy]),hn.2⟩
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hg⟩
    intro hm
    obtain ⟨y,hy,he⟩:=List.mem_map.mp hm
    have hxp:PrimeN x.1 := (h.1 x (by simp)).1
    have hyp:PrimeN y.1 := (hg.1 y hy).1
    have hxexp:0<x.2 := (h.1 x (by simp)).2
    have hne:x.1≠y.1 := fun heq=>hn.1 (List.mem_map.mpr ⟨y,hy,heq.symm⟩)
    have hh:=distinct_prime_powers_gcd x.1 y.1 x.2 y.2 hxp hyp hne
    rw [he,Nat.gcd_self] at hh
    have hxgt : 1<x.1^x.2 := by
      have hle : x.1 ≤ x.1^x.2 := by
        simpa using Nat.pow_le_pow_right (by have:=hxp.1; omega : 0<x.1) (show 1≤x.2 from hxexp)
      have := hxp.1
      omega
    omega

/-- Concrete canonical coordinates may be named by their distinct
prime-power dimensions. The identity dimension map then matches the
generic actual conflict input. -/
theorem legal_actual_crt_axes (xs : List Class) (hl : Legal xs) (cut : Nat) :
    ∃ coords inner : List Nat,
      coords.Nodup ∧
      (∀ d∈coords,∃ q k,PrimeN q ∧ cut<q ∧ 0<k ∧ d=q^k) ∧
      (∀ d∈inner,∃ q k,PrimeN q ∧ q≤cut ∧ 0<k ∧ d=q^k) ∧
      CoordinateOK (coords++inner) ∧
      (∀ a∈xs,a.modulus∣prodNat (coords++inner)) := by
  obtain ⟨outer,inner,hgood,ho,hi,hprod⟩ := legal_period_split xs hl cut
  let coords := outer.map (fun pe=>pe.1^pe.2)
  let ids := inner.map (fun pe=>pe.1^pe.2)
  have hond : GoodAxes outer := ⟨fun x hx=>hgood.1 x (List.mem_append.mpr (Or.inl hx)),
    by have h:=hgood.2; rw [List.map_append] at h; exact h.sublist (List.sublist_append_left _ _)⟩
  refine ⟨coords,ids,grouped_dims_nodup outer hond,?_,?_,?_,?_⟩
  · intro d hd
    obtain ⟨pe,hpe,rfl⟩:=List.mem_map.mp hd
    exact ⟨pe.1,pe.2,(hond.1 pe hpe).1,ho pe hpe,(hond.1 pe hpe).2,rfl⟩
  · intro d hd
    obtain ⟨pe,hpe,rfl⟩:=List.mem_map.mp hd
    have hpe' := hgood.1 pe (List.mem_append.mpr (Or.inr hpe))
    exact ⟨pe.1,pe.2,hpe'.1,hi pe hpe,hpe'.2,rfl⟩
  · simpa [coords,ids,List.map_append] using grouped_coordinates (outer++inner) hgood
  · intro a ha
    have hh : prodNat (coords++ids)=period xs := by
      simpa [coords,ids,axisProd,List.map_append] using hprod
    rw [hh]
    exact modulus_dvd_period xs a ha

#print axioms prime_power_factorization
#print axioms legal_period_split
#print axioms legal_actual_crt_axes
end EP273.CliqueLLL.ActualAxes

namespace EP273.CliqueLLL
open EP273.Reduction EP273.CliqueLLL.ActualAxes
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Fixed cutoff (e.g. 29), with every original modulus dividing
the full product and all coordinates on the specified side of the cut. -/
def ExactCutAxes (xs : List Class) (cut : Nat) (coords inner : List Nat) : Prop :=
  coords.Nodup ∧
  (∀ d∈coords,∃ q k,PrimeN q ∧ cut<q ∧ 0<k ∧ d=q^k) ∧
  (∀ d∈inner,∃ q k,PrimeN q ∧ q≤cut ∧ 0<k ∧ d=q^k) ∧
  CoordinateOK (coords++inner) ∧
  (∀ a∈xs,a.modulus∣prodNat (coords++inner))

/-- Concrete missing mathematical obligation, tied to the fixed-cut
inner survivor and all exterior coordinates of the original family.
Using an arbitrary full-period fixed point is not permitted by this
formulation unless no exterior prime occurs. -/
def CutNumericObligation (cut : Nat) : Prop :=
  ∀ xs : List Class,Legal xs →
    ∀ coords inner : List Nat,ExactCutAxes xs cut coords inner →
      ∃ n : Nat,
        (∀ a∈xs,a.modulus∣prodNat inner→¬ Hits a n) ∧
        ∃ A : ActualConflictInput xs,
          A.coords=coords ∧ A.dim=(fun d=>d) ∧
          A.fixed=innerPointSlots inner n

/-- If the fixed-cut numerical obligation is proved, all structural and
survivor decoding steps are already verified by these Lean sources. -/
theorem original_from_fixed_cut_numeric (cut : Nat) (H : CutNumericObligation cut) :
    ∀ xs : List Class,Legal xs→¬ IntCover xs := by
  intro xs hl
  obtain ⟨coords,inner,haxes⟩ := legal_actual_crt_axes xs hl cut
  obtain ⟨_,_,A,_,_,_⟩ := H xs hl coords inner haxes
  exact actual_conflict_input_excludes xs A

theorem original_from_cut29_numeric (H : CutNumericObligation 29) :
    ∀ xs : List Class,Legal xs→¬ IntCover xs :=
  original_from_fixed_cut_numeric 29 H

#print axioms original_from_fixed_cut_numeric
#print axioms original_from_cut29_numeric
end EP273.CliqueLLL
