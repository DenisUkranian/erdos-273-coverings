import Period
namespace EP273
set_option maxHeartbeats 4000000

def used (a : RS) (h m : Nat) :=
  (alive a h).filter (fun x => decide (x%m = a m%m))

theorem discountedFull (a : RS) (h m : Nat) (pos : 0<m) (dv : m ∣ 5040*h)
    (r period n : Nat) (lt : r < period) (full : period*n=5040*h)
    (hit : ∀ j : Nat, (r+period*j)%m=a m%m)
    (old : ∀ j : Nat, clear a (r+period*j)=false) :
    (used a h m).length + n ≤ fee (5040*h) m := by
  let f := fun j => r+period*j
  let t := (List.range (n)).map f
  have pp : 0 < period := by omega
  have nt : t.Nodup := by
    apply ndMap _ List.nodup_range
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left pp (Nat.add_left_cancel e)
  have nd : (used a h m ++ t).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨(List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist,nt,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true ((old j).symm.trans (List.mem_filter.mp (List.mem_filter.mp hx).1).2)
  have z := unionFee a [m] _ (5040*h) nd (by
    intro x hx
    rcases List.mem_append.mp hx with g|g
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp g).1).1
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp g
      have le := Nat.mul_le_mul_left period (List.mem_range.mp hj)
      rw [Nat.mul_succ,full] at le
      unfold f
      omega) (by simpa using pos) (by simpa using dv) (by
    intro x hx
    refine ⟨m,by simp,?_⟩
    rcases List.mem_append.mp hx with g|g
    · exact of_decide_eq_true (List.mem_filter.mp g).2
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp g
      exact hit j)
  simpa only [t,wt,List.length_append,List.length_map,List.length_range,Nat.add_zero] using z

theorem discounted (a : RS) (h m : Nat) (pos : 0<m) (dv : m ∣ 5040)
    (r period n : Nat) (lt : r < period) (full : period*n=5040)
    (hit : ∀ j : Nat, (r+period*j)%m=a m%m)
    (old : ∀ j : Nat, clear a (r+period*j)=false) :
    (used a h m).length + n*h ≤ fee (5040*h) m := by
  apply discountedFull a h m pos (Nat.dvd_trans dv (Nat.dvd_mul_right 5040 h))
    r period (n*h) lt _ hit old
  rw [← Nat.mul_assoc, full]

theorem already (a : RS) (x m : Nat) (hm : m ∈ headMods) (e : x%m=a m%m) :
    clear a x=false := by
  cases h : clear a x with
  | false => rfl
  | true => exact ((of_decide_eq_true (List.all_eq_true.mp h m hm)) e).elim

namespace RowProof

def cycleOK (m n d k : Nat) :=
  (List.range n).all fun u => (List.range n).all fun v =>
    decide (u%d ≠ v%d) || (List.range k).any fun j => decide ((u+m*j)%n=v)

theorem cycle {m n d k : Nat} (hn : 0<n) (dv : d ∣ n) (test : cycleOK m n d k = true)
    (r b : Nat) (eq : r%d=b%d) : ∃ j < k, (r+m*j)%n=b%n := by
  have a := List.all_eq_true.mp test (r%n) (List.mem_range.mpr (Nat.mod_lt r hn))
  have t := List.all_eq_true.mp a (b%n) (List.mem_range.mpr (Nat.mod_lt b hn))
  simp only [Nat.mod_mod_of_dvd _ dv,eq,ne_eq,not_true_eq_false,decide_false,
    Bool.false_or] at t
  obtain ⟨j,hj,g⟩ := List.any_eq_true.mp t
  exact ⟨j,List.mem_range.mp hj,by simpa only [Nat.mod_add_mod] using of_decide_eq_true g⟩

theorem save (a : RS) (h m n d k count : Nat) (hm : 0<m) (hn : 0<n)
    (live : n ∈ headMods) (dv : d ∣ n) (per : n ∣ m*k) (full : m*k*count=5040)
    (test : cycleOK m n d k = true) (side : (a m%m)%d=a n%d) :
    (used a h m).length + count*h ≤ fee (5040*h) m := by
  obtain ⟨j,hj,g⟩ := cycle hn dv test (a m%m) (a n) side
  have f : m ∣ m*k := Nat.dvd_mul_right _ _
  have l : a m%m+m*j < m*k := by
    have t := Nat.mul_le_mul_left m hj
    rw [Nat.mul_succ] at t
    have u := Nat.mod_lt (a m) hm
    omega
  apply discounted a h m hm (full ▸ Nat.dvd_trans f (Nat.dvd_mul_right (m*k) count))
      (a m%m+m*j) (m*k) count l full
  · intro i
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans f (Nat.dvd_mul_right _ i)),
      Nat.add_zero, Nat.mod_mod, Nat.add_mul_mod_self_left,Nat.mod_mod]
  · intro i
    apply already a _ n live
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans per (Nat.dvd_mul_right _ i)),
      Nat.add_zero, Nat.mod_mod, g]

theorem opposite (x y z t : Nat) (u : x%2 ≠ y%2) (v : x%2 ≠ z%2) (w : x%2 ≠ t%2)
    (a : y%4 ≠ z%4) (b : t%4 ≠ y%4) : t%4 = z%4 := by omega

end RowProof

theorem save70 (a : RS) (h : Nat) (opp : a 6%2 ≠ a 4%2) :
    (used a h 70).length + 24*h ≤ fee (5040*h) 70 := by
  by_cases e : (a 70%70)%2 = a 6%2
  · exact RowProof.save a h 70 6 2 3 24 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) e
  have v := RowProof.save a h 70 4 2 2 36 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
  omega

theorem save28 (a : RS) (h : Nat) (opp : a 6%2 ≠ a 4%2)
    (other : a 6%2 ≠ a 12%2) (diff : a 4%4 ≠ a 12%4) :
    (used a h 28).length + 60*h ≤ fee (5040*h) 28 := by
  by_cases e : (a 28%28)%2 = a 6%2
  · exact RowProof.save a h 28 6 2 3 60 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) e
  by_cases f : (a 28%28)%4 = a 4%4
  · exact RowProof.save a h 28 4 4 3 60 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) f
  exact RowProof.save a h 28 12 4 3 60 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (RowProof.opposite _ _ _ _ opp other (Ne.symm e) diff f)

/-- If the class modulo 12 lies inside the class modulo 4, moving
it inside the class modulo 6 leaves the set of survivors unchanged. -/
theorem redundant (a : RS) (h : Nat) (eq : a 4%4=a 12%4) (opp : a 6%2 ≠ a 4%2) :
    1553*h ≤ (alive a h).length := by
  let b : RS := fun k => if k=12 then a 6 else a k
  have l := periodQuota b h
  have e : quota b = 1553 := by simp [quota,target,flag,b,opp]
  rw [e] at l
  refine Nat.le_trans l (lenSub _ _ (List.nodup_range.sublist List.filter_sublist) ?_)
  intro x hx
  obtain ⟨hx,g⟩ := List.mem_filter.mp hx
  refine List.mem_filter.mpr ⟨hx,List.all_eq_true.mpr ?_⟩
  intro m hm
  by_cases p : m = 12
  · subst m
    have z := of_decide_eq_true (List.all_eq_true.mp g 4 (by decide))
    simp only [b,show ¬4=12 by decide,if_false] at z
    apply decide_eq_true
    intro ex
    have q := congrArg (· % 4) ex
    simp only [Nat.mod_mod_of_dvd _ (show 4 ∣ 12 by decide)] at q
    exact z (q.trans eq.symm)
  · simpa [b,p] using List.all_eq_true.mp g m hm

theorem basicCharge (a : RS) (h m : Nat) (hm : 0<m) (dv : m ∣ 5040) :
    (used a h m).length ≤ fee (5040*h) m := by
  have z := unionFee a [m] (used a h m) (5040*h)
    ((List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
    (by simpa using hm) (by simpa using Nat.dvd_trans dv (Nat.dvd_mul_right 5040 h))
    (fun x hx => ⟨m,by simp, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
  simpa only [wt,Nat.add_zero] using z

/-- Joint estimate in units of 1/5040. -/
theorem afterOverlap (a : RS) (h : Nat) :
    1577*h + (used a h 28).length + (used a h 70).length ≤
    (alive a h).length + fee (5040*h) 28 + fee (5040*h) 70 := by
  have p := periodQuota a h
  have m := basicCharge a h 28 (by decide) (by decide)
  have n := basicCharge a h 70 (by decide) (by decide)
  by_cases e : a 6%2=a 4%2
  · simp [quota,target,flag,e] at p
    omega
  have l := save70 a h e
  by_cases g : a 6%2=a 12%2
  · simp [quota,target,flag,e] at p
    simp only [g,decide_true,if_true] at p
    omega
  by_cases w : a 4%4=a 12%4
  · have z := redundant a h w e
    omega
  have t := save28 a h e g w
  simp [quota,target,flag,e,g] at p
  omega
end EP273
