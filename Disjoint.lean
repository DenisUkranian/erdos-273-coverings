import Cover24
/-! Two disjoint progressions inside a class. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def oldHits (a : RS) (h m n : Nat) (s : List Nat) :=
  s.Nodup ∧ ∀ x ∈ s, x < 5040*h ∧ x%m=a m%m ∧ x%n=a n%n

private theorem makeHits (a : RS) (h m n k d : Nat) (hm : 0<m) (hn : 0<n)
    (dv : 2 ∣ n) (per : n ∣ m*k) (full : m*k*d=5040)
    (test : cycleOK m n 2 k = true) (side : (a m%m)%2=a n%2) :
    ∃ s, oldHits a h m n s ∧ s.length=d*h := by
  obtain ⟨j,hj,g⟩ := cycle hn dv test (a m%m) (a n) side
  let f := fun i => a m%m+m*j+m*k*i
  refine ⟨(List.range (d*h)).map f,⟨?_,?_⟩,by simp⟩
  · apply ndMap _ List.nodup_range
    intro i _ t _ e
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm (show 0<k by omega)) (Nat.add_left_cancel e)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  unfold f
  refine ⟨?_,?_,?_⟩
  · have u := Nat.mul_le_mul_left (m*k) (List.mem_range.mp hi)
    rw [Nat.mul_succ,← Nat.mul_assoc (m*k) d,full] at u
    have v := Nat.mul_le_mul_left m hj
    rw [Nat.mul_succ] at v
    have := Nat.mod_lt (a m) hm
    omega
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
      (Nat.dvd_mul_right m k) (Nat.dvd_mul_right _ i)), Nat.add_zero,
      Nat.mod_mod, Nat.add_mul_mod_self_left, Nat.mod_mod]
  · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans per (Nat.dvd_mul_right _ i)),
      Nat.add_zero, Nat.mod_mod,g]

private theorem both (a : RS) (h m d e : Nat) (hm : 0<m)
    (u : 6 ∣ m*3) (v : 18 ∣ m*9) (ds : m*3*d=5040) (es : m*9*e=5040)
    (s : cycleOK m 6 2 3 = true) (t : cycleOK m 18 2 9 = true)
    (sep : a 6%6 ≠ a 18%6) (side : a 6%2 = a 18%2) (hit : (a m%m)%2=a 6%2) :
    (used a h m).length + (d+e)*h ≤ fee (5040*h) m := by
  obtain ⟨f,⟨nf,hf⟩,lf⟩ := makeHits a h m 6 3 d hm (by decide) (by decide) u ds s hit
  obtain ⟨g,⟨ng,hg⟩,lg⟩ := makeHits a h m 18 9 e hm (by decide) (by decide) v es t (hit.trans side)
  have nd : (f ++ g).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨nf,ng,?_⟩
    intro i hi j hj eq
    have a1 := (hf i hi).2.2
    have a2 := (hg j hj).2.2
    omega
  have dead (x : Nat) (hx : x ∈ f ++ g) :
      x < 5040*h ∧ x%m=a m%m ∧ clear a x=false := by
    rcases List.mem_append.mp hx with b|b
    · obtain ⟨i,j,k⟩ := hf x b
      exact ⟨i,j,already a x 6 (by decide) k⟩
    · obtain ⟨i,j,k⟩ := hg x b
      exact ⟨i,j,already a x 18 (by decide) k⟩
  have n : (used a h m ++ (f ++ g)).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨(List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist,nd,?_⟩
    intro x hx y hy eq
    subst y
    exact Bool.false_ne_true ((dead x hy).2.2.symm.trans (List.mem_filter.mp (List.mem_filter.mp hx).1).2)
  have md : m ∣ 5040 := ds ▸ Nat.dvd_trans (Nat.dvd_mul_right m 3) (Nat.dvd_mul_right _ d)
  have z := unionFee a [m] _ (5040*h) n (by
    intro x hx
    rcases List.mem_append.mp hx with b|b
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp b).1).1
    · exact (dead _ b).1) (by simpa using hm)
    (by simpa using Nat.dvd_trans md (Nat.dvd_mul_right 5040 h)) (by
    intro x hx
    refine ⟨m,by simp,?_⟩
    rcases List.mem_append.mp hx with b|b
    · exact of_decide_eq_true (List.mem_filter.mp b).2
    · exact (dead _ b).2.1)
  simpa only [wt,List.length_append,lf,lg,Nat.add_mul,Nat.add_zero] using z

theorem joint28 (a : RS) (h : Nat) (A : a 6%2 ≠ a 4%2) (B : a 6%2 ≠ a 10%2)
    (C : a 6%2 ≠ a 16%2) (E : a 6%2 = a 18%2) (q : a 4%4 ≠ a 16%4)
    (sep : a 6%6 ≠ a 18%6) :
    (used a h 28).length + 72*h ≤ fee (5040*h) 28 := by
  by_cases e : (a 28%28)%2 = a 6%2
  · have v := both a h 28 60 20 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) sep E e
    omega
  by_cases f : (a 28%28)%4 = a 4%4
  · have v := save a h 28 4 4 1 180 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) f
    omega
  exact shared28 a h (opposite _ _ _ _ A C (Ne.symm e) q f) (by omega)

theorem joint70 (a : RS) (h : Nat) (A : a 6%2 ≠ a 4%2) (E : a 6%2 = a 18%2)
    (sep : a 6%6 ≠ a 18%6) :
    (used a h 70).length + 32*h ≤ fee (5040*h) 70 := by
  by_cases e : (a 70%70)%2 = a 6%2
  · exact both a h 70 24 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) sep E e
  have v := save a h 70 4 2 2 36 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
  omega

theorem fifth126 (a : RS) (h : Nat) (A : a 6%2 ≠ a 4%2) (B : a 6%2 = a 10%2) :
    (used a h 126).length + 8*h ≤ fee (5040*h) 126 := by
  by_cases e : (a 126%126)%2 = a 6%2
  · exact save a h 126 10 2 5 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (e.trans B)
  have v := save a h 126 4 2 2 20 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
  omega

def move18 (a : RS) (m : Nat) :=
  if m=18 ∧ a 6%6 = a 18%6 then a 18+2 else a m

theorem separate18 (a : RS) : move18 a 6%6 ≠ move18 a 18%6 := by
  simp [move18]
  split <;> omega

def pad6 (l : List Nat) := if 6 ∈ l then l else 6::l

theorem less18 (a : RS) (l : List Nat) (L : Nat) :
    missed (move18 a) (pad6 l) L ≤ missed a l L := by
  have six : 6 ∈ pad6 l := by unfold pad6; split <;> simp_all
  have incl (m : Nat) (hm : m ∈ l) : m ∈ pad6 l := by unfold pad6; split <;> simp_all
  apply lenSub _ _ (List.nodup_range.sublist List.filter_sublist)
  intro x hx
  obtain ⟨h,g⟩ := List.mem_filter.mp hx
  refine List.mem_filter.mpr ⟨h,List.all_eq_true.mpr ?_⟩
  intro m hm
  have z := of_decide_eq_true (List.all_eq_true.mp g 6 six)
  have w := of_decide_eq_true (List.all_eq_true.mp g m (incl m hm))
  apply decide_eq_true
  simp [move18] at z
  unfold move18 at w
  split at w
  · rename_i p
    obtain ⟨rfl,k⟩ := p
    omega
  exact w

end EP273.RowProof
