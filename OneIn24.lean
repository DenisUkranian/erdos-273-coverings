import ExtraSavings

/-! Sharper intersection counts for the two lowest scores in the
six-row certificate. There is no input from an external enumeration. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

private def offset (j : Nat) := if j < 5 then 4*j else 5*(j-4)

private theorem offset_inj (j k : Nat) (hj : j<8) (hk : k<8)
    (h : offset j = offset k) : j=k := by
  unfold offset at h
  split at h <;> split at h <;> omega

private theorem offset_lt (j : Nat) (hj : j<8) : offset j < 20 := by
  unfold offset
  split <;> omega

private def index (u j : Nat) := ((u+offset (j%8))%20) + 20*(j/8)

private theorem index_inj (u j k : Nat) (h : index u j = index u k) : j=k := by
  have a := offset_lt (j%8) (by omega)
  have b := offset_lt (k%8) (by omega)
  unfold index at h
  have eq : offset (j%8) = offset (k%8) := by omega
  have t := offset_inj _ _ (by omega) (by omega) eq
  omega

/-- If a 28-class agrees with 16 modulo four and with 10 modulo two,
five of every twenty positions lie in 16 and four in 10, with one common hit. -/
theorem shared28 (a : RS) (h : Nat) (same : (a 28%28)%4 = a 16%4)
    (side : (a 28%28)%2 = a 10%2) :
    (used a h 28).length + 72*h ≤ fee (5040*h) 28 := by
  let r := a 28%28
  obtain ⟨x,hx,ex⟩ := cycle (m:=28) (n:=16) (d:=4) (k:=4)
    (by decide) (by decide) (by decide +kernel) r (a 16) same
  obtain ⟨y,hy,ey⟩ := cycle (m:=28) (n:=10) (d:=2) (k:=5)
    (by decide) (by decide) (by decide +kernel) r (a 10) side
  let u := 5*x+16*y
  let f := fun j => r+28*index u j
  let t := (List.range (72*h)).map f
  have nt : t.Nodup := by
    apply ndMap _ List.nodup_range
    intro i _ j _ e
    exact index_inj u i j (Nat.eq_of_mul_eq_mul_left (by decide : 0<28)
      (Nat.add_left_cancel e))
  have dead (j : Nat) : clear a (f j) = false := by
    unfold f index u offset
    split
    · exact already a _ 16 (by decide) (by omega)
    · exact already a _ 10 (by decide) (by omega)
  have nd : (used a h 28 ++ t).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨(List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist,nt,?_⟩
    intro i hi j hj eq
    subst j
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    exact Bool.false_ne_true ((dead k).symm.trans (List.mem_filter.mp (List.mem_filter.mp hi).1).2)
  have z := unionFee a [28] _ (5040*h) nd (by
    intro i hi
    rcases List.mem_append.mp hi with g|g
    · exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp g).1).1
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp g
      have lt := List.mem_range.mp hj
      unfold f index r
      omega) (by simp) (by simp; exact Nat.dvd_trans (by decide : 28 ∣ 5040) (Nat.dvd_mul_right _ _)) (by
    intro i hi
    refine ⟨28,by simp,?_⟩
    rcases List.mem_append.mp hi with g|g
    · exact of_decide_eq_true (List.mem_filter.mp g).2
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp g
      unfold f r
      omega)
  simpa only [t,wt,List.length_append,List.length_map,List.length_range,Nat.add_zero] using z

theorem third28 (a : RS) (h : Nat) (A : a 6%2 ≠ a 4%2) (B : a 6%2 ≠ a 10%2)
    (C : a 6%2 ≠ a 16%2) (q : a 4%4 ≠ a 16%4) :
    (used a h 28).length + 60*h ≤ fee (5040*h) 28 := by
  by_cases e : (a 28%28)%2 = a 6%2
  · exact save a h 28 6 2 3 60 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) e
  by_cases f : (a 28%28)%4 = a 4%4
  · have v := save a h 28 4 4 1 180 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) f
    omega
  have v := shared28 a h (opposite _ _ _ _ A C (Ne.symm e) q f) (by omega)
  omega

theorem fifth36 (a : RS) (h : Nat) (A : a 6%2 ≠ a 4%2) (B : a 6%2 = a 10%2)
    (C : a 6%2 ≠ a 16%2) (q : a 4%4 ≠ a 16%4) :
    (used a h 36).length + 28*h ≤ fee (5040*h) 36 := by
  by_cases e : (a 36%36)%2 = a 6%2
  · exact save a h 36 10 2 5 28 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (e.trans B)
  by_cases f : (a 36%36)%4 = a 4%4
  · have v := save a h 36 4 4 1 140 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) f
    omega
  have v := save a h 36 16 4 4 35 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (opposite _ _ _ _ A C (Ne.symm e) q f)
  omega

theorem fifths (a : RS) (b : Nat) (B : a 6%2 ≠ a 10%2) :
    (used a (b*10000000) 256).length + 39375000*b ≤ fee (size b) 256 ∧
    (used a (b*10000000) 448).length + 22500000*b ≤ fee (size b) 448 := by
  constructor
  · by_cases e : (a 256%256)%2 = a 6%2
    · have v := saveAt a b 256 6 2 3 65625000 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel) e
      omega
    exact saveAt a b 256 10 2 5 39375000 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
  · by_cases e : (a 448%448)%2 = a 6%2
    · have v := saveAt a b 448 6 2 3 37500000 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide +kernel) e
      omega
    exact saveAt a b 448 10 2 5 22500000 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by omega)

theorem extraBoth (a : RS) (b : Nat) (A : a 6%2 ≠ a 4%2) (B : a 6%2 ≠ a 10%2)
    (C : a 6%2 ≠ a 16%2) (q : a 4%4 ≠ a 16%4) :
    273075000*b + wt extra (fun m => (used a (b*10000000) m).length) ≤
      wt extra (fee (size b)) := by
  obtain ⟨s256,s448⟩ := fifths a b B
  have s250 := even250 a b A
  have s100 := saving a b 100 126000000 4 16 168000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A C q
  have s700 := saving a b 700 18000000 4 16 24000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A C q
  have h280 := unrestricted a b 280 (by decide) (by decide)
  have h400 := unrestricted a b 400 (by decide) (by decide)
  have h640 := unrestricted a b 640 (by decide) (by decide)
  simp only [extra,wt]
  omega

end EP273.RowProof
