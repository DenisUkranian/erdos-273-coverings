import ProfileDensity

/-! Extra intersections at the full period 5040 * 10^7 * b. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def extra := [100,250,256,280,400,448,640,700]

theorem extraOK (m : Nat) (hm : m ∈ extra) : smooth m ∧ outside m := by
  have test : extra.all (fun k => decide (4 ≤ k) &&
      (List.range (k+1)).all (fun d => decide (d ≤ 1 ∨ (k+1)%d ≠ 0))) = true := by decide +kernel
  have both := List.all_eq_true.mp test m hm
  simp only [Bool.and_eq_true] at both
  obtain ⟨h,g⟩ := both
  have v := of_decide_eq_true h
  have e : eligible m := by
    refine ⟨v,by omega,?_⟩
    intro d hd dv
    have le := Nat.le_of_dvd (Nat.succ_pos m) dv
    by_cases lt : d < m+1
    · have u := of_decide_eq_true (List.all_eq_true.mp g d (List.mem_range.mpr lt))
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    · omega
  refine ⟨?_,e,?_⟩ <;> simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,0,2,0,rfl⟩
    · exact ⟨0,0,3,0,rfl⟩
    · exact ⟨7,0,0,0,rfl⟩
    · exact ⟨2,0,1,1,rfl⟩
    · exact ⟨3,0,2,0,rfl⟩
    · exact ⟨5,0,0,1,rfl⟩
    · exact ⟨6,0,1,0,rfl⟩
    · exact ⟨1,0,2,1,rfl⟩
  · rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem saveAt (a : RS) (b m n d k count : Nat) (hm : 0<m) (hn : 0<n)
    (live : n ∈ headMods) (dv : d ∣ n) (per : n ∣ m*k) (full : m*k*count=50400000000)
    (test : cycleOK m n d k = true) (side : (a m%m)%d=a n%d) :
    (used a (b*10000000) m).length + count*b ≤ fee (size b) m := by
  obtain ⟨j,hj,g⟩ := cycle hn dv test (a m%m) (a n) side
  have f : m ∣ m*k := Nat.dvd_mul_right _ _
  have l : a m%m+m*j < m*k := by
    have t := Nat.mul_le_mul_left m hj
    rw [Nat.mul_succ] at t
    have u := Nat.mod_lt (a m) hm
    omega
  have mul : m*k*(count*b) = size b := by
    rw [← Nat.mul_assoc,full]
    unfold size
    omega
  apply discountedFull a (b*10000000) m hm
    (show m ∣ size b from mul ▸ Nat.dvd_trans f (Nat.dvd_mul_right _ _))
    (a m%m+m*j) (m*k) (count*b) l mul
  · intro i
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans f (Nat.dvd_mul_right _ i)),
      Nat.add_zero, Nat.mod_mod, Nat.add_mul_mod_self_left,Nat.mod_mod]
  · intro i
    apply already a _ n live
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans per (Nat.dvd_mul_right _ i)),
      Nat.add_zero, Nat.mod_mod, g]


theorem saving (a : RS) (b m n k d u : Nat)
    (hm : 0<m) (hd : d=12 ∨ d=16) (per : d ∣ m*k)
    (s : m*3*u=50400000000) (big : n ≤ u) (t : m*k*n=50400000000)
    (six : cycleOK m 6 2 3 = true) (div : 6 ∣ m*3)
    (four : cycleOK m 4 4 k = true) (more : cycleOK m d 4 k = true)
    (opp : a 6%2 ≠ a 4%2) (side : a 6%2 ≠ a d%2) (dif : a 4%4 ≠ a d%4) :
    (used a (b*10000000) m).length + n*b ≤ fee (size b) m := by
  let r := a m%m
  by_cases e : r%2 = a 6%2
  · have v := saveAt a b m 6 2 3 u hm (by decide) (by decide) (by decide) div s six e
    have j := Nat.mul_le_mul_right b big
    omega
  have dv : 4 ∣ d := by rcases hd with rfl | rfl <;> decide
  by_cases f : r%4 = a 4%4
  · exact saveAt a b m 4 4 k n hm (by decide) (by decide) (by decide)
      (Nat.dvd_trans dv per) t four f
  exact saveAt a b m d 4 k n hm (by omega) (by rcases hd with rfl | rfl <;> decide)
    dv per t more (opposite _ _ _ _ opp side (Ne.symm e) dif f)

theorem even250 (a : RS) (b : Nat) (opp : a 6%2 ≠ a 4%2) :
    (used a (b*10000000) 250).length + 67200000*b ≤ fee (size b) 250 := by
  by_cases e : (a 250%250)%2 = a 6%2
  · exact saveAt a b 250 6 2 3 67200000 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) e
  have v := saveAt a b 250 4 2 2 100800000 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (by omega)
  omega


def bonus (o c d : Bool) :=
  if o then 0 else if !d then 490575000 else if !c then 211200000 else 67200000

def gain (a : RS) := bonus (flag (a 6) (a 4) 2) (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2)

theorem unrestricted (a : RS) (b m : Nat) (hm : 0<m) (dv : m ∣ 50400000000) :
    (used a (b*10000000) m).length ≤ fee (size b) m := by
  have full : 50400000000*b = size b := by unfold size; omega
  have k : m ∣ size b := full ▸ Nat.dvd_trans dv (Nat.dvd_mul_right _ _)
  have z := unionFee a [m] (used a (b*10000000) m) (size b)
    ((List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
    (by simpa using hm) (by simpa using k)
    (fun x hx => ⟨m,by simp, of_decide_eq_true (List.mem_filter.mp hx).2⟩)
  simpa only [wt,Nat.add_zero] using z

theorem eight (a : RS) (b : Nat) (p : a 4%4 ≠ a 12%4) (q : a 4%4 ≠ a 16%4) :
    gain a * b + wt extra (fun m => (used a (b*10000000) m).length) ≤
      wt extra (fee (size b)) := by
  have h100 := unrestricted a b 100 (by decide) (by decide)
  have h250 := unrestricted a b 250 (by decide) (by decide)
  have h256 := unrestricted a b 256 (by decide) (by decide)
  have h280 := unrestricted a b 280 (by decide) (by decide)
  have h400 := unrestricted a b 400 (by decide) (by decide)
  have h448 := unrestricted a b 448 (by decide) (by decide)
  have h640 := unrestricted a b 640 (by decide) (by decide)
  have h700 := unrestricted a b 700 (by decide) (by decide)

  simp only [extra,wt,gain,bonus,flag,decide_eq_true_eq]
  by_cases A : a 6%2 = a 4%2
  · simp only [if_pos A]
    omega
  have s250 := even250 a b A
  by_cases D : a 6%2 = a 12%2
  · simp only [if_neg A,decide_eq_true D,decide_true,Bool.not_true, Bool.false_eq_true,if_false]
    by_cases C : a 6%2 = a 16%2
    · simp only [decide_eq_true C,decide_true,Bool.not_true, Bool.false_eq_true,if_false]
      omega
    simp only [decide_eq_false C,Bool.not_false,if_true]
    have s100 := saving a b 100 126000000 4 16 168000000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A C q
    have s700 := saving a b 700 18000000 4 16 24000000
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A C q
    omega
  simp only [if_neg A,decide_eq_false D,Bool.not_false,if_true]
  have s100 := saving a b 100 168000000 3 12 168000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  have s256 := saving a b 256 65625000 3 12 65625000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  have s280 := saving a b 280 60000000 3 12 60000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  have s400 := saving a b 400 42000000 3 12 42000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  have s448 := saving a b 448 37500000 3 12 37500000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  have s640 := saving a b 640 26250000 3 12 26250000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  have s700 := saving a b 700 24000000 3 12 24000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) A D p
  omega

def combined := special ++ extra

theorem tight (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) :
    ((award (price a)+credit a)*10000000 + gain a)*b ≤
      missed a l (size b) + 2915255*(5040*b) := by
  have stable : ∀ m ∈ combined, shift a m = a m := by
    intro m j
    have t : m ≠ 12 ∧ m ≠ 16 := by
      exact of_decide_eq_true (List.all_eq_true.mp
        (show combined.all (fun x => decide (x ≠ 12 ∧ x ≠ 16)) = true from by decide) m j)
    simp [shift,t]
  have e : gain (shift a) = gain a := by
    have eq (m : Nat) : flag (shift a 6) (shift a m) 2 = flag (a 6) (a m) 2 := by
      simp only [flag,shift]
      split <;> split <;> simp <;> omega
    simp only [gain,eq]
  have p : shift a 4%4 ≠ shift a 12%4 := by simp [shift]; split <;> omega
  have q : shift a 4%4 ≠ shift a 16%4 := by simp [shift]; split <;> omega
  have x := four (shift a) (b*10000000) p q
  have y := eight (shift a) b p q
  rw [(keeps a).2] at x
  rw [e] at y
  have pay : (credit a * (b*10000000) + gain a*b) +
      wt combined (fun m => (used (shift a) (b*10000000) m).length) ≤ wt combined (fee (size b)) := by
    unfold combined size at *
    rw [wtApp,wtApp]
    omega
  have h := chargeFlex combined l a (b*10000000) _ stable pay
    (fun m hm => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1.1) div
  have allOK (m : Nat) (hm : m ∈ combined) : smooth m ∧ outside m := by
    rcases List.mem_append.mp hm with v|v
    · exact allowed m v
    · exact extraOK m v
  obtain ⟨n,v⟩ := padFlex combined l (by decide) allOK nd ok
  have t := tailBound _ (5040*b) n v
  rw [Nat.mul_assoc 5040 b 10000000] at t
  rw [Nat.add_mul,Nat.mul_assoc, Nat.mul_comm 10000000 b,Nat.add_mul]
  unfold size
  omega

def pointsFor (A B C D E : Bool) :=
  (award (rates A B C D E) + rebate A B C D)*10000000 + bonus A C D

def score (a : RS) := (award (price a)+credit a)*10000000 + gain a

theorem allScores (a : RS) :
    16591200000 ≤ score a ∧
    (Profiles.profile a ∈ Profiles.pair → 19680575000 ≤ score a) ∧
    (Profiles.profile a = 121111 → 20020575000 ≤ score a) ∧
    (Profiles.profile a ∈ Profiles.outer ++ Profiles.pair → 19620000000 ≤ score a) := by
  have t : ∀ A B C D E : Bool,
      let p := Profiles.code A (B == A) (D == A) (C == A) (E == A)
      let z := pointsFor A B C D E
      16591200000 ≤ z ∧ (p ∈ Profiles.pair → 19680575000 ≤ z) ∧
        (p = 121111 → 20020575000 ≤ z) ∧
        (p ∈ Profiles.outer ++ Profiles.pair → 19620000000 ≤ z) := by decide +kernel
  have flip (x y : Nat) : flag x y 2 = flag y x 2 := by simp [flag,eq_comm]
  have k (m : Nat) : (flag (a 6) (a m) 2 == flag (a 6) (a 4) 2) = flag (a m) (a 4) 2 := by
    rw [flip (a 6) (a m),eqbit]
  simpa only [k] using t (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2)
    (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2) (flag (a 6) (a 18) 2)

/-- Lower bounds in billionths, including all seven previously separated profiles.
These inequalities concern the smooth part alone. -/
theorem stronger (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) :
    37664976 * size b ≤ 1000000000 * missed a l (size b) ∧
    (Profiles.profile a ∈ Profiles.pair →
      98962099 * size b ≤ 1000000000 * missed a l (size b)) ∧
    (Profiles.profile a = 121111 →
      105708130 * size b ≤ 1000000000 * missed a l (size b)) ∧
    (Profiles.profile a ∈ Profiles.outer ++ Profiles.pair →
      97760214 * size b ≤ 1000000000 * missed a l (size b)) := by
  have q : score a * b ≤ missed a l (size b) + 2915255*(5040*b) := tight l a nd ok b div
  obtain ⟨u,v,w,x⟩ := allScores a
  unfold size at *
  refine ⟨?_,?_,?_,?_⟩
  · have h := Nat.mul_le_mul_right b u
    omega
  · intro k
    have h := Nat.mul_le_mul_right b (v k)
    omega
  · intro k
    have h := Nat.mul_le_mul_right b (w k)
    omega
  · intro k
    have h := Nat.mul_le_mul_right b (x k)
    omega

end EP273.RowProof
