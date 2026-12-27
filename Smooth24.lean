import OneIn24
/-! A uniform smooth density bound, including arbitrary assignments in
the 32 parity patterns and missing initial moduli. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def addOn (A C D : Bool) : Nat := if !A && !C && D then 211875000 else 0
def additional (a : RS) := addOn (flag (a 6) (a 4) 2) (flag (a 6) (a 16) 2)
  (flag (a 6) (a 12) 2)

theorem improvedScore (a : RS) : 16803075000 ≤ score a + additional a := by
  have t : ∀ A B C D E : Bool,
      16803075000 ≤ pointsFor A B C D E + addOn A C D := by decide +kernel
  apply t

def enlarged := 36 :: combined

private theorem chargeMore (a : RS) (b : Nat)
    (p : a 4%4 ≠ a 12%4) (q : a 4%4 ≠ a 16%4) :
    (credit a * (b*10000000) + (gain a + additional a)*b) +
      wt enlarged (fun m => (used a (b*10000000) m).length) ≤ wt enlarged (fee (size b)) := by
  have h36 := basicCharge a (b*10000000) 36 (by decide) (by decide)
  have critical : (a 6%2 ≠ a 4%2 ∧ a 6%2 ≠ a 16%2 ∧ a 6%2 = a 12%2) ∨
      additional a = 0 := by
    by_cases A : a 6%2 = a 4%2
    · exact .inr (by simp [additional,addOn,flag,A])
    by_cases C : a 6%2 = a 16%2
    · exact .inr (by simp [additional,addOn,flag,C])
    by_cases D : a 6%2 = a 12%2
    · exact .inl ⟨A,C,D⟩
    exact .inr (by simp [additional,addOn,flag,D])
  rcases critical with ⟨A,C,D⟩ | free
  · have h40 := basicCharge a (b*10000000) 40 (by decide) (by decide)
    have h112 := basicCharge a (b*10000000) 112 (by decide) (by decide)
    have s70 := save70 a (b*10000000) A
    have v : gain a = 211200000 ∧ additional a = 211875000 := by
      simp [gain,additional,bonus,addOn,flag,A,C,← D]
    rw [v.1,v.2]
    simp only [enlarged,combined,wtApp,wt,special]
    by_cases B : a 6%2 = a 10%2
    · have s28 := save28via16 a (b*10000000) A C q
      have s36 := fifth36 a (b*10000000) A B C q
      have y := eight a b p q
      rw [v.1] at y
      have z : credit a = 69 := by simp [credit,rebate,flag,A,← B,C,← D]
      rw [z]
      unfold size at *
      omega
    have s28 := third28 a (b*10000000) A B C q
    have s112 := save112via10 a (b*10000000) B
    have y := extraBoth a b A B C q
    have z : credit a = 78 := by simp [credit,rebate,flag,A,B,C,← D]
    rw [z]
    unfold size at *
    omega
  have x := four a (b*10000000) p q
  have y := eight a b p q
  rw [free,Nat.add_zero]
  unfold enlarged combined size at *
  rw [wt,wt,wtApp,wtApp]
  omega

theorem density24 (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) :
    41868845 * size b ≤ 1000000000 * missed a l (size b) := by
  have stable : ∀ m ∈ enlarged, shift a m = a m := by
    intro m j
    have t : m ≠ 12 ∧ m ≠ 16 := by
      exact of_decide_eq_true (List.all_eq_true.mp
        (show enlarged.all (fun x => decide (x ≠ 12 ∧ x ≠ 16)) = true from by decide) m j)
    simp [shift,t]
  have e : gain (shift a) = gain a ∧ additional (shift a) = additional a := by
    have eq (m : Nat) : flag (shift a 6) (shift a m) 2 = flag (a 6) (a m) 2 := by
      simp only [flag,shift]
      split <;> split <;> simp <;> omega
    simp only [gain,additional,eq,and_self]
  have p : shift a 4%4 ≠ shift a 12%4 := by simp [shift]; split <;> omega
  have q : shift a 4%4 ≠ shift a 16%4 := by simp [shift]; split <;> omega
  have pay := chargeMore (shift a) b p q
  rw [(keeps a).2,e.1,e.2] at pay
  have h := chargeFlex enlarged l a (b*10000000) _ stable pay
    (fun m hm => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1.1) div
  have allOK (m : Nat) (hm : m ∈ enlarged) : smooth m ∧ outside m := by
    rcases List.mem_cons.mp hm with rfl|j
    · exact ⟨⟨1,2,0,0,rfl⟩,Profiles.valid 36 (by decide),by decide⟩
    rcases List.mem_append.mp j with v|v
    · exact allowed m v
    · exact extraOK m v
  obtain ⟨n,v⟩ := padFlex enlarged l (by decide) allOK nd ok
  have t := tailBound _ (5040*b) n v
  rw [Nat.mul_assoc 5040 b 10000000] at t
  have z := Nat.mul_le_mul_right b (improvedScore a)
  unfold score at z
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 10000000 b] at z
  rw [Nat.add_mul (gain a)] at h
  unfold size at *
  omega

theorem reciprocal24 (l extra : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (div : ∀ m ∈ l ++ extra, m ∣ size b)
    (cv : coversZ a (l ++ extra)) : 41868845 * size b ≤ 1000000000 * wt extra (fee (size b)) := by
  let r : RS := fun m => (a m % (m : Int)).toNat
  have h := density24 l r nd ok b (fun m hm => div m (List.mem_append_left _ hm))
  refine Nat.le_trans h (Nat.mul_le_mul_left _ ?_)
  apply unionFee r _ _ _ (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) pos
    (fun m hm => div m (List.mem_append_right _ hm))
  intro x hx
  obtain ⟨m,hm,hit⟩ := restrictNat a _ cv x
  rcases List.mem_append.mp hm with h1 | h2
  · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m h1)) hit).elim
  · exact ⟨m,h2,hit⟩

theorem strict24 (l more : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ more, 0<m)
    (b : Nat) (pb : 0<b) (div : ∀ m ∈ l ++ more, m ∣ size b)
    (cv : coversZ a (l ++ more)) : size b < 24 * wt more (fee (size b)) := by
  have h := reciprocal24 l more a nd ok pos b div cv
  have z : 0<size b := by unfold size; omega
  omega

end EP273.RowProof
