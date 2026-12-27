import Disjoint
/-! Uniform savings for all placements, allowing absent moduli. -/
namespace EP273.RowProof
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

def revised (A B C D E : Bool) : Nat :=
  if !A && D then
    (if C then 0 else if !B && E then 72 else 45) +
    (if E then 32 else 24) + (if B then 0 else 9) +
    (if B && !C then 28 else 0) + (if B then 8 else 0)
  else rebate A B C D

def refinedBonus (A B C D : Bool) :=
  if !A && !B && !C && D then 273075000 else bonus A C D

def revisedCost (a : RS) := revised (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2)
    (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2) (flag (a 6) (a 18) 2)
def refinedGain (a : RS) := refinedBonus (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2)
    (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2)

theorem revisedScore (a : RS) :
    17000575000 ≤ (award (price a) + revisedCost a)*10000000 + refinedGain a := by
  have t : ∀ A B C D E : Bool,
      17000575000 ≤ (award (rates A B C D E) + revised A B C D E)*10000000 +
        refinedBonus A B C D := by decide +kernel
  apply t

def sixCosts := 126 :: 36 :: special
def newSet := sixCosts ++ extra

private theorem revCharge (a : RS) (h : Nat) (p : a 4%4 ≠ a 12%4)
    (q : a 4%4 ≠ a 16%4) (sep : a 6%6 ≠ a 18%6) :
    revisedCost a*h + wt sixCosts (fun m => (used a h m).length) ≤
      wt sixCosts (fee (5040*h)) := by
  have h126 := basicCharge a h 126 (by decide) (by decide)
  have h36 := basicCharge a h 36 (by decide) (by decide)
  have old (g : revisedCost a = credit a) :
      revisedCost a*h + wt sixCosts (fun m => (used a h m).length) ≤
        wt sixCosts (fee (5040*h)) := by
    have u := four a h p q
    rw [g]
    simp only [sixCosts, wt]
    omega
  by_cases A : a 6%2 = a 4%2
  · exact old (by simp [revisedCost,revised,credit,flag,A])
  by_cases D : a 6%2 = a 12%2
  case neg => exact old (by simp [revisedCost,revised,credit,flag,D])
  let B := flag (a 6) (a 10) 2
  let C := flag (a 6) (a 16) 2
  let E := flag (a 6) (a 18) 2
  have s28 : (used a h 28).length + (if C then 0 else if !B && E then 72 else 45)*h
      ≤ fee (5040*h) 28 := by
    by_cases c : a 6%2 = a 16%2
    · rw [show C = true from decide_eq_true c]
      simpa using basicCharge a h 28 (by decide) (by decide)
    rw [show C = false from decide_eq_false c]
    have r := save28via16 a h A c q
    by_cases u : a 6%2 = a 10%2
    · rw [show B = true from decide_eq_true u]
      exact r
    rw [show B = false from decide_eq_false u]
    by_cases e : a 6%2 = a 18%2
    · rw [show E = true from decide_eq_true e]
      exact joint28 a h A u c e q sep
    rw [show E = false from decide_eq_false e]
    exact r
  have s70 : (used a h 70).length + (if E then 32 else 24)*h ≤ fee (5040*h) 70 := by
    by_cases e : a 6%2 = a 18%2
    · rw [show E = true from decide_eq_true e]
      exact joint70 a h A e sep
    rw [show E = false from decide_eq_false e]
    exact save70 a h A
  have s112 : (used a h 112).length + (if B then 0 else 9)*h ≤ fee (5040*h) 112 := by
    by_cases u : a 6%2 = a 10%2
    · rw [show B = true from decide_eq_true u]
      simpa using basicCharge a h 112 (by decide) (by decide)
    rw [show B = false from decide_eq_false u]
    exact save112via10 a h u
  have s36 : (used a h 36).length + (if B && !C then 28 else 0)*h ≤ fee (5040*h) 36 := by
    by_cases u : a 6%2 = a 10%2
    · rw [show B = true from decide_eq_true u]
      by_cases c : a 6%2 = a 16%2
      · rw [show C = true from decide_eq_true c]
        simpa using h36
      rw [show C = false from decide_eq_false c]
      exact fifth36 a h A u c q
    rw [show B = false from decide_eq_false u]
    simpa using h36
  have s126 : (used a h 126).length + (if B then 8 else 0)*h ≤ fee (5040*h) 126 := by
    by_cases u : a 6%2 = a 10%2
    · rw [show B = true from decide_eq_true u]
      exact fifth126 a h A u
    rw [show B = false from decide_eq_false u]
    simpa using h126
  have h40 := basicCharge a h 40 (by decide) (by decide)
  have v : revisedCost a = (if C then 0 else if !B && E then 72 else 45) +
      (if E then 32 else 24) + (if B then 0 else 9) +
      (if B && !C then 28 else 0) + (if B then 8 else 0) := by
    unfold revisedCost revised
    rw [show flag (a 6) (a 4) 2 = false from decide_eq_false A,
        show flag (a 6) (a 12) 2 = true from decide_eq_true D]
    rfl
  rw [v]
  simp only [sixCosts,special,wt,Nat.add_mul]
  omega

private theorem extraCharge (a : RS) (b : Nat) (p : a 4%4 ≠ a 12%4)
    (q : a 4%4 ≠ a 16%4) :
    refinedGain a*b + wt extra (fun m => (used a (b*10000000) m).length) ≤
      wt extra (fee (size b)) := by
  unfold refinedGain refinedBonus
  split
  · rename_i h
    simp [flag] at h
    exact extraBoth a b h.1.1.1 h.1.1.2 h.1.2 q
  exact eight a b p q

theorem savings22 (a : RS) (b : Nat) (sep : a 6%6 ≠ a 18%6) :
    (revisedCost a*(b*10000000)+refinedGain a*b) +
      wt newSet (fun m => (used (shift a) (b*10000000) m).length) ≤
        wt newSet (fee (size b)) := by
  have e : revisedCost (shift a) = revisedCost a ∧ refinedGain (shift a) = refinedGain a := by
    have eq (m : Nat) : flag (shift a 6) (shift a m) 2 = flag (a 6) (a m) 2 := by
      simp only [flag,shift]
      split <;> split <;> simp <;> omega
    simp only [revisedCost,refinedGain,eq,and_self]
  have p : shift a 4%4 ≠ shift a 12%4 := by simp [shift]; split <;> omega
  have q : shift a 4%4 ≠ shift a 16%4 := by simp [shift]; split <;> omega
  have sep' : shift a 6%6 ≠ shift a 18%6 := by simpa [shift] using sep
  have x := revCharge (shift a) (b*10000000) p q sep'
  have y := extraCharge (shift a) b p q
  rw [e.1] at x
  rw [e.2] at y
  unfold newSet size at *
  rw [wtApp,wtApp]
  omega

theorem newSetOK (m : Nat) (hm : m ∈ newSet) : smooth m ∧ outside m := by
    rcases List.mem_append.mp hm with j|j
    · rcases List.mem_cons.mp j with rfl|k
      · refine ⟨⟨0,2,0,1,rfl⟩,⟨by decide,by decide,?_⟩,by decide⟩
        intro d hd dv
        have le := Nat.le_of_dvd (by decide : 0<126+1) dv
        by_cases lt : d < 127
        · have t := of_decide_eq_true (List.all_eq_true.mp
            (show (List.range 127).all (fun j => decide (j≤1 ∨ 127%j ≠ 0)) = true
              from by decide +kernel) d (List.mem_range.mpr lt))
          have : 127 % d = 0 := Nat.mod_eq_zero_of_dvd dv
          omega
        omega
      rcases List.mem_cons.mp k with rfl|v
      · exact ⟨⟨1,2,0,0,rfl⟩,Profiles.valid 36 (by decide),by decide⟩
      exact allowed m v
    exact extraOK m j

theorem sep22 (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) (sep : a 6%6 ≠ a 18%6) :
    45787496 * size b ≤ 1000000000 * missed a l (size b) := by
  have stable : ∀ m ∈ newSet, shift a m = a m := by
    intro m j
    have t : m ≠ 12 ∧ m ≠ 16 := by
      exact of_decide_eq_true (List.all_eq_true.mp
        (show newSet.all (fun x => decide (x ≠ 12 ∧ x ≠ 16)) = true from by decide) m j)
    simp [shift,t]
  have pay := savings22 a b sep
  have h := chargeFlex newSet l a (b*10000000) _ stable pay
    (fun m hm => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1.1) div
  obtain ⟨n,v⟩ := padFlex newSet l (by decide) newSetOK nd ok
  have t := tailBound _ (5040*b) n v
  rw [Nat.mul_assoc 5040 b 10000000] at t
  have z := Nat.mul_le_mul_right b (revisedScore a)
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm 10000000 b] at z
  unfold size at *
  omega

theorem density22 (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (div : ∀ m ∈ l, m ∣ size b) :
    45787496 * size b ≤ 1000000000 * missed a l (size b) := by
  have n : (pad6 l).Nodup := by
    unfold pad6
    split
    · exact nd
    · exact List.nodup_cons.mpr ⟨by assumption,nd⟩
  have incl (m : Nat) (hm : m ∈ pad6 l) : m = 6 ∨ m ∈ l := by
    unfold pad6 at hm
    split at hm
    · exact .inr hm
    exact List.mem_cons.mp hm
  have good (m : Nat) (hm : m ∈ pad6 l) : eligible m ∧ smooth m := by
    rcases incl m hm with rfl|u
    · exact ⟨Profiles.valid 6 (by decide),⟨0,1,0,0,rfl⟩⟩
    exact ok m u
  have divides (m : Nat) (hm : m ∈ pad6 l) : m ∣ size b := by
    rcases incl m hm with rfl|u
    · exact Nat.dvd_trans (by decide : 6 ∣ 5040) (Nat.dvd_mul_right _ _)
    exact div m u
  exact Nat.le_trans (sep22 (pad6 l) (move18 a) n good b divides (separate18 a))
    (Nat.mul_le_mul_left _ (less18 a l _))

theorem reciprocal22 (l extra : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (div : ∀ m ∈ l ++ extra, m ∣ size b)
    (cv : coversZ a (l ++ extra)) : 45787496 * size b ≤ 1000000000 * wt extra (fee (size b)) := by
  let r : RS := fun m => (a m % (m : Int)).toNat
  have h := density22 l r nd ok b (fun m hm => div m (List.mem_append_left _ hm))
  refine Nat.le_trans h (Nat.mul_le_mul_left _ ?_)
  apply unionFee r _ _ _ (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) pos
    (fun m hm => div m (List.mem_append_right _ hm))
  intro x hx
  obtain ⟨m,hm,hit⟩ := restrictNat a _ cv x
  rcases List.mem_append.mp hm with h1 | h2
  · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m h1)) hit).elim
  · exact ⟨m,h2,hit⟩

theorem strict22 (l more : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ more, 0<m)
    (b : Nat) (pb : 0<b) (div : ∀ m ∈ l ++ more, m ∣ size b)
    (cv : coversZ a (l ++ more)) : size b < 22 * wt more (fee (size b)) := by
  have h := reciprocal22 l more a nd ok pos b div cv
  have z : 0<size b := by unfold size; omega
  omega

end EP273.RowProof
