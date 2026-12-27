import Profiles

/-! Normalize all three disjoint pairs used in the ten-modulus search. -/
namespace EP273.Profiles
set_option autoImplicit false
set_option maxHeartbeats 3000000

def translate (a : RS) : RS := fun m => a m+(m-1)

theorem translated (a : RS) (l : List Nat) (ok : ∀ m ∈ l, eligible m)
    (cv : covers a l) : covers (translate a) l := by
  intro x
  obtain ⟨m,hm,h⟩ := cv (x+1)
  have u := (ok m hm).1
  have k : x+1+(m-1) = x+m := by omega
  refine ⟨m,hm,?_⟩
  unfold translate
  rw [Nat.add_mod (a m),← h,← Nat.add_mod,k,Nat.add_mod_right]

def ordered (a : RS) (m : Nat) := a m%2=a 4%2 → a (2*m)%2=a 4%2
def move (a : RS) (m : Nat) : RS := fun n =>
  if n=m then a (2*m) else if n=2*m then
    (if a m%4=a 4%4 then a m+m else a m) else a n

def orient (a : RS) (m : Nat) : RS :=
  if a m%2=a 4%2 ∧ a (2*m)%2≠a 4%2 then move a m else a

def key (m : Nat) := m=6 ∨ m=18 ∨ m=30

theorem orientHit (a : RS) (m : Nat) (km : key m) (x n : Nat)
    (hit : x%n=a n%n) :
    ∃ d, (d=n ∨ d ∈ first) ∧ x%d=orient a m d%d := by
  unfold orient
  split
  next z =>
    have e := z.1
    by_cases v : n=2*m
    · subst n
      refine ⟨m,Or.inr ?_,?_⟩
      · rcases km with rfl|rfl|rfl <;> decide
      · simp only [move,if_true]
        rcases km with rfl|rfl|rfl <;> omega
    by_cases r : n=m
    · subst n
      by_cases b : x%4=a 4%4
      · refine ⟨4,Or.inr (by decide),?_⟩
        rcases km with rfl|rfl|rfl <;> simpa [move] using b
      · refine ⟨2*m,Or.inr ?_,?_⟩
        · rcases km with rfl|rfl|rfl <;> decide
        · rcases km with rfl|rfl|rfl <;> simp [move] <;> split <;> omega
    · exact ⟨n,Or.inl rfl,by simpa [move,v,r] using hit⟩
  · exact ⟨n,Or.inl rfl,hit⟩

theorem orientCover (a : RS) (l : List Nat) (m : Nat) (km : key m)
    (cv : covers a (complete l)) : covers (orient a m) (complete l) := by
  intro x
  obtain ⟨n,hn,h⟩ := cv x
  obtain ⟨d,hd,g⟩ := orientHit a m km x n h
  refine ⟨d,?_,g⟩
  rcases hd with rfl|mem
  · exact hn
  · exact List.mem_append_left _ mem

theorem orientOther (a : RS) (m n : Nat) (one : n ≠ m) (two : n ≠ 2*m) :
    orient a m n = a n := by
  unfold orient
  split <;> simp [move,one,two]

theorem orientFour (a : RS) (m : Nat) (hm : key m) : orient a m 4=a 4 := by
  apply orientOther <;> rcases hm with rfl|rfl|rfl <;> decide

theorem orientOrder (a : RS) (m : Nat) (hm : key m) : ordered (orient a m) m := by
  unfold ordered
  rw [orientFour a m hm]
  unfold orient
  split
  next h =>
    intro k
    apply False.elim
    exact h.2 (by simpa [move] using k)
  next h =>
    intro k
    omega

theorem orientKeep (a : RS) (m n : Nat) (hm : key m) (hn : key n) (ne : n ≠ m)
    (ord : ordered a n) : ordered (orient a m) n := by
  unfold ordered
  rw [orientFour a m hm,orientOther _ _ n ne,orientOther _ _ (2*n)]
  · exact ord
  all_goals unfold key at *; omega

def standard (a : RS) := orient (orient (orient a 6) 18) 30

def normal (a : RS) := a 4%2=0 ∧ ∀ m, key m → ordered a m

theorem standardForm (a : RS) (even : a 4%2=0) : normal (standard a) := by
  have i : key 6 := Or.inl rfl
  have j : key 18 := Or.inr (Or.inl rfl)
  have k : key 30 := Or.inr (Or.inr rfl)
  constructor
  · rw [standard,orientFour _ _ k,orientFour _ _ j,orientFour _ _ i,even]
  intro m hm
  rcases hm with rfl|rfl|rfl
  · exact orientKeep _ _ _ k i (by decide)
      (orientKeep _ _ _ j i (by decide) (orientOrder _ _ i))
  · exact orientKeep _ _ _ k j (by decide) (orientOrder _ _ j)
  · exact orientOrder _ _ k

theorem normalizeAll (a : Nat → Int) (l : List Nat) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : coversZ a l) :
    (complete l).Nodup ∧ (∀ m ∈ complete l, eligible m) ∧
    ∃ w : RS, covers w (complete l) ∧ normal w ∧ profile w ∈ outer ++ pair ++ pending := by
  let u := fun m => (a m % (m : Int)).toNat
  obtain ⟨e,v,c⟩ := pad u l nd ok (restrictNat a l cv)
  refine ⟨e,v,?_⟩
  obtain ⟨b,bc,be⟩ : ∃ b : RS, covers b (complete l) ∧ b 4%2=0 := by
    by_cases t : u 4%2=0
    · exact ⟨u,c,t⟩
    · exact ⟨translate u,translated _ _ v c,by unfold translate; omega⟩
  have s := standardForm b be
  refine ⟨standard b,?_,s,classify _ _ _ _ _ ?_⟩
  · exact orientCover _ _ 30 (Or.inr (Or.inr rfl))
      (orientCover _ _ 18 (Or.inr (Or.inl rfl)) (orientCover _ _ 6 (Or.inl rfl) bc))
  · have h := s.2 6 (Or.inl rfl)
    simpa [flag,ordered] using h

end EP273.Profiles
