import Integers

/-! The reduction from the original integer question to 24 full parity patterns.
The split into five, two and seventeen is purely combinatorial. -/
namespace EP273.Profiles
set_option maxHeartbeats 3000000

def first := [4,6,10,12,16,18,30,36,40,60]

def complete (l : List Nat) := first ++ l.filter (fun m => !(first.contains m))

theorem valid (m : Nat) (hm : m ∈ first) : eligible m := by
  have test : first.all (fun k => decide (4 ≤ k) &&
      (List.range (k+1)).all (fun d => decide (d ≤ 1 ∨ (k+1)%d ≠ 0))) = true := by decide +kernel
  have both := List.all_eq_true.mp test m hm
  simp only [Bool.and_eq_true] at both
  obtain ⟨h,g⟩ := both
  have v := of_decide_eq_true h
  refine ⟨v,by omega,?_⟩
  intro d hd dv
  have le := Nat.le_of_dvd (Nat.succ_pos m) dv
  by_cases lt : d < m+1
  · have u := of_decide_eq_true (List.all_eq_true.mp g d (List.mem_range.mpr lt))
    have := Nat.mod_eq_zero_of_dvd dv
    omega
  · omega

theorem pad (a : RS) (l : List Nat) (nd : l.Nodup) (ok : ∀ m ∈ l, eligible m)
    (cv : covers a l) :
    (complete l).Nodup ∧ (∀ m ∈ complete l, eligible m) ∧ covers a (complete l) := by
  refine ⟨List.pairwise_append.mpr ⟨by decide,nd.sublist List.filter_sublist,?_⟩,?_,?_⟩
  · intro x hx y hy e
    subst y
    simpa [hx] using (List.mem_filter.mp hy).2
  · intro m hm
    rcases List.mem_append.mp hm with h|h
    · exact valid m h
    · exact ok m (List.mem_filter.mp h).1
  · intro x
    obtain ⟨m,hm,g⟩ := cv x
    refine ⟨m,List.mem_append.mpr ?_,g⟩
    by_cases p : m ∈ first
    · exact .inl p
    · exact .inr (List.mem_filter.mpr ⟨hm, by simp [p]⟩)

def lift6 (a : RS) := if a 6%4=a 4%4 then a 6+6 else a 6

def swapped (a : RS) : RS := fun m =>
  if m=6 then a 12 else if m=12 then lift6 a else a m

theorem exchange (a : RS) (l : List Nat) (cv : covers a (complete l))
    (h : a 6%2=a 4%2) : covers (swapped a) (complete l) := by
  have inc (m : Nat) (hm : m ∈ first) : m ∈ complete l := List.mem_append_left _ hm
  intro x
  obtain ⟨m,hm,g⟩ := cv x
  by_cases p : m=12
  · subst m
    exact ⟨6,inc 6 (by decide),by simp only [swapped,if_true]; omega⟩
  by_cases r : m=6
  · subst m
    by_cases t : x%4=a 4%4
    · exact ⟨4,inc 4 (by decide),by simpa [swapped] using t⟩
    refine ⟨12,inc 12 (by decide),?_⟩
    simp [swapped,lift6]
    split <;> omega
  · exact ⟨m,hm,by simpa [swapped,p,r] using g⟩

def code (b c d e f : Bool) :=
  111111 + (if b then 0 else 10000) + (if c then 0 else 1000) +
  (if d then 0 else 100) + (if e then 0 else 10) + (if f then 0 else 1)

def profile (a : RS) := code (flag (a 6) (a 4) 2) (flag (a 10) (a 4) 2)
  (flag (a 12) (a 4) 2) (flag (a 16) (a 4) 2) (flag (a 18) (a 4) 2)

def outer := [111111,111112,111121,111122,112111]
def pair := [121111,121121]
def pending := [112112,112121,112122,121112,121122,121211,121212,121221,121222,
  122111,122112,122121,122122,122211,122212,122221,122222]

theorem classify : ∀ b c d e f : Bool, (b=true → d=true) →
    code b c d e f ∈ outer ++ pair ++ pending := by decide +kernel

def Realized (n : Nat) := ∃ (a : RS) (l : List Nat), l.Nodup ∧
  (∀ m ∈ l, eligible m) ∧ first ⊆ l ∧ covers a l ∧ profile a=n

theorem normalize (a : Nat → Int) (l : List Nat) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : coversZ a l) :
    ∃ n ∈ outer ++ pair ++ pending, Realized n := by
  let u := fun m => (a m % (m : Int)).toNat
  obtain ⟨nn,v,c⟩ := pad u l nd ok (restrictNat a l cv)
  have aux (w : RS) (cw : covers w (complete l))
      (imp : w 6%2=w 4%2 → w 12%2=w 4%2) :
      ∃ n ∈ outer ++ pair ++ pending, Realized n := by
    refine ⟨profile w,classify _ _ _ _ _ ?_,w,complete l,nn,v,
      fun _ h => List.mem_append_left _ h,cw,rfl⟩
    simpa [flag] using imp
  by_cases h : u 6%2=u 4%2
  · by_cases t : u 12%2=u 4%2
    · exact aux u c (fun _ => t)
    · exact aux _ (exchange u l c h) (by simp [swapped,t])
  · exact aux u c (fun e => (h e).elim)

/-- Exact remaining hypotheses of the reduction. No exclusions are postulated. -/
theorem sufficient (past : ∀ n ∈ outer ++ pair, ¬ Realized n)
    (finish : ∀ n ∈ pending, ¬ Realized n)
    (a : Nat → Int) (l : List Nat) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) : ¬ coversZ a l := by
  intro cv
  obtain ⟨n,h,g⟩ := normalize a l nd ok cv
  exact (List.mem_append.mp h).elim (fun t => past n t g) (fun t => finish n t g)
end EP273.Profiles
