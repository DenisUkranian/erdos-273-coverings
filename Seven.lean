import Tail
namespace EP273
set_option maxHeartbeats 3200000

def away (a : RS) (l : List Nat) (x : Nat) :=
  l.all (fun m => decide (x%m ≠ a m%m))

def missed (a : RS) (l : List Nat) (n : Nat) := ((List.range n).filter (away a l)).length

def rest (l : List Nat) := l.filter (fun m => !(headMods.contains m))
def block (a : RS) (l : List Nat) (x : Nat) :=
  (rest l).any (fun m => decide (x%m = a m%m))

theorem countHead (l : List Nat) (a : RS) (h : Nat)
    (pos : ∀ m ∈ l, 0<m) (div : ∀ m ∈ l, m ∣ 5040*h) :
    1510*h ≤ missed a l (5040*h) + wt (rest l) (fee (5040*h)) := by
  let s := alive a h
  have hd : s.Nodup := List.nodup_range.sublist List.filter_sublist
  have hr (m : Nat) (hm : m ∈ rest l) : m ∈ l := (List.mem_filter.mp hm).1
  have u : (s.filter (block a l)).length ≤ wt (rest l) (fee (5040*h)) := by
    apply unionFee a _ _ _ (hd.sublist List.filter_sublist)
    · intro x hx
      exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    · exact fun m hm => pos m (hr m hm)
    · exact fun m hm => div m (hr m hm)
    · intro x hx
      obtain ⟨m,hm,e⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
      exact ⟨m,hm,of_decide_eq_true e⟩
  have v : (free s (block a l)).length ≤ missed a l (5040*h) := by
    apply lenSub _ _ (hd.sublist List.filter_sublist)
    intro x hx
    obtain ⟨hs,hb⟩ := List.mem_filter.mp hx
    obtain ⟨ht,hg⟩ := List.mem_filter.mp hs
    refine List.mem_filter.mpr ⟨ht, List.all_eq_true.mpr ?_⟩
    intro m hm
    by_cases q : m ∈ headMods
    · exact List.all_eq_true.mp hg m q
    · have e : m ∈ rest l := List.mem_filter.mpr ⟨hm,by simp [q]⟩
      have g : block a l x = false := by simpa using hb
      have := List.any_eq_false.mp g m e
      simpa using this
  exact Nat.le_trans (periodLower a h)
    (Nat.le_trans (del s (block a l)) (Nat.add_le_add v u))

def size (b : Nat) := 5040*(b*10000000)

/-- Quantitative obstruction with no bound on the number of moduli or exponents. -/
theorem seven (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (hb : 0<b) (div : ∀ m ∈ l, m ∣ size b) :
    size b < 300 * missed a l (size b) := by
  have h := countHead l a (b*10000000)
    (fun m hm => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1.1) div
  have t := tailBound (rest l) (5040*b) (nd.sublist List.filter_sublist) (by
    intro m hm
    have f := ok m (List.mem_filter.mp hm).1
    have g : m ∉ headMods := by simpa [rest] using (List.mem_filter.mp hm).2
    exact ⟨f.2,f.1,g⟩)
  rw [Nat.mul_assoc 5040 b 10000000] at t
  unfold size
  omega

theorem shared (l : List Nat) (p : ∀ m ∈ l, 0<m) : ∃ b, 0<b ∧ ∀ m ∈ l, m ∣ b := by
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons m l ih =>
    obtain ⟨b,hb,e⟩ := ih (fun i hi => p i (by simp [hi]))
    refine ⟨m*b, Nat.mul_pos (p m (by simp)) hb,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hg
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (e d hg) (Nat.dvd_mul_left _ _)

/-- No finite family of distinct admissible 7-smooth moduli covers the natural numbers. -/
theorem noCoverSeven (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) : ¬ covers a l := by
  obtain ⟨b,hb,mult⟩ := shared l (fun m h => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m h).1.1)
  have d : ∀ m ∈ l, m ∣ size b := by
    intro m hm
    exact Nat.dvd_trans (mult m hm) (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  have h := seven l a nd ok b hb d
  have pos : 0 < missed a l (size b) := by omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  intro cv
  obtain ⟨m,hm,e⟩ := cv x
  exact (of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m hm)) e
end EP273
