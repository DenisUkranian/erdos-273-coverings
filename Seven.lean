import Tail
import Overlap
namespace EP273
set_option maxHeartbeats 3200000

def away (a : RS) (l : List Nat) (x : Nat) :=
  l.all (fun m => decide (x%m ≠ a m%m))

def missed (a : RS) (l : List Nat) (n : Nat) := ((List.range n).filter (away a l)).length

def spare (l : List Nat) := l.filter (fun m => !((28::70::headMods).contains m))
def rest (l : List Nat) := 28::70::spare l
def block (a : RS) (l : List Nat) (x : Nat) :=
  (spare l).any (fun m => decide (x%m = a m%m))

theorem countHead (l : List Nat) (a : RS) (h : Nat)
    (pos : ∀ m ∈ l, 0<m) (div : ∀ m ∈ l, m ∣ 5040*h) :
    1577*h ≤ missed a l (5040*h) + wt (rest l) (fee (5040*h)) := by
  let s := alive a h
  have hd : s.Nodup := List.nodup_range.sublist List.filter_sublist
  have hr (m : Nat) (hm : m ∈ spare l) : m ∈ l := (List.mem_filter.mp hm).1
  have u : (s.filter (block a l)).length ≤ wt (spare l) (fee (5040*h)) := by
    apply unionFee a _ _ _ (hd.sublist List.filter_sublist)
    · intro x hx
      exact List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    · exact fun m hm => pos m (hr m hm)
    · exact fun m hm => div m (hr m hm)
    · intro x hx
      obtain ⟨m,hm,e⟩ := List.any_eq_true.mp (List.mem_filter.mp hx).2
      exact ⟨m,hm,of_decide_eq_true e⟩
  let q := fun m x => decide (x%m = a m%m)
  let t := free s (block a l)
  let t' := free t (q 28)
  have ht : t.Nodup := hd.sublist List.filter_sublist
  have ht' : t'.Nodup := ht.sublist List.filter_sublist
  have e28 : (t.filter (q 28)).length ≤ (used a h 28).length := by
    apply lenSub _ _ (ht.sublist List.filter_sublist)
    intro x hx
    obtain ⟨z,p⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp z).1,p⟩
  have e70 : (t'.filter (q 70)).length ≤ (used a h 70).length := by
    apply lenSub _ _ (ht'.sublist List.filter_sublist)
    intro x hx
    obtain ⟨z,p⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp (List.mem_filter.mp z).1).1,p⟩
  have v : (free t' (q 70)).length ≤ missed a l (5040*h) := by
    apply lenSub _ _ (ht'.sublist List.filter_sublist)
    intro x hx
    obtain ⟨s70,h70⟩ := List.mem_filter.mp hx
    obtain ⟨s28,h28⟩ := List.mem_filter.mp s70
    obtain ⟨hs,hb⟩ := List.mem_filter.mp s28
    obtain ⟨ht,hg⟩ := List.mem_filter.mp hs
    refine List.mem_filter.mpr ⟨ht, List.all_eq_true.mpr ?_⟩
    intro m hm
    by_cases a28 : m=28
    · subst m; simpa [q] using h28
    by_cases a70 : m=70
    · subst m; simpa [q] using h70
    by_cases q : m ∈ headMods
    · exact List.all_eq_true.mp hg m q
    · have e : m ∈ spare l := List.mem_filter.mpr ⟨hm,by simp [q,a28,a70]⟩
      have g : block a l x = false := by simpa using hb
      have := List.any_eq_false.mp g m e
      simpa using this
  have h0 := afterOverlap a h
  have h1 := del s (block a l)
  have h2 := del t (q 28)
  have h3 := del t' (q 70)
  rw [rest,wt,wt]
  change s.length ≤ t.length + _ at h1
  change t.length ≤ t'.length + _ at h2
  change _ ≤ s.length + _ + _ at h0
  omega

theorem restOk (l : List Nat) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) :
    (rest l).Nodup ∧ ∀ m ∈ rest l, smooth m ∧ outside m := by
  have ne (m : Nat) (hm : m ∈ spare l) : m ≠ 28 ∧ m ≠ 70 ∧ m ∉ headMods := by
    simpa [spare] using (List.mem_filter.mp hm).2
  have p : 28 ∉ spare l := fun h => (ne _ h).1 rfl
  have q : 70 ∉ spare l := fun h => (ne _ h).2.1 rfl
  have v : (spare l).Nodup := nd.sublist List.filter_sublist
  constructor
  · simp [rest,p,q,v]
  intro m hm
  have small (n : Nat) : prime n ↔ 2 ≤ n ∧ ∀ t : Fin (n+1), 1 < t.val → t.val ∣ n → t.val=n := by
    constructor
    · exact fun h => ⟨h.1,fun t => h.2 t.val⟩
    · intro h
      refine ⟨h.1,fun d e g => h.2 ⟨d,?_⟩ e g⟩
      have := h.1
      exact Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) g)
  rcases List.mem_cons.mp hm with e|h
  · subst m
    refine ⟨⟨1,0,0,1,rfl⟩,⟨by decide, (small _).mpr (by decide +kernel)⟩,by decide⟩
  rcases List.mem_cons.mp h with e|h
  · subst m
    refine ⟨⟨0,0,1,1,rfl⟩,⟨by decide, (small _).mpr (by decide +kernel)⟩,by decide⟩
  have f := ok m (List.mem_filter.mp h).1
  exact ⟨f.2,f.1,(ne m h).2.2⟩

def size (b : Nat) := 5040*(b*10000000)

/-- Quantitative obstruction with no bound on the number of moduli or exponents. -/
theorem seven (l : List Nat) (a : RS) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m)
    (b : Nat) (hb : 0<b) (div : ∀ m ∈ l, m ∣ size b) :
    size b < 50 * missed a l (size b) := by
  have h := countHead l a (b*10000000)
    (fun m hm => Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1.1) div
  obtain ⟨r,f⟩ := restOk l nd ok
  have t := tailBound (rest l) (5040*b) r f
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
