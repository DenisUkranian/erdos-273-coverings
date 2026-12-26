import Assign
import Shift
namespace EP273.Marriage
set_option maxHeartbeats 3000000

def copies : List Nat → Slots
  | [] => []
  | p::s => ((List.range (p-1)).map fun i => (p,i)) ++ copies s

theorem lengthCopies (ps : List Nat) : (copies ps).length = wt ps (fun p => p-1) := by
  induction ps <;> simp_all [copies,wt]

theorem memCopies {x : Slot} {ps : List Nat} : x ∈ copies ps ↔ x.1 ∈ ps ∧ x.2 < x.1-1 := by
  rcases x with ⟨p,i⟩
  induction ps with
  | nil => simp [copies]
  | cons a s ih =>
    simp [copies,ih]
    by_cases h : p=a
    · subst a; simp
    · simp [h,Ne.symm h]

theorem ndCopies (ps : List Nat) (h : ps.Nodup) : (copies ps).Nodup := by
  induction ps with
  | nil => simp [copies]
  | cons p s ih =>
    obtain ⟨g,nd⟩ := List.nodup_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨ndMap _ List.nodup_range (by simp),ih nd,?_⟩
    intro x hx y hy eq
    subst y
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact g (memCopies.mp hy).1

def divides (x : Slot) (m : Nat) := decide (x.1 ∣ m)

def essential (a : RS) (mods : List Nat) : Prop :=
  ∀ m ∈ mods, ∃ x : Nat, ∀ k ∈ mods, x%k = a k%k → k=m

/-- For each nonempty selection of prime divisors of an irredundant cover,
the number of moduli meeting the selection exceeds the sum of p-1. -/
theorem incidence (a : RS) (mods ps : List Nat) (cv : covers a mods)
    (irr : essential a mods) (nm : mods.Nodup) (np : ps.Nodup) (pos : 0<ps.length)
    (pr : ∀ p ∈ ps, prime p) (active : ∀ p ∈ ps, ∃ m ∈ mods, p ∣ m) :
    wt ps (fun p => p-1) < (near divides (copies ps) mods).length := by
  rw [← lengthCopies]
  have nonempty : 0 < (copies ps).length := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    have := (pr p hp).1
    have g : (p,0) ∈ copies ps := memCopies.mpr ⟨hp,by dsimp;omega⟩
    apply List.length_pos_iff.mpr
    intro h
    simp [h] at g
  apply Nat.lt_of_not_ge
  intro few
  obtain ⟨s,ns,sub,ne,f,edge,full⟩ :=
    partialAssignment divides (copies ps) mods (ndCopies ps np) nm nonempty (by
      intro x hx
      obtain ⟨m,hm,d⟩ := active x.1 (memCopies.mp hx).1
      exact ⟨m,hm,decide_eq_true d⟩) few
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp ne)
  obtain ⟨m,hm,d⟩ := active u.1 (memCopies.mp (sub hu)).1
  obtain ⟨x,hx⟩ := irr m hm
  let qs := ps.filter (fun p => s.any fun v => decide (v.1=p))
  have mem (p : Nat) : p ∈ qs ↔ ∃ v ∈ s, v.1=p := by
    constructor
    · intro h
      simpa using (List.mem_filter.mp h).2
    · rintro ⟨v,hv,rfl⟩
      exact List.mem_filter.mpr ⟨(memCopies.mp (sub hv)).1, List.any_eq_true.mpr ⟨v,hv,by simp⟩⟩
  let j := apart mods (near divides s mods)
  have safe : ∀ p ∈ qs, ∀ k ∈ j, ¬ p ∣ k := by
    intro p hp k hk div
    obtain ⟨v,hv,rfl⟩ := (mem p).mp hp
    obtain ⟨g,no⟩ := memApart.mp hk
    exact no (memNear.mpr ⟨g,v,hv,decide_eq_true div⟩)
  let one := fun p => s.filter (fun v => decide (v.1=p))
  let ban := fun p => (one p).map (fun v => a (f v)%p)
  have small : ∀ p ∈ qs, (ban p).length < p := by
    intro p hp
    have pp := (pr p (List.mem_filter.mp hp).1).1
    have le : (one p).length ≤ (copies [p]).length := by
      apply leSize _ _ (ns.sublist List.filter_sublist)
      intro v hv
      obtain ⟨vs,g⟩ := List.mem_filter.mp hv
      exact memCopies.mpr ⟨by simpa using g,(memCopies.mp (sub vs)).2⟩
    simp [lengthCopies,wt] at le
    simp only [ban,List.length_map]
    omega
  obtain ⟨y,avoid,stay⟩ := move x j qs (np.sublist List.filter_sublist)
    (fun p h => pr p (List.mem_filter.mp h).1) safe ban small
  obtain ⟨k,hk,hit⟩ := cv y
  by_cases touched : k ∈ near divides s mods
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (full k touched)
    -- The matched function must choose a divisor of the assigned modulus.
    have div : v.1 ∣ f v := by
      exact of_decide_eq_true (show divides v (f v) = true from edge v hv)
    apply avoid v.1 ((mem _).mpr ⟨v,hv,rfl⟩)
    apply List.mem_map.mpr
    refine ⟨v,List.mem_filter.mpr ⟨hv,by simp⟩,?_⟩
    rw [← Nat.mod_mod_of_dvd (a (f v)) div,←hit,Nat.mod_mod_of_dvd _ div]
  · have kj : k ∈ j := memApart.mpr ⟨hk,touched⟩
    rw [stay k kj] at hit
    have eq := hx k hk hit
    exact touched (eq.symm ▸ (memNear.mpr ⟨hm,u,hu,decide_eq_true d⟩ : m ∈ near divides s mods))
end EP273.Marriage
