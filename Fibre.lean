import Pairs
/-! The mass left in a single progression detects precisely whether that
progression contains an uncovered integer. The same recursion works for
every legal schedule and every choice of caps. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 2400000

def liveMass (a : RS) (x L : Nat) : List Step → Nat
  | [] => 1
  | u::t =>
    let s := children a x L u
    u.share s.length * wt s (fun j => liveMass a (x+L*j) (L*u.q) t)

theorem childCount (a : RS) (x L : Nat) (u : Step) :
    (children a x L u).length ≤ u.q := by
  have h : (children a x L u).Sublist (List.range u.q) := List.filter_sublist
  simpa using h.length_le

theorem balanceAt (a : RS) (x L : Nat) (t : List Step) :
    loss a x L t + liveMass a x L t = scale t := by
  induction t generalizing x L with
  | nil => rfl
  | cons u t ih =>
    let s := children a x L u
    have z := sumConstant (s := s)
      (fun j => loss a (x+L*j) (L*u.q) t + liveMass a (x+L*j) (L*u.q) t)
      (scale t) (fun j _ => ih _ _)
    rw [wtPlus] at z
    simp only [loss,liveMass,scale,←Nat.add_assoc]
    rw [Nat.add_assoc, ←Nat.mul_add,z,←Nat.mul_assoc, Nat.mul_comm (u.share _),
      ←Nat.add_mul,conserved u _ (childCount a x L u)]

theorem wtSingle (s : List Nat) (f : Nat → Nat) (x : Nat) (hx : x ∈ s) :
    f x ≤ wt s f := by
  simpa [wt] using wtSub f [x] s (by simp) (by simpa)

theorem childPositive (u : Step) (s : Nat) (hp : 0<s) (hs : s≤u.q)
    (d : 0<u.den) (g : u.den≤u.num) : 0<u.share s := by
  apply Nat.lt_min.mpr
  refine ⟨Nat.mul_pos (Nat.lt_of_lt_of_le d g) (commonPos _),Nat.div_pos ?_ hp⟩
  exact Nat.le_trans hs (Nat.le_trans (Nat.le_mul_of_pos_left _ d)
    (Nat.le_mul_of_pos_right _ (commonPos _)))

theorem pathPositive (a : RS) (x L : Nat) (t : List Step) (ok : legal L t)
    (i : Nat) (free : ∀ m ∈ labels t, (x+L*i)%m ≠ a m%m) :
    0 < liveMass a x L t := by
  induction t generalizing x L i with
  | nil => exact Nat.zero_lt_one
  | cons u t ih =>
    obtain ⟨q,d,g,dv,rest⟩ := ok
    let j := i%u.q
    let y := x+L*j
    have eq : y+L*u.q*(i/u.q) = x+L*i := by
      unfold y j
      rw [Nat.mul_assoc,Nat.add_assoc,←Nat.mul_add,Nat.mod_add_div]
    have hj : j ∈ children a x L u := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (Nat.mod_lt i q), List.all_eq_true.mpr ?_⟩
      intro m hm
      apply decide_eq_true
      have z := free m (List.mem_append.mpr (.inl hm))
      rw [←eq,stay (dv m hm)] at z
      exact z
    have z := ih y (L*u.q) rest (i/u.q) (fun m hm => by
      rw [eq]
      exact free m (List.mem_append.mpr (.inr hm)))
    apply Nat.mul_pos (childPositive u _ (List.length_pos_of_mem hj) (childCount a x L u) d g)
    exact Nat.lt_of_lt_of_le z (wtSingle _ (fun k => liveMass a (x+L*k) (L*u.q) t) j hj)

theorem liveIff (a : RS) (x L : Nat) (t : List Step) (ok : legal L t) :
    0 < liveMass a x L t ↔ ∃ i, ∀ m ∈ labels t, (x+L*i)%m ≠ a m%m := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro no
    have all (i : Nat) : ∃ m ∈ labels t, (x+L*i)%m = a m%m := by
      apply Classical.byContradiction
      intro bad
      exact no ⟨i,fun m hm eq => bad ⟨m,hm,eq⟩⟩
    have h := fullLoss a x L t ok all
    have := balanceAt a x L t
    omega
  · rintro ⟨i,free⟩
    exact pathPositive a x L t ok i free


/-- After computing live mass for the tail alone, its positive support on
the initial holes is the exact finite target for the remaining labels. -/
def target (a : RS) (head : List Nat) (L : Nat) (t : List Step) :=
  (roots a head L).filter (fun x => decide (0 < liveMass a x L t))

theorem targetIff (a : RS) (head extra : List Nat) (L : Nat) (t : List Step)
    (lp : 0<L) (dv : ∀ m ∈ head ++ extra, m ∣ L) (ok : legal L t) :
    covers a ((head ++ extra) ++ labels t) ↔
      ∀ x ∈ target a head L t, ∃ m ∈ extra, x%m=a m%m := by
  constructor
  · intro cv x hx
    obtain ⟨root,pos⟩ := List.mem_filter.mp hx
    obtain ⟨i,free⟩ := (liveIff a x L t ok).mp (of_decide_eq_true pos)
    obtain ⟨m,hm,e⟩ := cv (x+L*i)
    rcases List.mem_append.mp hm with h|h
    · rw [stay (dv m h)] at e
      rcases List.mem_append.mp h with b|b
      · exact ((of_decide_eq_true
          (List.all_eq_true.mp (List.mem_filter.mp root).2 m b)) e).elim
      · exact ⟨m,b,e⟩
    · exact (free m h e).elim
  · intro fill y
    apply Classical.byContradiction
    intro no
    have clear (m : Nat) (hm : m ∈ head ++ extra) : (y%L)%m ≠ a m%m := by
      rw [Nat.mod_mod_of_dvd _ (dv m hm)]
      exact fun e => no ⟨m,List.mem_append.mpr (.inl hm),e⟩
    have root : y%L ∈ roots a head L := by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt y lp),
        List.all_eq_true.mpr (fun m hm =>
          decide_eq_true (clear _ (List.mem_append.mpr (.inl hm))))⟩
    have pos := pathPositive a (y%L) L t ok (y/L) (fun m hm => by
      rw [Nat.mod_add_div]
      exact fun e => no ⟨m,List.mem_append.mpr (.inr hm),e⟩)
    obtain ⟨m,hm,e⟩ := fill _ (List.mem_filter.mpr ⟨root,decide_eq_true pos⟩)
    exact clear m (List.mem_append.mpr (.inr hm)) e

end EP273.Distortion
