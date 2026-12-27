import Moment

/-! Exact projection onto an earlier period, with an arbitrary non-coprime multiplier. -/
namespace EP273.Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem descend {x y m g : Nat} (d : g ∣ m) (e : x%m = y%m) : x%g=y%g := by
  rw [← Nat.mod_mod_of_dvd x d,e,Nat.mod_mod_of_dvd _ d]

theorem diff {x y m : Nat} (e : x%m=y%m) : m ∣ x-y := by
  conv => rhs; lhs; rw [← Nat.mod_add_div x m]
  conv => rhs; rhs; rw [← Nat.mod_add_div y m]
  rw [e,Nat.add_sub_add_left]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

def period (L m : Nat) := L.lcm m / L

theorem mulPeriod (L m : Nat) : L*period L m = L.lcm m :=
  Nat.mul_div_cancel' (Nat.dvd_lcm_left L m)

theorem periodDiv {L m q : Nat} (lp : 0<L) (dvd : m ∣ L*q) : period L m ∣ q := by
  apply Nat.dvd_of_mul_dvd_mul_left lp
  rw [mulPeriod]
  exact Nat.lcm_dvd (Nat.dvd_mul_right L q) dvd

theorem periodDiff {x L m i j : Nat} (lp : 0<L)
    (e : (x+L*i)%m=(x+L*j)%m) : period L m ∣ i-j := by
  have h := diff e
  rw [Nat.add_sub_add_left,← Nat.mul_sub] at h
  apply Nat.dvd_of_mul_dvd_mul_left lp
  rw [mulPeriod]
  exact Nat.lcm_dvd (Nat.dvd_mul_right _ _) h

theorem sameBlock {i j p : Nat} (hp : 0<p) (e : i/p=j/p)
    (d : p ∣ i-j) : i ≤ j := by
  have h := Nat.mod_add_div i p
  have k := Nat.mod_add_div j p
  rw [e] at h
  have := Nat.mod_lt i hp
  by_cases t : i ≤ j
  · exact t
  · have := Nat.le_of_dvd (by omega : 0<i-j) d
    omega

def selected (a : RS) (x L m : Nat) (j : Nat) := decide ((x+L*j)%m=a m%m)

theorem projected (a : RS) (x L m q : Nat) (lp : 0<L) (qp : 0<q)
    (dv : m ∣ L*q) (s : List Nat) (nd : s.Nodup) (sub : s ⊆ List.range q) :
    (s.filter (selected a x L m)).length ≤ q/period L m := by
  let f := fun i => i/period L m
  have d := periodDiv lp dv
  have p := Nat.pos_of_dvd_of_pos d qp
  have inj : ∀ i ∈ s.filter (selected a x L m), ∀ j ∈ s.filter (selected a x L m),
      f i=f j → i=j := by
    intro i hi j hj e
    have a1 := of_decide_eq_true (List.mem_filter.mp hi).2
    have a2 := of_decide_eq_true (List.mem_filter.mp hj).2
    have h := a1.trans a2.symm
    exact Nat.le_antisymm (sameBlock p e (periodDiff lp h))
      (sameBlock p e.symm (periodDiff lp h.symm))
  have h := lenSub _ (List.range (q/period L m))
    (ndMap f (nd.sublist List.filter_sublist) inj) (by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      apply List.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul p).mpr
      rw [Nat.div_mul_cancel d]
      exact List.mem_range.mp (sub (List.mem_filter.mp hj).1))
  simpa using h

def contribution (a : RS) (x L q m : Nat) :=
  if x%(L.gcd m)=a m%(L.gcd m) then q/period L m else 0

theorem oneClass (a : RS) (x L m q : Nat) (lp : 0<L) (qp : 0<q)
    (dv : m ∣ L*q) (s : List Nat) (nd : s.Nodup) (sub : s ⊆ List.range q) :
    (s.filter (selected a x L m)).length ≤ contribution a x L q m := by
  unfold contribution
  split
  · exact projected a x L m q lp qp dv s nd sub
  next miss =>
    by_cases h : (s.filter (selected a x L m)).length ≤ 0
    · exact h
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _
      (List.length_pos_iff.mp (Nat.lt_of_not_ge h))
    have e := descend (Nat.gcd_dvd_right L m) (of_decide_eq_true (List.mem_filter.mp hi).2)
    rw [stay (Nat.gcd_dvd_left L m)] at e
    contradiction

theorem manyClasses (a : RS) (x L q : Nat) (lp : 0<L) (qp : 0<q)
    (l s : List Nat) (dv : ∀ m ∈ l, m ∣ L*q) (nd : s.Nodup) (sub : s ⊆ List.range q) :
    s.length ≤ (s.filter (fun j => away a l (x+L*j))).length +
      wt l (contribution a x L q) := by
  induction l generalizing s with
  | nil =>
    have h : s.filter (fun _ => true) = s := List.filter_eq_self.mpr (by simp)
    simp [away,wt,h]
  | cons m l ih =>
    let t := free s (selected a x L m)
    have d := del s (selected a x L m)
    have u := oneClass a x L m q lp qp (dv m (by simp)) s nd sub
    have v := ih t (fun r hr => dv r (by simp [hr])) (nd.sublist List.filter_sublist)
      (fun _ h => sub (List.mem_filter.mp h).1)
    have eq : t.filter (fun j => away a l (x+L*j)) =
        s.filter (fun j => away a (m::l) (x+L*j)) := by
      simp [t,free,selected,List.filter_filter,away,Bool.and_comm]
    rw [eq] at v
    change s.length ≤ t.length + _ at d
    rw [wt]
    omega

/-- On valid blocks this uses only projections, with no access to the union. -/
def load (a : RS) (x L : Nat) (u : Step) :=
  if 0<L ∧ 0<u.q ∧ u.mods.all (fun m => decide (m ∣ L*u.q)) then
    wt u.mods (contribution a x L u.q)
  else u.q

theorem blocked (a : RS) (x L : Nat) (u : Step) :
    u.q - (children a x L u).length ≤ load a x L u := by
  unfold load
  split
  next h =>
    have v := manyClasses a x L u.q h.1 h.2.1 u.mods (List.range u.q)
      (fun m hm => of_decide_eq_true (List.all_eq_true.mp h.2.2 m hm))
      List.nodup_range (fun _ g => g)
    rw [List.length_range] at v
    unfold children
    omega
  · exact Nat.sub_le _ _

theorem projectedMoment (a : RS) (l : List Nat) (L : Nat) (t : List Step)
    (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t) (cv : covers a (l ++ labels t)) :
    missed a l L * scale t ≤ wt (roots a l L) (fun x => price a (load a) x L t) :=
  necessaryMoment a _ l L t dv ok (blocked a) cv
end EP273.Distortion
