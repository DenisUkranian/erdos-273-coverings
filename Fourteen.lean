import Conditional
namespace EP273.Support
open Marriage

def first13 := [107,109,113,127,131,137,139,149,151,157,163,167,173]
def cut (q : Nat) := 179-q

theorem earlyList (q : Nat) (p : prime q) (h : 103 < q) (lt : q < 179) : q ∈ first13 := by
  have k : screen179 q = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have := Nat.lt_of_lt_of_le (List.mem_range.mp hd) (Nat.min_le_right 14 q)
    apply decide_eq_true
    by_cases g : 1 < d
    · right
      intro eq
      exact (Nat.ne_of_lt this) (p.2 d g (Nat.dvd_of_mod_eq_zero eq))
    · exact .inl (by omega)
  have f : ∀ n : Fin 179, 103 < n.val → screen179 n.val = true →
       n.val ∈ first13 := by decide +kernel
  exact f ⟨q,lt⟩ h k

theorem minimumWeight (ps : List Nat) (nd : ps.Nodup)
    (ok : ∀ q ∈ ps, prime q ∧ 103 < q) :
    178*ps.length ≤ wt ps (fun q => q-1) + 504 := by
  have eq (s : List Nat) (hs : ∀ q ∈ s, prime q ∧ 103 < q) :
      wt s cut = wt (s.filter first13.contains) cut := by
    induction s with
    | nil => rfl
    | cons q t ih =>
      have e := ih (fun i hi => hs i (by simp [hi]))
      by_cases y : q ∈ first13
      · simp [List.filter_cons,wt,y,e]
      · have hp := hs q (by simp)
        have g : ¬q<179 := fun h => y (earlyList q hp.1 hp.2 h)
        have z : cut q = 0 := by unfold cut; omega
        simp [List.filter_cons,wt,y,e,z]
  have hb : wt ps cut ≤ wt first13 cut := by
    rw [eq ps ok]
    apply wtSub _ _ _ (nd.sublist List.filter_sublist)
    intro q hq
    simpa using (List.mem_filter.mp hq).2
  have hd : wt first13 cut = 504 := by decide +kernel
  have y (s : List Nat) : 178*s.length ≤ wt s (fun q => q-1) + wt s cut := by
    induction s with
    | nil => simp [wt]
    | cons q s ih =>
      simp only [wt,List.length_cons,cut]
      omega
  have := y ps
  omega

/-- Every irredundant integer cover with k distinct prime divisors above 103
has at least 178k - 503 moduli with a prime factor above 103. -/
theorem linearBound (a : Nat → Int) (l ps : List Nat)
    (nd : l.Nodup) (pos : ∀ m ∈ l, 0<m) (cv : coversZ a l) (irr : irredZ a l)
    (np : ps.Nodup) (ok : ∀ q ∈ ps, prime q ∧ 103 < q)
    (act : ∀ q ∈ ps, ∃ m ∈ l, q ∣ m) :
    178*ps.length ≤ (l.filter large).length + 503 := by
  by_cases h : 0 < ps.length
  · have a1 := incidenceZ a l ps cv irr nd np h (fun q hq => (ok q hq).1) act pos
    have le : (near divides (copies ps) l).length ≤ (l.filter large).length := by
      apply lenSub _ _ (nd.sublist List.filter_sublist)
      intro m hm
      obtain ⟨ms,v,hv,d⟩ := memNear.mp hm
      have t := ok v.1 (memCopies.mp hv).1
      exact List.mem_filter.mpr ⟨ms,isLarge m v.1 t.1 t.2 (of_decide_eq_true d)⟩
    have := minimumWeight ps np ok
    omega
  · omega

/-- Input required from the external numerical work. -/
def FourteenHypothesis (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ ps : List Nat, ps.Nodup ∧ (∀ q ∈ ps, prime q ∧ 103 < q) ∧
      (∀ q ∈ ps, ∃ m ∈ s, q ∣ m) ∧ 14 ≤ ps.length

theorem fromFourteen (a : Nat → Int) (l : List Nat) (nd : l.Nodup)
    (cv : coversZ a l) (external : FourteenHypothesis a l) :
    1989 ≤ (l.filter large).length := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨ps,np,ok,act,size⟩ := external s sub ns cs irr
  have a1 := incidence _ s ps cs irr ns np (by omega) (fun q hq => (ok q hq).1) act
  have le : (near divides (copies ps) s).length ≤ (l.filter large).length := by
    apply lenSub _ _ (ns.sublist List.filter_sublist)
    intro m hm
    obtain ⟨ms,v,hv,d⟩ := memNear.mp hm
    have t := ok v.1 (memCopies.mp hv).1
    exact List.mem_filter.mpr ⟨sub ms,isLarge m v.1 t.1 t.2 (of_decide_eq_true d)⟩
  have := minimumWeight ps np ok
  omega
end EP273.Support
