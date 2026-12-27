import Fourteen

/-! General conversion of prime counts to modulus counts, with a free cutoff. -/
namespace EP273.Support
open Marriage

def candidatesFrom (floor z : Nat) := (List.range z).filter
  (fun n => decide (floor < n) && screen n)

def deficitFrom (floor z : Nat) := wt (candidatesFrom floor z) (fun q => z-q)

theorem costFrom (floor z : Nat) (ps : List Nat) (nd : ps.Nodup)
    (ok : ∀ q ∈ ps, prime q ∧ floor < q) :
    (z-1)*ps.length ≤ wt ps (fun q => q-1) + deficitFrom floor z := by
  let c := fun q => z-q
  have lhs (s : List Nat) :
      (z-1)*s.length ≤ wt s (fun q => q-1) + wt s c := by
    induction s with
    | nil => simp [wt]
    | cons q s ih =>
      rw [wt,wt,List.length_cons,Nat.mul_succ]
      dsimp [c] at *
      omega
  have eq (s : List Nat) : wt s c = wt (s.filter (fun q => decide (q<z))) c := by
    induction s with
    | nil => rfl
    | cons q s ih =>
      by_cases t : q<z
      · simp [wt, t, ih]
      · have h : c q = 0 := by unfold c; omega
        simp [wt, t, ih,h]
  have b : wt ps c ≤ deficitFrom floor z := by
    rw [eq ps]
    apply wtSub _ _ _ (nd.sublist List.filter_sublist)
    intro q h
    obtain ⟨hq,t⟩ := List.mem_filter.mp h
    obtain ⟨p,a⟩ := ok q hq
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true t),
      ?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨a,List.all_eq_true.mpr ?_⟩
    intro d hd
    apply decide_eq_true
    by_cases g : 1 < d
    · right
      intro e
      exact (Nat.ne_of_lt (List.mem_range.mp hd)) (p.2 d g (Nat.dvd_of_mod_eq_zero e))
    · exact .inl (by omega)
  exact Nat.le_trans (lhs ps) (Nat.add_le_add_left b _)


abbrev candidates := candidatesFrom 103
abbrev deficit := deficitFrom 103

theorem costLower (z : Nat) (ps : List Nat) (nd : ps.Nodup)
    (ok : ∀ q ∈ ps, prime q ∧ 103 < q) :
    (z-1)*ps.length ≤ wt ps (fun q => q-1) + deficit z :=
  costFrom 103 z ps nd ok

def CountHypothesis (a : Nat → Int) (l : List Nat) (k : Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ ps : List Nat, ps.Nodup ∧ (∀ q ∈ ps, prime q ∧ 103 < q) ∧
      (∀ q ∈ ps, ∃ m ∈ s, q ∣ m) ∧ k ≤ ps.length

theorem fromCount (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (z k : Nat) (hk : 0<k) (external : CountHypothesis a l k) :
    (z-1)*k < (l.filter large).length + deficit z := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨ps,np,ok,act,size⟩ := external s sub ns cs irr
  have a1 := incidence _ s ps cs irr ns np (by omega) (fun q hq => (ok q hq).1) act
  have le : (near divides (copies ps) s).length ≤ (l.filter large).length := by
    apply lenSub _ _ (ns.sublist List.filter_sublist)
    intro m hm
    obtain ⟨ms,v,hv,d⟩ := memNear.mp hm
    have t := ok v.1 (memCopies.mp hv).1
    exact List.mem_filter.mpr ⟨sub ms,isLarge m v.1 t.1 t.2 (of_decide_eq_true d)⟩
  have := Nat.le_trans (Nat.mul_le_mul_left (z-1) size) (costLower z ps np ok)
  omega

set_option maxHeartbeats 5000000 in
theorem fromFifteen (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (external : CountHypothesis a l 15) : 2169 ≤ (l.filter large).length := by
  have d : deficit 181 = 532 := by decide +kernel
  have g := fromCount a l nd cv 181 15 (by decide) external
  omega

set_option maxHeartbeats 6000000 in
theorem fromSixteen (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (external : CountHypothesis a l 16) : 2359 ≤ (l.filter large).length := by
  have d : deficit 191 = 682 := by decide +kernel
  have g := fromCount a l nd cv 191 16 (by decide) external
  omega
end EP273.Support
