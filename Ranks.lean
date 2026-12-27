import SupportSize

/-! Combining information from both ends of the prime support.
RankInput is a numerical hypothesis. No numerical result is an axiom. -/
namespace EP273.Support
open Marriage
set_option autoImplicit false
set_option maxHeartbeats 6000000

def activeOn (s : List Nat) (p : Nat) := prime p ∧ ∃ m ∈ s, p ∣ m

def RankInput (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ p q r, activeOn s p ∧ activeOn s q ∧ activeOn s r ∧
      7<p ∧ p<q ∧ q<r ∧ p≤29 ∧ q≤67 ∧ r≤271

noncomputable def among (P : Nat → Prop) (m : Nat) : Bool := by
  classical
  exact decide (∃ p, prime p ∧ P p ∧ p ∣ m)

theorem countSelected (a : Nat → Int) (l s ps : List Nat) (P : Nat → Prop)
    (sub : s ⊆ l) (ns : s.Nodup) (cs : covers (reduced a) s) (irr : essential (reduced a) s)
    (np : ps.Nodup) (nn : 0<ps.length) (on : ∀ q ∈ ps, activeOn s q ∧ P q) :
    wt ps (fun p => p-1) < (l.filter (among P)).length := by
  classical
  have b := incidence _ s ps cs irr ns np nn (fun q h => (on q h).1.1)
    (fun q h => (on q h).1.2)
  apply Nat.lt_of_lt_of_le b
  apply lenSub _ _ (ns.sublist List.filter_sublist)
  intro m hm
  obtain ⟨ms,v,hv,d⟩ := memNear.mp hm
  obtain ⟨⟨pr,_⟩,prop⟩ := on v.1 (memCopies.mp hv).1
  exact List.mem_filter.mpr ⟨sub ms,decide_eq_true ⟨v.1,pr,prop,of_decide_eq_true d⟩⟩

theorem smallPrimes (p q r : Nat) (hp : prime p) (hq : prime q) (hr : prime r)
    (lo : 7<p) (pq : p<q) (qr : q<r) : 11≤p ∧ 13≤q ∧ 17≤r := by
  have g (x : Nat) (h : prime x) :
      x≠8 ∧ x≠9 ∧ x≠10 ∧ x≠12 ∧ x≠14 ∧ x≠15 ∧ x≠16 := by
    have u := h.2 2 (by decide)
    have v := h.2 3 (by decide)
    omega
  have a := g p hp
  have b := g q hq
  have c := g r hr
  omega

theorem fromRanks (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (rank : RankInput a l) : 39 ≤ (l.filter (among (fun p => 7<p ∧ p≤271))).length := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨p,q,r,u,v,w,lo,pq,qr,_,_,hi⟩ := rank s sub ns cs irr
  have g := smallPrimes p q r u.1 v.1 w.1 lo pq qr
  have h := countSelected a l s [p,q,r] (fun p => 7<p ∧ p≤271) sub ns cs irr
    (by simp; omega) (by simp) (by
      intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨u,by omega⟩
      · exact ⟨v,by omega⟩
      · exact ⟨w,by omega⟩)
  simp only [wt] at h
  omega

theorem fromBoth (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (rank : RankInput a l) (big : CountHypothesis a l 16) :
    2381 ≤ (l.filter (among (fun p => 7<p))).length := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨p,q,r,u,v,w,lo,pq,qr,_,hi,_⟩ := rank s sub ns cs irr
  obtain ⟨ps,np,ok,act,sz⟩ := big s sub ns cs irr
  have g := smallPrimes p q r u.1 v.1 w.1 lo pq qr
  have ex (x : Nat) (hx : x≤q) : x∉ps := by
    intro m
    have := (ok _ m).2
    omega
  have n : (p::q::ps).Nodup := by
    simp [ex p (by omega),ex q (by omega),np,Nat.ne_of_lt pq]
  have h := countSelected a l s (p::q::ps) (fun p => 7<p) sub ns cs irr n (by simp) (by
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨u,lo⟩
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨v,by omega⟩
    exact ⟨⟨(ok i h).1,act i h⟩,Nat.lt_trans (by decide) (ok i h).2⟩)
  have z := costLower 191 ps np ok
  have d : deficit 191 = 682 := by decide +kernel
  simp only [wt] at h
  omega

end EP273.Support
