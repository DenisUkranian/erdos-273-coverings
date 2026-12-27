import PairBound
import PairData
/-! Every covering by distinct eligible moduli needs at least
31 moduli divisible by a prime greater than seven. -/
namespace EP273.Rotation
open Marriage Support
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem smallPair (q r : Nat) (hq : prime q) (hr : prime r) (g : 7<q) (lt : q<r)
    (size : q+r ≤ 31) : ∃ c, good q r c := by
  have small (p : Nat) (h : prime p) (lo : 7<p) (up : p≤23) :
      p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
    have x := h.2 2 (by decide)
    have y := h.2 3 (by decide)
    have a : ¬2∣p := fun d => (by omega : 2≠p) (x d)
    have b : ¬3∣p := fun d => (by omega : 3≠p) (y d)
    omega
  have a := small q hq g (by omega)
  have b := small r hr (by omega) (by omega)
  have list : (q=11 ∧ r=13) ∨ (q=11 ∧ r=17) ∨ (q=11 ∧ r=19) ∨ (q=13 ∧ r=17) := by omega
  rcases list with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,plan11_13_ok⟩
  · exact ⟨_,plan11_17_ok⟩
  · exact ⟨_,plan11_19_ok⟩
  · exact ⟨_,plan13_17_ok⟩

theorem thirtyOne (l : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : coversZ a l) :
    31 ≤ (l.filter (among (fun q => 7<q))).length := by
  classical
  apply Nat.le_of_not_gt
  intro few
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  have legal (m : Nat) (h : m ∈ s) := ok m (sub h)
  obtain ⟨q,r,hq,hr,lt⟩ := twoNat s _ ns legal cs
  have inc (ps : List Nat) (np : ps.Nodup) (nn : 0 < ps.length)
      (on : ∀ p ∈ ps, occurs s p) :
      wt ps (fun p => p-1) < (l.filter (among (fun p => 7<p))).length :=
    countSelected a l s ps (fun p => 7<p) sub ns cs irr np nn
      (fun p h => ⟨⟨(on p h).1,(on p h).2.2⟩,(on p h).2.1⟩)
  have o (p : Nat) (h : p ∈ [q,r]) : occurs s p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact hq
    · exact hr
  have y := inc [q,r] (by simp [Nat.ne_of_lt lt]) (by simp) o
  simp only [wt] at y
  have sp (m : Nat) (hm : m ∈ s) : supported q r m := by
    intro p hp g d
    by_cases u : p=q
    · exact .inl u
    by_cases v : p=r
    · exact .inr v
    have np : [p,q,r].Nodup := by simp [u,v,Nat.ne_of_lt lt]
    have all (b : Nat) (h : b ∈ [p,q,r]) : occurs s b := by
      rcases List.mem_cons.mp h with rfl|z
      · exact ⟨hp,g,m,hm,d⟩
      exact o b z
    have z := inc [p,q,r] np (by simp) all
    have low := costFrom 7 17 [p,q,r] np (fun b h => ⟨(all b h).1,(all b h).2.1⟩)
    rw [show deficitFrom 7 17 = 10 from by decide +kernel,
      show [p,q,r].length = 3 from rfl] at low
    omega
  obtain ⟨c,hc⟩ := smallPair q r hq.1 hr.1 hq.2.1 lt (by omega)
  have b := pairBound (reduced a) s q r hq.1 hr.1 hq.2.1 lt c hc ns legal sp cs
  have le : (s.filter (touches q r)).length ≤ (l.filter (among (fun p => 7<p))).length := by
    apply lenSub _ _ (ns.sublist List.filter_sublist)
    intro m hm
    obtain ⟨h,t⟩ := List.mem_filter.mp hm
    apply List.mem_filter.mpr
    refine ⟨sub h,?_⟩
    unfold among
    apply decide_eq_true
    rcases of_decide_eq_true t with d|d
    · exact ⟨q,hq.1,hq.2.1,d⟩
    · exact ⟨r,hr.1,hr.2.1,d⟩
  exact (Nat.not_lt_of_le (Nat.le_trans b le)) few

end EP273.Rotation
