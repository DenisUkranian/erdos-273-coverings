import Ranks
import Alignment

/-! The numerical rank comparison is an explicit input. The implication
to 213 distinct moduli, including passage to a subcover, is formal. -/
namespace EP273.Support
open Marriage
set_option autoImplicit false
set_option maxHeartbeats 3000000

def rankNine (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ ps : List Nat, ps.Nodup ∧ 9 ≤ ps.length ∧
      ∀ p ∈ ps, activeOn s p ∧ 7<p ∧ p≤25000

theorem fromNine (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (rank : rankNine a l) :
    213 ≤ (l.filter (among (fun p => 7<p ∧ p≤25000))).length := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨ps,np,count,on⟩ := rank s sub ns cs irr
  have z := countSelected a l s ps (fun p => 7<p ∧ p≤25000) sub ns cs irr np (by omega) on
  have g := costFrom 7 41 ps np (fun q h => ⟨(on q h).1.1,(on q h).2.1⟩)
  have d : deficitFrom 7 41 = 148 := by decide +kernel
  rw [d] at g
  omega

end EP273.Support
