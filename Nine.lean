import Ranks
import Alignment

/-! The numerical rank comparison is an explicit input. The implication
to 213 distinct moduli, including passage to a subcover, is formal. -/
namespace EP273.Support
open Marriage
set_option autoImplicit false
set_option maxHeartbeats 3000000

def rankAt (a : Nat → Int) (l : List Nat) (k t : Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ ps : List Nat, ps.Nodup ∧ k ≤ ps.length ∧
      ∀ p ∈ ps, activeOn s p ∧ 7<p ∧ p≤t

abbrev rankNine (a : Nat → Int) (l : List Nat) := rankAt a l 9 25000

/-- Use the charge at any cutoff z. Deficits are paid only once per prime. -/
theorem fromRankAt (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (k t z : Nat) (hk : 0<k) (rank : rankAt a l k t) :
    (z-1)*k < (l.filter (among (fun p => 7<p ∧ p≤t))).length + deficitFrom 7 z := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨ps,np,count,on⟩ := rank s sub ns cs irr
  have h := countSelected a l s ps (fun p => 7<p ∧ p≤t) sub ns cs irr np (by omega) on
  have g := costFrom 7 z ps np (fun q h => ⟨(on q h).1.1,(on q h).2.1⟩)
  have v := Nat.mul_le_mul_left (z-1) count
  omega

theorem fromNine (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (rank : rankNine a l) :
    213 ≤ (l.filter (among (fun p => 7<p ∧ p≤25000))).length := by
  have h := fromRankAt a l nd cv 9 25000 41 (by decide) rank
  have d : deficitFrom 7 41 = 148 := by decide +kernel
  omega

theorem sharper (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (rank : rankAt a l 9 4397) :
    213 ≤ (l.filter (among (fun p => 7<p ∧ p≤4397))).length := by
  have h := fromRankAt a l nd cv 9 4397 41 (by decide) rank
  have d : deficitFrom 7 41 = 148 := by decide +kernel
  omega

end EP273.Support
