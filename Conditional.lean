import Support
import Reduction

/-! A conditional step. No instance of PriceHypothesis is asserted in this file. -/
namespace EP273.Support
open Marriage
set_option maxHeartbeats 2800000

noncomputable def large (m : Nat) : Bool := by
  classical
  exact decide (∃ q, prime q ∧ 103 < q ∧ q ∣ m)

theorem isLarge (m q : Nat) (pr : prime q) (gt : 103 < q) (d : q ∣ m) :
    large m = true := by
  classical
  unfold large
  exact decide_eq_true ⟨q,pr,gt,d⟩

def reduced (a : Nat → Int) : RS := fun m => (a m % (m : Int)).toNat

/-- The missing external statement for the specific moduli and residues.
Only irredundant subcovers have to be tested. All inequalities use billionths. -/
def PriceHypothesis (a : Nat → Int) (l : List Nat) : Prop :=
  ∀ s : List Nat, s ⊆ l → s.Nodup → covers (reduced a) s → essential (reduced a) s →
    ∃ ps : List Nat, ps.Nodup ∧ (∀ q ∈ ps, prime q ∧ 103 < q) ∧
      (∀ q ∈ ps, ∃ m ∈ s, q ∣ m) ∧ (∃ q ∈ ps, 173 < q) ∧
      122040000*den103 ≤ num103*1000000000 + wt ps cap*den103

/-- Conditional on the external estimates, even an initially redundant cover
has at least 1183 moduli containing a prime greater than 103. -/
theorem conditionalBound (a : Nat → Int) (l : List Nat) (nd : l.Nodup)
    (cv : coversZ a l) (external : PriceHypothesis a l) :
    1183 ≤ (l.filter large).length := by
  obtain ⟨s,sub,ns,cs,irr⟩ := shrink (reduced a) l (restrictNat a l cv) nd
  obtain ⟨ps,np,ok,act,e,est⟩ := external s sub ns cs irr
  have h := residual ps est
  have p := nine ps np e h
  have iw := incidence _ s ps cs irr ns np (by omega) (fun q hq => (ok q hq).1) act
  have le : (near divides (copies ps) s).length ≤ (l.filter large).length := by
    apply lenSub _ _ (ns.sublist List.filter_sublist)
    intro m hm
    obtain ⟨ms,v,hv,d⟩ := memNear.mp hm
    have t := ok v.1 (memCopies.mp hv).1
    exact List.mem_filter.mpr ⟨sub ms,isLarge m v.1 t.1 t.2 (of_decide_eq_true d)⟩
  have := slots ps np e h ok
  omega
end EP273.Support
