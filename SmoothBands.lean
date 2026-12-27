import ExtraSavings
import Bands
import ProfileBudget

/-! Consequences for integer covers. -/
namespace EP273.Distortion
set_option autoImplicit false

theorem strongerBudget (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t)) :
    37664976 * (size b * scale t) ≤ 1000000000 * budget (size b) t :=
  budgetFromRows a l b hb dv t ok cv _ _ (RowProof.stronger l _ nd eligibleHead b dv).1

namespace Bands

def increment (p : Nat) : Nat :=
  if p = 121111 then 12135 else if p ∈ Profiles.pair then 3702 else 2200

/-- All seven cases use a proved smooth lower bound. Only the
upper estimate for the loss remains as a numerical premise. -/
theorem seven (r : Row) (hr : r ∈ rows)
    (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (smoothHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t))
    (hp : Profiles.profile (fun m => (a m % (m : Int)).toNat) ∈ Profiles.outer ++ Profiles.pair)
    (upper : 10^15 * totalLoss (fun m => (a m % (m : Int)).toNat) l (size b) t ≤
      (r.early + r.excess + 800000000*suffixCount t r) * (size b * scale t)) :
    r.count + increment (Profiles.profile (fun m => (a m % (m : Int)).toNat)) ≤ suffixCount t r := by
  have pos : 0 < size b := Nat.mul_pos (by decide) (Nat.mul_pos hb (by decide))
  apply necessary r hr _ a l (size b) t pos dv ok cv _ upper
  obtain ⟨_,v,w,x⟩ := RowProof.stronger l (fun m => (a m % (m : Int)).toNat) nd smoothHead b dv
  unfold increment
  split
  · rename_i g
    have := w g
    omega
  split
  · rename_i g
    have := v g
    omega
  have := x hp
  omega

end Bands
end EP273.Distortion

namespace EP273.RowProof
set_option autoImplicit false

theorem strongerReciprocal (l extra : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m ∧ smooth m) (pos : ∀ m ∈ extra, 0<m)
    (b : Nat) (div : ∀ m ∈ l ++ extra, m ∣ size b)
    (cv : coversZ a (l ++ extra)) : 37664976 * size b ≤ 1000000000 * wt extra (fee (size b)) := by
  let r : RS := fun m => (a m % (m : Int)).toNat
  have h := (stronger l r nd ok b (fun m hm => div m (List.mem_append_left _ hm))).1
  refine Nat.le_trans h (Nat.mul_le_mul_left _ ?_)
  apply unionFee r _ _ _ (List.nodup_range.sublist List.filter_sublist)
    (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1) pos
    (fun m hm => div m (List.mem_append_right _ hm))
  intro x hx
  obtain ⟨m,hm,hit⟩ := restrictNat a _ cv x
  rcases List.mem_append.mp hm with h1 | h2
  · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m h1)) hit).elim
  · exact ⟨m,h2,hit⟩

end EP273.RowProof
