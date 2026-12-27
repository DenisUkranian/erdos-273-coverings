import Smooth20

namespace EP273.RowProof
open Classical
set_option autoImplicit false

/-- No division into families, common period or numerical bound
is required as an input. On the resulting period each fee equals L/m. -/
theorem cover20 (l : List Nat) (a : Nat → Int) (nd : l.Nodup)
    (ok : ∀ m ∈ l, eligible m) (cv : coversZ a l) :
    ∃ L : Nat, 0<L ∧ (∀ m ∈ l, m ∣ L) ∧
      88506643*L ≤ 1764000000 * wt (roughPart l) (fee L) ∧
      L < 20 * wt (roughPart l) (fee L) := by
  have pos (m : Nat) (hm : m ∈ l) := Nat.lt_of_lt_of_le (by decide : 0<4) (ok m hm).1
  obtain ⟨b,pb,div⟩ := periodFor l pos
  have dv (m : Nat) (hm : m ∈ l) : m ∣ size (945*b) :=
    Nat.dvd_trans (div m hm) (Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left b 945) (Nat.dvd_mul_right (945*b) 10000000))
      (Nat.dvd_mul_left _ 5040))
  let s := l.filter fun m => decide (smooth m)
  have mem (m : Nat) : m ∈ s ++ roughPart l ↔ m ∈ l := by
    simp only [s,roughPart,List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (⟨u,_⟩|⟨u,_⟩) <;> exact u
    · intro u
      rcases Classical.em (smooth m) with h|h
      · exact .inl ⟨u,h⟩
      · exact .inr ⟨u,h⟩
  have cv' : coversZ a (s ++ roughPart l) := by
    intro x
    obtain ⟨m,h,u⟩ := cv x
    exact ⟨m,(mem m).mpr h,u⟩
  have price := reciprocal20 s (roughPart l) a (nd.sublist List.filter_sublist)
    (fun m hm => ⟨ok m (List.mem_filter.mp hm).1,of_decide_eq_true (List.mem_filter.mp hm).2⟩)
    (fun m hm => pos m (List.mem_filter.mp hm).1) b (fun m hm => dv m ((mem m).mp hm)) cv'
  have hp : 0 < size (945*b) := by unfold size; omega
  exact ⟨size (945*b),hp,dv,price,by omega⟩

end EP273.RowProof

namespace EP273.Distortion
set_option autoImplicit false

theorem budget20 (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size (945*b)) (t : List Step) (ok : legal (size (945*b)) t)
    (cv : coversZ a (l ++ labels t)) :
    88506643 * (size (945*b) * scale t) ≤ 1764000000 * budget (size (945*b)) t :=
  budgetFromRows a l (945*b) (by omega) dv t ok cv _ _ (RowProof.density20 l _ nd eligibleHead b dv)

end EP273.Distortion
