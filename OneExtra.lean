import OneData
import Marginal
/-! Density left by all eligible moduli supported on 2, 3, 5, 7
and one further prime. There is no exponent bound. -/
namespace EP273.Rotation
open Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem density (a : RS) (l : List Nat) (q b : Nat) (hq : 7<q) (p : prime q) (pb : 0<b)
    (nd : l.Nodup) (ok : ∀ m ∈ l, eligible m ∧ (smooth m ∨ layer q m))
    (dq : q ∣ size (945*b)) (dv : ∀ m ∈ l, m ∣ size (945*b)) :
    size (945*b) < 1000*missed a l (size (945*b)) := by
  let L := size (945*b)
  let n := 5040*(945*b)
  have eq : L = n*10000000 := (Nat.mul_assoc _ _ _).symm
  have pn : 0<n := by unfold n; omega
  have pl : 0<L := by omega
  obtain ⟨cheap,c,mult,check,arith⟩ := complete q p hq
  let s := l.filter fun m => decide (smooth m)
  let rest := l.filter fun m => decide (¬smooth m ∧ m ∉ cheap)
  have sd : ∀ m ∈ s, m ∣ L := fun m hm => dv m (List.mem_filter.mp hm).1
  have rd : ∀ m ∈ rest, m ∣ L := fun m hm => dv m (List.mem_filter.mp hm).1
  have good (m : Nat) (hm : m ∈ s) : eligible m ∧ smooth m :=
    ⟨(ok m (List.mem_filter.mp hm).1).1,of_decide_eq_true (List.mem_filter.mp hm).2⟩
  have mr := marginal a s cheap rest l L q pl p dq sd
    (fun m hm => noRough p hq (good m hm).2) mult rd (by
      intro m hm
      by_cases h : smooth m
      · exact .inl (List.mem_filter.mpr ⟨hm,decide_eq_true h⟩)
      by_cases u : m ∈ cheap
      · exact .inr (.inl u)
      · exact .inr (.inr (List.mem_filter.mpr ⟨hm,decide_eq_true ⟨h,u⟩⟩)))
  have low : 501700*n ≤ missed a s L := by
    have t : 88506643*L ≤ 1764000000*missed a s L :=
      RowProof.density20 s a (nd.sublist List.filter_sublist) good b sd
    omega
  have z := remaining q n (by omega) rest cheap (nd.sublist List.filter_sublist) (by
    intro m hm
    obtain ⟨ml,h⟩ := List.mem_filter.mp hm
    obtain ⟨nh,nu⟩ := of_decide_eq_true h
    exact ⟨(ok m ml).2.resolve_left nh,(ok m ml).1,nu⟩) c check
  have j := arith n (missed a s L) (wt rest (fee L)) (missed a l L) pn low mr (by
    rw [eq]; exact z)
  change L < 1000*missed a l L
  omega

theorem uniform (a : RS) (l : List Nat) (q : Nat) (hq : 7<q) (p : prime q)
    (nd : l.Nodup) (ok : ∀ m ∈ l, eligible m ∧ (smooth m ∨ layer q m)) :
    ∃ L : Nat, 0<L ∧ (∀ m ∈ l, m ∣ L) ∧ L < 1000*missed a l L := by
  obtain ⟨b,pb,dv⟩ := shared (q::l) (by
    intro m hm
    rcases List.mem_cons.mp hm with rfl|h
    · omega
    exact Nat.lt_of_lt_of_le (by decide : 0<4) (ok m h).1.1)
  have mul : b ∣ size (945*b) :=
    Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left b 945) (Nat.dvd_mul_right _ 10000000))
      (Nat.dvd_mul_left _ 5040)
  have div (m : Nat) (h : m ∈ q::l) := Nat.dvd_trans (dv m h) mul
  have d (m : Nat) (h : m ∈ l) := div m (List.mem_cons_of_mem _ h)
  exact ⟨_,by unfold size; omega,d,density a l q b hq p pb nd ok (div q (by simp)) d⟩

end EP273.Rotation
