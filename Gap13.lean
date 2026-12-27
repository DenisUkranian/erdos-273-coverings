import Turn
import Singleton
import Forest
/-! Exact accounting and the implications of an exclusive density bound.
The external row estimates are hypotheses in applications. -/
namespace EP273.Ledger
def refined : Q := plus both (4542371586192,2^55)

theorem refinedBounds :
    check full 159184050262 refined = true ∧
    check late 40367241883 refined = true ∧
    check full 159160050262 (plus refined (6755399442,2^48)) = true ∧
    check late 40343241883 (plus refined (6755399442,2^48)) = true ∧
    same (2951848358511+17825678566+915293693+1702693803358+24173311821+
       5606196063811+266506576426+1388165055884+4542371586192+482337125552,2^55)
       (8491516426907,2^54) = true := by decide +kernel
end EP273.Ledger

namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem sizeLimit (a : RS) (m : Nat) (other : List Nat) (L : Nat)
    (ok : eligible m) (dv : m ∣ L)
    (debit : 341949738*L < 10^12*(exclusive a m other L).length) :
    m ≤ 2916 := by
  have t := EP273.Rotation.oneClass a m other L 341949738 ok dv debit
  have h : m≤2924 := by omega
  let f := fun i : Nat => if i%2=0 then 2 else if i=3 then 23 else if i=5 then 37 else 3
  have test : ∀ i : Fin 8, 1<f i.val ∧ f i.val < 100 ∧ f i.val ∣ 2917+i.val+1 := by
    unfold f
    decide +kernel
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨v,w,u⟩ := test ⟨m-2917,by omega⟩
  dsimp only at u v w
  rw [show 2917+(m-2917)=m by omega] at u
  have e := ok.2.2 _ v u
  omega

theorem exclusion (a : RS) (m n : Nat) (other : List Nat) (L h : Nat)
    (lm : 0<L) (dm : m ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : h*L < 10^12*(exclusive a m other L).length)
    (close : 10^12*(m.lcm n) ≤ h*m*(m.lcm n)+10^12*m) :
    a m%(m.gcd n) ≠ a n%(m.gcd n) := by
  intro congr
  have pm := Nat.pos_of_dvd_of_pos dm lm
  have pn := Nat.pos_of_dvd_of_pos dn lm
  obtain ⟨j,_,same⟩ := liftPhase (a m) m n (a n) pm pn congr
  let r := a m+m*j
  have left : r%m=a m%m := Nat.add_mul_mod_self_left _ _ _
  let v := m.lcm n
  have dv : v ∣ L := Nat.lcm_dvd dm dn
  have pv := Nat.pos_of_dvd_of_pos dv lm
  let B := (List.range L).filter (fun i => decide (i%v=r%v))
  have size : B.length=L/v := by
    have f : period 1 v = v := by
      have e := factorPeriod (m:=v) (L:=1) (by decide)
      simpa using e
    simpa [B,f] using liftCount 0 1 v r L (by decide) lm (by simpa) (by simp [Nat.mod_one])
  let A := exclusive a m other L
  have nd : (A++B).Nodup := by
    refine List.pairwise_append.mpr ⟨List.nodup_range.sublist List.filter_sublist,
      List.nodup_range.sublist List.filter_sublist,?_⟩
    intro x hx y hy eq
    subst y
    have t := descend (Nat.dvd_lcm_right m n) (of_decide_eq_true (List.mem_filter.mp hy).2)
    have u := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true] at u
    exact (of_decide_eq_true (List.all_eq_true.mp u.2 n mem)) (t.trans same)
  have cut := unionFee a [m] (A++B) L nd (by
    intro x hx
    apply List.mem_range.mp
    rcases List.mem_append.mp hx with q|q <;> exact (List.mem_filter.mp q).1)
    (by simpa) (by simpa) (by
    intro x hx
    refine ⟨m,by simp,?_⟩
    rcases List.mem_append.mp hx with q|q
    · have u := (List.mem_filter.mp q).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at u
      exact u.1
    · exact (descend (Nat.dvd_lcm_left m n) (of_decide_eq_true (List.mem_filter.mp q).2)).trans left)
  simp only [wt,fee,List.length_append,Nat.add_zero,size] at cut
  have h1 : h*L + 10^12*(L/v) < 10^12*(L/m) := by
    unfold A at cut
    omega
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos pm pv)
  have t : 10^12*(L/v)*(m*v)=10^12*m*L := by
    calc
      _ = 10^12*m*((L/v)*v) := by ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel dv]
  have u : 10^12*(L/m)*(m*v)=10^12*v*L := by
    calc
      _ = 10^12*v*((L/m)*m) := by ac_rfl
      _ = _ := by rw [Nat.div_mul_cancel dm]
  rw [Nat.add_mul,t,u,show h*L*(m*v)=h*m*v*L by ac_rfl] at h2
  have c : 10^12*v*L ≤ (h*m*v+10^12*m)*L := Nat.mul_le_mul_right L close
  rw [Nat.add_mul] at c
  exact Nat.not_lt_of_ge c h2

/-- The two largest candidates cannot intersect a selected divisor of 5040.
At 2916 the prohibition extends to all labels up to 347. -/
theorem forcedAvoidance (a : RS) (m n : Nat) (other : List Nat) (L : Nat)
    (lm : 0<L) (dm : m ∣ L) (dn : n ∣ L) (mem : n ∈ other)
    (debit : 341949738*L < 10^12*(exclusive a m other L).length)
    (large : m=2800 ∧ n ∣ 5040 ∨ m=2916 ∧ (n ∣ 5040 ∨ n ≤ 347)) :
    a m%(m.gcd n) ≠ a n%(m.gcd n) := by
  apply exclusion a m n other L 341949738 lm dm dn mem debit
  rcases large with ⟨rfl,d⟩|⟨rfl,d⟩
  · have hi : Nat.lcm 2800 n ≤ 25200 :=
      Nat.le_of_dvd (by decide) (Nat.lcm_dvd (by decide)
        (Nat.dvd_trans d (by decide : 5040 ∣ 25200)))
    omega
  rcases d with d|d
  · have hi : Nat.lcm 2916 n ≤ 408240 :=
      Nat.le_of_dvd (by decide) (Nat.lcm_dvd (by decide)
        (Nat.dvd_trans d (by decide : 5040 ∣ 408240)))
    omega
  have pn := Nat.pos_of_dvd_of_pos dn lm
  have hi : Nat.lcm 2916 n ≤ 2916*n :=
    Nat.le_of_dvd (by omega) (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
  omega

end EP273.Rotation
