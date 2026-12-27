import Weighted
import Cover20
import Shift
/-! Rotating all the smooth holes by a common multiple of the smooth moduli
gives a uniform marginal on every extra prime. -/
namespace EP273.Rotation
open Distortion Marriage
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem noSmall {q : Nat} (_hp : prime q) {m : Nat} (p : 0<m) (h : m<q) :
    ¬q ∣ m := fun d => Nat.not_le_of_lt h (Nat.le_of_dvd p d)

theorem avoidMul {q a b : Nat} (hp : prime q) (u : ¬q ∣ a) (v : ¬q ∣ b) :
    ¬q ∣ a*b := fun d => v (cancelPrime hp u d)

theorem avoidPow {q a : Nat} (hp : prime q) (u : ¬q ∣ a) (i : Nat) :
    ¬q ∣ a^i := by
  induction i with
  | zero => simpa using noSmall hp (by decide : 0<1) (show 1<q from hp.1)
  | succ i ih => rw [Nat.pow_succ]; exact avoidMul hp ih u

theorem noRough {q m : Nat} (hp : prime q) (h : 7<q) (sm : smooth m) : ¬q ∣ m := by
  obtain ⟨a,b,c,d,rfl⟩ := sm
  unfold form
  exact avoidMul hp (avoidPow hp (noSmall hp (by decide) (by omega)) a)
    (avoidMul hp (avoidPow hp (noSmall hp (by decide) (by omega)) b)
      (avoidMul hp (avoidPow hp (noSmall hp (by decide) (by omega)) c)
        (avoidMul hp (avoidPow hp (noSmall hp (by decide) (by omega)) d)
          (noSmall hp (by decide) (by omega)))))

theorem indexLe {q b i j : Nat} (hp : prime q) (hb : ¬q ∣ b) (hi : i<q)
    (x : Nat) (eq : (x+b*i)%q=(x+b*j)%q) : i ≤ j := by
  have d : q ∣ (x+b*i)-(x+b*j) := by
    conv => rhs; lhs; rw [←Nat.mod_add_div (x+b*i) q]
    conv => rhs; rhs; rw [←Nat.mod_add_div (x+b*j) q]
    rw [eq,Nat.add_sub_add_left]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  rw [Nat.add_sub_add_left,←Nat.mul_sub] at d
  by_cases g : i ≤ j
  · exact g
  have := Nat.le_of_dvd (by omega : 0<i-j) (cancelPrime hp hb d)
  omega

theorem cancelShift {L x y k : Nat} (hx : x<L) (hy : y<L)
    (e : (x+k)%L=(y+k)%L) : x=y := by
  have a := Nat.mod_add_div (x+k) L
  have b := Nat.mod_add_div (y+k) L
  rw [e] at a
  by_cases z : (x+k)/L=(y+k)/L
  · rw [z] at a
    omega
  rcases Nat.lt_or_gt_of_ne z with h|h
  · have t := Nat.mul_le_mul_left L h
    rw [Nat.mul_succ] at t
    omega
  · have t := Nat.mul_le_mul_left L h
    rw [Nat.mul_succ] at t
    omega

theorem sliceBound (a : RS) (s : List Nat) (q L r : Nat)
    (lp : 0<L) (hp : prime q) (d : q ∣ L)
    (dv : ∀ m ∈ s, m ∣ L) (av : ∀ m ∈ s, ¬q ∣ m) :
    ((roots a s L).filter (fun x => decide (x%q=r))).length * q ≤ missed a s L := by
  obtain ⟨b,hb,db⟩ := multiple hp s av
  let v := (roots a s L).filter (fun x => decide (x%q=r))
  let l := box v (List.range q)
  let f : Nat × Nat → Nat := fun p => (p.1+b*p.2)%L
  have tag (x i : Nat) (h : x ∈ v) : f (x,i)%q=(r+b*i)%q := by
    have u : x%q=r := of_decide_eq_true (List.mem_filter.mp h).2
    simp only [f,Nat.mod_mod_of_dvd _ d]
    rw [←u]
    conv => lhs; rw [Nat.add_mod]
    conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
  have inj : ∀ p ∈ l, ∀ z ∈ l, f p=f z → p=z := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
    obtain ⟨vx,hi⟩ := inBox.mp hx
    obtain ⟨vy,hj⟩ := inBox.mp hy
    have h := congrArg (fun n => n%q) eq
    dsimp only at h
    rw [tag x i vx,tag y j vy] at h
    have e := Nat.le_antisymm (indexLe hp hb (List.mem_range.mp hi) _ h)
      (indexLe hp hb (List.mem_range.mp hj) _ h.symm)
    subst j
    have sm (t : Nat) (ht : t ∈ v) := List.mem_range.mp
      (List.mem_filter.mp (List.mem_filter.mp ht).1).1
    exact Prod.ext (cancelShift (k:=b*i) (sm _ vx) (sm _ vy) eq) rfl
  have sub : ∀ x ∈ l.map f, x ∈ roots a s L := by
    intro z hz
    obtain ⟨⟨x,i⟩,h,rfl⟩ := List.mem_map.mp hz
    have u := (List.mem_filter.mp (List.mem_filter.mp (inBox.mp h).1).1).2
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ lp),List.all_eq_true.mpr ?_⟩
    intro m hm
    simp only [f,Nat.mod_mod_of_dvd _ (dv m hm),stay (db m hm)]
    exact List.all_eq_true.mp u m hm
  have nd : v.Nodup := (List.nodup_range.sublist List.filter_sublist).sublist List.filter_sublist
  have le := lenSub _ _ (ndMap f (ndBox nd List.nodup_range) inj) sub
  rw [List.length_map,lenBox,List.length_range] at le
  exact le

end EP273.Rotation
