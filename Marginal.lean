import Rotation
/-! A uniform charge of one q-th of the initial holes for each
selected multiple of q. The other moduli pay their reciprocal fees. -/
namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

def hitFee (a : RS) (A : List Nat) (m : Nat) :=
  (A.filter fun x => decide (x%m=a m%m)).length

theorem hitTotal (a : RS) (A l : List Nat) :
    wt A (fun x => wt l (fun m => if x%m=a m%m then 1 else 0)) = wt l (hitFee a A) := by
  rw [wtSwap A l (fun x m => if x%m=a m%m then 1 else 0)]
  apply congrArg (wt l)
  funext m
  have z := wtIndicator A (fun x => decide (x%m=a m%m)) (fun _ => 1)
  rw [sumConstant _ 1 (fun _ _ => rfl),Nat.mul_one] at z
  simpa only [decide_eq_true_eq,hitFee] using z

theorem missing (a : RS) (s cheap rest l : List Nat) (L : Nat)
    (all : ∀ m ∈ l, m ∈ s ∨ m ∈ cheap ∨ m ∈ rest) :
    missed a s L ≤ missed a l L + (wt cheap (hitFee a (roots a s L)) +
      wt rest (hitFee a (roots a s L))) := by
  let A := roots a s L
  let w := fun x => if away a l x then 1 else 0
  let p := fun x m : Nat => if x%m=a m%m then 1 else 0
  have v : wt A (fun _ => 1) ≤ wt A (fun x => w x + wt (cheap ++ rest) (p x)) := by
    apply wtMono
    intro x hx
    by_cases h : away a l x = true
    · simp [w,h]
    · have z : ∃ m ∈ l, x%m=a m%m := by
        apply Classical.byContradiction
        intro no
        exact h (List.all_eq_true.mpr fun m hm => decide_eq_true fun e => no ⟨m,hm,e⟩)
      obtain ⟨m,hm,e⟩ := z
      rcases all m hm with g|g
      · exact ((of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hx).2 m g)) e).elim
      have u := wtSingle (cheap ++ rest) (p x) m (List.mem_append.mpr g)
      rw [show p x m = 1 from if_pos e] at u
      exact Nat.le_trans u (Nat.le_add_left _ _)
  have y : wt A w ≤ missed a l L := by
    have b := wtSub w A (List.range L) (List.nodup_range.sublist List.filter_sublist)
      (fun _ hx => (List.mem_filter.mp hx).1)
    unfold w at b
    rw [wtIndicator (List.range L) (away a l) (fun _ => 1),sumConstant _ 1 (fun _ _ => rfl),
      Nat.mul_one] at b
    exact b
  unfold p at v
  rw [sumConstant _ 1 (fun _ _ => rfl),Nat.mul_one,wtPlus,hitTotal,wtApp] at v
  exact Nat.le_trans v (Nat.add_le_add_right y _)

theorem marginal (a : RS) (s cheap rest l : List Nat) (L q : Nat)
    (lp : 0<L) (hp : prime q) (d : q ∣ L) (dv : ∀ m ∈ s, m ∣ L)
    (av : ∀ m ∈ s, ¬q ∣ m) (mult : ∀ m ∈ cheap, q ∣ m)
    (rd : ∀ m ∈ rest, m ∣ L)
    (all : ∀ m ∈ l, m ∈ s ∨ m ∈ cheap ∨ m ∈ rest) :
    q * missed a s L ≤ cheap.length * missed a s L + q * (missed a l L + wt rest (fee L)) := by
  let A := roots a s L
  have sub : A.Sublist (List.range L) := List.filter_sublist
  have h : wt rest (hitFee a A) ≤ wt rest (fee L) := by
    apply wtMono
    intro m hm
    let B := A.filter fun x => decide (x%m=a m%m)
    have t : B.Sublist (List.range L) := List.filter_sublist.trans sub
    have pos := Nat.pos_of_dvd_of_pos (rd _ hm) lp
    have e := unionFee a [m] B L (List.nodup_range.sublist t)
      (fun _ hx => List.mem_range.mp (t.subset hx)) (by simpa) (by simpa using rd m hm)
      (fun x hx => ⟨m,by simp,of_decide_eq_true (List.mem_filter.mp hx).2⟩)
    simpa [wt,B,hitFee] using e
  have b : wt cheap (hitFee a A) * q ≤ cheap.length * missed a s L := by
    rw [wtTimes,←sumConstant (s:=cheap) (fun _ => missed a s L) _ (fun _ _ => rfl)]
    apply wtMono
    intro m hm
    refine Nat.le_trans (Nat.mul_le_mul_right q ?_) (sliceBound a s q L (a m%q) lp hp d dv av)
    apply lenSub _ _ ((List.nodup_range.sublist sub).sublist List.filter_sublist)
    intro x hx
    obtain ⟨mem,eq⟩ := List.mem_filter.mp hx
    have z := congrArg (fun n => n%q) (of_decide_eq_true eq)
    dsimp only at z
    rw [Nat.mod_mod_of_dvd _ (mult m hm),Nat.mod_mod_of_dvd _ (mult m hm)] at z
    exact List.mem_filter.mpr ⟨mem,decide_eq_true z⟩
  have z := Nat.mul_le_mul_left q (missing a s cheap rest l L all)
  have v := Nat.mul_le_mul_left q h
  rw [Nat.mul_comm _ q] at b
  simp only [A,Nat.mul_add] at z b v ⊢
  omega

end EP273.Rotation
