import PairPlan
/-! Removing the occupied residues of two sets of labels.
Coincidences of residues are allowed. -/
namespace EP273.Rotation
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 4000000

def banned (a : RS) (q : Nat) (l : List Nat) (x : Nat) :=
  decide (x ∈ l.map fun m => a m%q)
def used (a : RS) (q : Nat) (l : List Nat) :=
  ((List.range q).filter (banned a q l)).length
def retain (a : RS) (q : Nat) (l : List Nat) : Rule := ⟨q,fun x => !(banned a q l x)⟩

theorem usedBound (a : RS) (q : Nat) (l : List Nat) : used a q l ≤ l.length := by
  have h := lenSub ((List.range q).filter (banned a q l)) (l.map fun m => a m%q)
    (List.nodup_range.sublist List.filter_sublist)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  rwa [List.length_map] at h

theorem kept (a : RS) (q : Nat) (l : List Nat) :
    width (retain a q l) = q-used a q l := by
  have h := cutSum (List.range q) (banned a q l)
  rw [List.length_range] at h
  unfold width retain used
  dsimp only
  omega

theorem ruledOut (a : RS) (q : Nat) (l : List Nat) (x m : Nat) (d : q ∣ m)
    (h : m ∈ l) (hit : x%m=a m%m) (g : (retain a q l).allow (x%q) = true) : False := by
  have e := congrArg (fun n => n%q) hit
  simp only [Nat.mod_mod_of_dvd _ d] at e
  have b : banned a q l (x%q) = true :=
    decide_eq_true (List.mem_map.mpr ⟨m,h,e.symm⟩)
  simp [retain,b] at g

theorem largeEntry (q r i j m k : Nat) (mp : 0<m)
    (h : k < charge q r i j m) (hk : 0<k) : m ≤ 1000000*(q*r)/k := by
  let b := (if q ∣ m then q else q-i)*(if r ∣ m then r else r-j)
  have g : b ≤ q*r := Nat.mul_le_mul (by split <;> omega) (by split <;> omega)
  have w : (k+1)*m ≤ 1000000*b+(m-1) := (Nat.le_div_iff_mul_le mp).mp h
  apply (Nat.le_div_iff_mul_le hk).mpr
  have z := Nat.mul_le_mul_left 1000000 g
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm k] at w
  omega

theorem boundCost (a : RS) (q r : Nat) (c : Plan) (u v w : List Nat)
    (nd : w.Nodup) (valid : good q r c)
    (left : u.length ≤ c.left.length) (right : v.length ≤ c.right.length)
    (count : w.length+u.length+v.length ≤ 30)
    (rest : ∀ m ∈ w, eligible m ∧ supported q r m ∧ (q ∣ m ∨ r ∣ m) ∧ m ∉ c.left ∧ m ∉ c.right) :
    wt w (cost [retain a q u,retain a r v] 1000000) <
      50170*widthAll [retain a q u,retain a r v] := by
  let i := used a q u
  let j := used a r v
  have ui : i ≤ u.length := usedBound a q u
  have vj : j ≤ v.length := usedBound a r v
  obtain ⟨k,_,_,pool,final⟩ := valid
  have small (m : Nat) (hm : m ∈ w) (hi : c.fee < charge q r i j m) : m ∈ c.pool := by
    obtain ⟨e,p,d,x,y⟩ := rest m hm
    exact pool m e p d x y (largeEntry _ _ _ _ _ _ (Nat.lt_of_lt_of_le (by decide) e.1) hi k)
  have h := pay w c.pool (charge q r i j) c.fee nd small
  have f := final i j (by omega) (by omega)
  have le := Nat.mul_le_mul_right c.fee (show w.length ≤ 30-i-j by omega)
  have e : cost [retain a q u,retain a r v] 1000000 = charge q r i j := by
    funext m
    change (1000000*(factorAt (retain a q u) m * (factorAt (retain a r v) m * 1))+(m-1))/m = _
    rw [Nat.mul_one,factorAt,factorAt,kept,kept]
    rfl
  have eq : widthAll [retain a q u,retain a r v] = (q-i)*(r-j) := by
    change width (retain a q u) * (width (retain a r v) * 1) = _
    rw [Nat.mul_one,kept,kept]
  rw [e,eq]
  exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.add_le_add_right le _)) f

end EP273.Rotation
