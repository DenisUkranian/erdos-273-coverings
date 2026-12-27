import Remainder
/-! A cubic loss estimate and a tail bound independent of the length
of the prime list. The later cap is 5/4. -/
namespace EP273.Cubic
open Gap Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem twice (x y : Nat) : 2*(x*y) ≤ x*x+y*y := by
  rcases Nat.le_total x y with h|h
  · have g := Nat.mul_le_mul_right (y-x) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at g
    have a := Nat.mul_le_mul_left x h
    have b := Nat.mul_le_mul_right y h
    omega
  · have g := Nat.mul_le_mul_right (x-y) h
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at g
    have a := Nat.mul_le_mul_left y h
    have b := Nat.mul_le_mul_right x h
    rw [Nat.mul_comm y x] at a b
    omega

theorem majorant (x y : Nat) : 27*(y*y)*(x-y) ≤ 4*(x*x*x) := by
  have h : 12*(x*y) ≤ 4*(x*x)+9*(y*y) := by
    apply Nat.le_trans _ (Nat.le_trans (twice (2*x) (3*y)) _)
    · change (2*2*3)*(x*y) ≤ _
      exact Nat.le_of_eq (by ac_rfl)
    · change _ ≤ (2*2)*(x*x)+(3*3)*(y*y)
      exact Nat.le_of_eq (by ac_rfl)
  have t := Nat.mul_le_mul_right (x+3*y) h
  simp only [Nat.add_mul,Nat.mul_add] at t
  have r : 12*(x*x*y)+(12*3)*(x*y*y) ≤
      4*(x*x*x)+(4*3)*(x*x*y)+(9*(x*y*y)+(9*3)*(y*y*y)) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans t (Nat.le_of_eq (by ac_rfl)))
  have a : 27*(y*y)*(x-y) = 27*(x*y*y)-27*(y*y*y) := by
    rw [Nat.mul_sub]
    congr 1 <;> ac_rfl
  rw [a]
  omega

theorem loss (u : Step) (s k : Nat) (cap : u.den≤u.num) (over : u.q-s≤k) :
    27*(((u.num-u.den)*u.q)*((u.num-u.den)*u.q))*u.cost s ≤
      4*((u.num*k)*(u.num*k)*(u.num*k))*common u.q := by
  have e : u.den*u.q-u.num*s = u.num*(u.q-s)-(u.num-u.den)*u.q := by
    rw [Nat.mul_sub,Nat.sub_mul]
    have := Nat.mul_le_mul_right u.q cap
    omega
  have t := majorant (u.num*(u.q-s)) ((u.num-u.den)*u.q)
  have y := Nat.mul_le_mul_left u.num over
  unfold Step.cost
  rw [e,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_trans t (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul (Nat.mul_le_mul y y) y)))

theorem poly (x : Nat) (hx : 2 ≤ x) :
    (x+5)*(x+5) + x*x*(x+9) ≤ x*((x+5)*(x+5)) := by
  simp only [Nat.add_mul,Nat.mul_add]
  have z : x*x+5*x+(5*x+5*5)+(x*x*x+9*(x*x)) ≤
      x*x*x+5*(x*x)+(5*(x*x)+(5*5)*x) := by omega
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))

theorem drop (x w v a : Nat) (hx : 2 ≤ x)
    (price : x*x*x*a ≤ 5*w) (step : x*v ≤ (x+9)*w) :
    (x+5)*(x+5)*(x*x)*a + 5*(x*x)*v ≤ 5*((x+5)*(x+5))*w := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left ((x+5)*(x+5)) price)
    (Nat.mul_le_mul_left (5*(x*x)) step)
  have r := Nat.mul_le_mul_right (5*w) (poly x hx)
  rw [Nat.add_mul] at r
  apply Nat.le_of_mul_le_mul_left _ (show 0<x by omega)
  rw [Nat.mul_add]
  apply Nat.le_trans _ (Nat.le_trans h (Nat.le_trans _ (Nat.le_trans r _)))
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

def good (x w : Nat) : List Entry → Prop
  | [] => True
  | e::s => x*x*x*e.fee ≤ 5*w ∧ x*e.next ≤ (x+9)*w ∧ good (x+5) e.next s

theorem telescope (x w : Nat) (s : List Entry) (hx : 2 ≤ x) (ok : good x w s) :
    x*x*bill s ≤ 5*w := by
  induction s generalizing x w with
  | nil => simp [bill]
  | cons e s ih =>
    obtain ⟨a,b,c⟩ := ok
    have h := drop x w e.next e.fee hx a b
    have z := Nat.mul_le_mul_left (x*x) (ih _ _ (by omega) c)
    apply Nat.le_of_mul_le_mul_left _ (show 0<(x+5)*(x+5) from
      Nat.mul_pos (by omega) (by omega))
    rw [bill,Nat.mul_add (x*x),Nat.mul_add ((x+5)*(x+5))]
    apply Nat.le_trans _ (Nat.le_trans h _)
    · apply Nat.add_le_add
      · exact Nat.le_of_eq (by ac_rfl)
      · exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
          (Nat.le_trans z (Nat.le_of_eq (by ac_rfl)))
    · exact Nat.le_of_eq (by ac_rfl)

theorem growth (x y v w : Nat) (hy : 64 ≤ y) (h : x ≤ y)
    (g : 4*(y*y)*y*v ≤ (4*(y*y)*y+5*(7*(y*y)+12*y+6))*w) :
    x*v ≤ (x+9)*w := by
  have k := Nat.mul_le_mul_right y hy
  have m : 5*(7*(y*y)+12*y+6) ≤ 4*(y*y)*9 := by omega
  have b : y*v ≤ (y+9)*w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<4*(y*y) from
      Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
    rw [← Nat.mul_assoc, ← Nat.mul_assoc _ (y+9), Nat.mul_add (4*(y*y))]
    exact Nat.le_trans g (Nat.mul_le_mul_right w (Nat.add_le_add_left m _))
  apply Nat.le_of_mul_le_mul_left _ (show 0<y by omega)
  apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left x b) _)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_add,Nat.mul_add y]
  rw [Nat.mul_comm x y]
  exact Nat.mul_le_mul_right w (Nat.add_le_add_left (Nat.mul_le_mul_right 9 h) _)

def trace (w : Nat) : List Nat → List Entry → Prop
  | [], [] => True
  | q::qs, e::s =>
    let y := q-1
    prime q ∧ 20000000<q ∧
    27*(y*y*y*e.fee) ≤ 125*w ∧
    4*(y*y)*y*e.next ≤ (4*(y*y)*y+5*(7*(y*y)+12*y+6))*w ∧
    trace e.next qs s
  | _, _ => False

theorem bound (seen qs : List Nat) (w : Nat) (s : List Entry)
    (nd : seen.Nodup) (prior : ∀ p ∈ seen, prime p ∧ 20000000<p)
    (ordered : ∀ p ∈ seen, ∀ q ∈ qs, p<q) (sort : qs.Pairwise (· < ·))
    (valid : trace w qs s) :
    good (20000000-30030 + 5*seen.length) w s := by
  induction qs generalizing seen w s with
  | nil =>
    cases s with
    | nil => trivial
    | cons => exact False.elim valid
  | cons q qs ih =>
    cases s with
    | nil => exact False.elim valid
    | cons e s =>
      obtain ⟨hp,large,c,g,v⟩ := valid
      have lt := fun p h => ordered p h q (by simp)
      have hx := spacing q large seen nd (fun p h => ⟨(prior p h).1,(prior p h).2,lt p h⟩)
      have hs := List.pairwise_cons.mp sort
      have hnd : (q::seen).Nodup := List.nodup_cons.mpr
        ⟨fun h => Nat.lt_irrefl q (lt _ h),nd⟩
      have r := ih (q::seen) _ _ hnd (by
        intro p h
        rcases List.mem_cons.mp h with rfl|a
        · exact ⟨hp,large⟩
        · exact prior _ a) (by
        intro p h i hi
        rcases List.mem_cons.mp h with rfl|a
        · exact hs.1 _ hi
        · exact ordered _ a _ (by simp [hi])) hs.2 v
      rw [List.length_cons,Nat.mul_add,Nat.mul_one,← Nat.add_assoc] at r
      have l := Nat.mul_le_mul_right e.fee (Nat.mul_le_mul (Nat.mul_le_mul hx hx) hx)
      exact ⟨Nat.le_trans l (by omega),growth _ (q-1) _ _ (by omega) hx g,r⟩

theorem unbounded (qs : List Nat) (w : Nat) (s : List Entry)
    (sort : qs.Pairwise (· < ·)) (valid : trace w qs s) :
    19969970*19969970*bill s ≤ 5*w := by
  have z := bound [] qs w s (by simp) (by simp) (by simp) sort valid
  exact telescope 19969970 w s (by decide) z

end EP273.Cubic
