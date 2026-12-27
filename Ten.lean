import Nine
import Cubic
/-! Cubic averaging with an arbitrary common denominator, followed by
the comparison and incidence implications for the tenth prime. -/
namespace EP273.Cubic
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem tangent (x y : Nat) : 3*(y*y)*x ≤ x*x*x + 2*(y*y*y) := by
  have h := Nat.mul_le_mul_right (x+2*y) (twice x y)
  simp only [Nat.add_mul,Nat.mul_add] at h
  have g : 2*(x*x*y) + (2*2)*(x*y*y) ≤
      x*x*x + 2*(x*x*y) + (x*y*y + 2*(y*y*y)) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h (Nat.le_of_eq (by ac_rfl)))
  have k : 3*(y*y)*x = 3*(x*y*y) := by ac_rfl
  omega

/-- The missing mass D - wt s w may be put at zero. -/
theorem average (s : List Nat) (w f : Nat → Nat) (D : Nat)
    (dp : 0<D) (h : wt s w ≤ D) :
    let a := wt s (fun i => w i*f i)
    a*a*a ≤ D*D*wt s (fun i => w i*(f i*f i*f i)) := by
  let a := wt s (fun i => w i*f i)
  let v := wt s (fun i => w i*(f i*f i*f i))
  have z : a * (3*(a*a)*D) ≤ v * (D*D*D) + wt s w * (2*(a*a*a)) := by
    unfold a v
    rw [wtTimes s w,wtTimes s _ (D*D*D),wtTimes s _ (_*D),←wtPlus]
    apply wtMono
    intro i _
    have j := Nat.mul_le_mul_left (w i) (tangent (D*f i) a)
    rw [Nat.mul_add] at j
    unfold a at j
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
      (Nat.le_trans j (Nat.le_of_eq (by ac_rfl)))
  have u := Nat.le_trans z (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  have r : 3*((a*a*a)*D) ≤ (D*D*v)*D + 2*((a*a*a)*D) :=
    Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans u (Nat.le_of_eq (by ac_rfl)))
  apply Nat.le_of_mul_le_mul_right _ dp
  change (a*a*a)*D ≤ (D*D*v)*D
  omega

end EP273.Cubic

namespace EP273.Distortion
set_option autoImplicit false

/-- The two upper inputs concern the nine early primes and every later
prime respectively. This comparison assumes those numerical bounds. -/
theorem tenthGap (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step)
    (lp : 0<L) (dv : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (lower : 481*L ≤ 5000*missed (fun m => (a m % (m : Int)).toNat) l L)
    (upper : 10^15 * totalLoss (fun m => (a m % (m : Int)).toNat) l L t ≤
      (95600000000000 + 552265842105)*(L*scale t)) :
    ¬coversZ a (l ++ labels t) := by
  intro cv
  unfold totalLoss at upper
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)] at upper
  have h := Nat.mul_le_mul_right (scale t) lower
  rw [Nat.mul_assoc,Nat.mul_assoc 5000] at h
  have := Nat.mul_pos lp (scalePos _ _ ok)
  omega

end EP273.Distortion

namespace EP273.Support
open Marriage
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem fromTen (a : Nat → Int) (l : List Nat) (nd : l.Nodup) (cv : coversZ a l)
    (rank : rankAt a l 10 3600) :
    255 ≤ (l.filter (among (fun p => 7<p ∧ p≤3600))).length := by
  have h := fromRankAt a l nd cv 10 3600 43 (by decide) rank
  have d : deficitFrom 7 43 = 166 := by decide +kernel
  omega

end EP273.Support
