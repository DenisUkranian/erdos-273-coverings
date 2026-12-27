import MaskCredit
import Split
import Finite
/-! Count consequences of the four joint density and fee bounds.
The estimates themselves are external. -/
namespace EP273.Finite
set_option autoImplicit false
set_option maxHeartbeats 2000000

def joint (u v : Nat) : Prop :=
  (u=96200 ∧ v≤8162508491087) ∨
  (u=97000 ∧ v≤8229039899939) ∨
  (u=98400 ∧ v≤8336129161183) ∨
  (u=100000 ∧ v≤8454954801466)

theorem surplus (u v : Nat) (bounds : joint u v) :
    v + 1457491508913 ≤ 10^8 * u := by
  unfold joint at bounds
  omega

theorem gap18219 (n u v : Nat) (bounds : joint u v)
    (pay : 10^9*u ≤ 10*v+800000000*n+183268759+33834621) :
    18219≤n := by
  have := surplus u v bounds
  omega

theorem truncated (n u v mass den short sizes huge : Nat)
    (pos : 0<den) (bounds : joint u v)
    (lower : u*den ≤ 10^6*mass) (loss : mass ≤ short+sizes+huge)
    (bill : 10^14*short ≤ (v + 80000000*n)*den)
    (h : 2^64*sizes ≤ 624138580071*den)
    (qs : List Nat) (w D : Nat) (s : List Gap.Entry) (dp : 0<D)
    (sort : qs.Pairwise (· < ·)) (valid : Gap.traceAfter (2^52) w qs s)
    (initial : w ≤ 611384528 * (den * D)) (prices : huge * D ≤ Gap.bill s) :
    18219≤n := by
  have y := beyond qs w s sort valid
  have z : 10^15 * huge * D ≤ 183268759 * den * D := by
    rw [Nat.mul_assoc,Nat.mul_assoc 183268759]
    omega
  have f := Nat.le_of_mul_le_mul_right z dp
  apply gap18219 n u v bounds
  apply Nat.le_of_mul_le_mul_right _ pos
  simp only [Nat.add_mul,Nat.mul_assoc] at bill ⊢
  omega

open Distortion in
theorem allSizes (a : Nat → Int) (head : List Nat) (L : Nat) (t : List Step)
    (u v : Nat) (bounds : joint u v) (lp : 0<L)
    (dv : ∀ m ∈ head, m ∣ L) (ok : legal L t)
    (cv : coversZ a (head ++ labels t))
    (init : u * L ≤ 10^6 * missed (fun m => (a m % (m : Int)).toNat) head L)
    (upper : 10^14 * totalLoss (fun m => (a m % (m : Int)).toNat) head L t ≤
        (v+80000000*(labels t).length)*(L*Distortion.scale t)) :
    18219 ≤ (labels t).length := by
  unfold totalLoss at upper
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)] at upper
  have j := Nat.mul_le_mul_right (Distortion.scale t) init
  rw [Nat.mul_assoc,Nat.mul_assoc (10^6)] at j
  apply gap18219 _ u v bounds
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos lp (scalePos _ _ ok))
  simp only [Nat.add_mul,Nat.mul_assoc] at upper ⊢
  omega

end EP273.Finite
