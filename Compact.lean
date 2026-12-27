import Cubic
import Finite

/-! Splitting the initial period and applying a cubic trace to the
unbounded part of the price. The three numerical estimates must be supplied. -/
namespace EP273.Compact
open Distortion
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Rate where
  bits : Nat
  cutoff : Nat
  wide : Nat
  before : Nat
  after : Nat
  deriving DecidableEq, Repr

def Rate.limit (r : Rate) := r.wide + (r.before + r.after)
abbrev units : Nat := 10^15

/-- The entries are charges scaled by the initial period, schedule scale,
the unit and a further positive common denominator D. -/
theorem test (r : Rate) (a : Nat → Int) (small wide : List Nat)
    (L : Nat) (t : List Step)
    (pos : ∀ m ∈ wide, 0<m) (dv : ∀ m ∈ small ++ wide, m ∣ L)
    (ok : legal L t) (cv : coversZ a ((small ++ wide) ++ labels t))
    (sizes : units * wt wide (fee L) ≤ r.wide * L)
    (qs : List Nat) (w D : Nat) (s : List Gap.Entry) (dp : 0<D)
    (sort : qs.Pairwise (· < ·)) (valid : Cubic.trace w qs s)
    (initial : 5*w ≤ 19969970*19969970*(r.after*(L*(Distortion.scale t*D))))
    (prices : units * (totalLoss (fun m => (a m % (m : Int)).toNat) (small ++ wide) L t * D)
      ≤ r.before*(L*(Distortion.scale t*D)) + Gap.bill s) :
    units * missed (fun m => (a m % (m : Int)).toNat) small L ≤ r.limit * L := by
  let a' := fun m => (a m % (m : Int)).toNat
  have h := Finite.split a' small wide L pos (fun m hm => dv m (List.mem_append_right _ hm))
  have z := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Cubic.unbounded qs w s sort valid) initial) (by decide)
  unfold totalLoss at prices
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)] at prices
  have j := Nat.le_trans prices (Nat.add_le_add_left z _)
  have g : units * missed a' (small ++ wide) L ≤ (r.before+r.after)*L := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (scalePos _ _ ok) dp)
    rw [Nat.mul_assoc units,Nat.mul_assoc (r.before+r.after),Nat.add_mul,
      ← Nat.mul_assoc (missed a' (small ++ wide) L)]
    exact j
  apply Nat.le_trans (Nat.mul_le_mul_left units h)
  unfold Rate.limit
  rw [Nat.mul_add,Nat.add_mul,Nat.add_comm (r.wide*L)]
  exact Nat.add_le_add g sizes

/-- If a piece of the family covers all but a small fraction, it must
also cover a specified fraction of the holes of the 7-smooth family. -/
theorem holes (r : Rate) (a : RS) (small smooth : List Nat) (L h : Nat)
    (price : units*missed a small L ≤ r.limit*L)
    (lower : 481*L ≤ 5000*missed a smooth L)
    (rate : 5000*(1000*r.limit) ≤ h*(481*units)) :
    1000*missed a (small ++ smooth) L ≤ h*missed a smooth L := by
  have incl : missed a (small ++ smooth) L ≤ missed a small L := by
    apply lenSub _ _ (List.nodup_range.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,k⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨m,List.all_eq_true.mpr fun j hj =>
      List.all_eq_true.mp k j (List.mem_append_left _ hj)⟩
  have t := Nat.le_trans (Nat.mul_le_mul_left units incl) price
  have b := Nat.mul_le_mul_left (5000*1000) t
  have c := Nat.mul_le_mul_right L rate
  have d := Nat.mul_le_mul_left (h*units) lower
  apply Nat.le_of_mul_le_mul_left _ (show 0<5000*units by decide)
  apply Nat.le_trans _ (Nat.le_trans b (Nat.le_trans _ (Nat.le_trans c (Nat.le_trans _ (Nat.le_trans d _)))))
  all_goals exact Nat.le_of_eq (by ac_rfl)

/-- Numerical rows from Compact.cpp. The final two columns are the
upper bound on all missed points and the upper bound in parts per
thousand of the 7-smooth holes. -/
def rates : List (Rate × Nat × Nat) := [
  (⟨23, 173, 32705564675827, 58521159801639, 114057776912⟩, 91340782254378, 950),
  (⟨24, 173, 24510342004334, 58521159801639, 114057776912⟩, 83145559582885, 865),
  (⟨28, 257, 13474064514599, 44553717901553, 97241997209⟩, 58125024413361, 605),
  (⟨30, 509, 20138103752270, 25826642466726, 74978678262⟩, 46039724897258, 479),
  (⟨32, 509, 12055740667917, 25826642466726, 74978678262⟩, 37957361812905, 395),
  (⟨40, 1999, 10373803975349, 6972584899073, 48053777519⟩, 17394442651941, 181),
  (⟨48, 4999, 5870866326937, 2545758021610, 36956188914⟩, 8453580537461, 88),
  (⟨56, 4999, 1072034094027, 2545758021610, 36956188914⟩, 3654748304551, 38),
  (⟨64, 11657, 691274970522, 1188299527642, 26628154202⟩, 1906202652366, 20),
  (⟨72, 19997, 309732116510, 763130962725, 21888718226⟩, 1094751797461, 12),
  (⟨80, 65521, 376271916745, 245016236462, 14745351519⟩, 636033504726, 7),
  (⟨96, 65521, 19759077005, 245016236462, 14745351519⟩, 279520664986, 3)]

theorem comparison : rates.all (fun (r, u, h) =>
    decide (r.limit = u ∧ 5000*(1000*u) ≤ h*(481*units))) = true := by
  decide +kernel

theorem table (r : Rate) (u h : Nat) (mem : (r,u,h) ∈ rates)
    (a : RS) (small smooth : List Nat) (L : Nat)
    (price : units*missed a small L ≤ r.limit*L)
    (lower : 481*L ≤ 5000*missed a smooth L) :
    units*missed a small L ≤ u*L ∧ 1000*missed a (small ++ smooth) L ≤ h*missed a smooth L := by
  have z : r.limit = u ∧ 5000*(1000*u) ≤ h*(481*units) :=
    of_decide_eq_true (List.all_eq_true.mp comparison (r,u,h) mem)
  rw [← z.1]
  exact ⟨price,holes r a small smooth L h price lower (by rw [z.1]; exact z.2)⟩

end EP273.Compact
