import Fees
import Ranks

/-! Exact consequences of a density bound and a separate upper estimate
for the unrestricted prefix and the excess in later stages. -/
namespace EP273.Distortion.Bands
set_option autoImplicit false
set_option maxHeartbeats 3000000

structure Row where
  cutoff : Nat
  early : Nat
  excess : Nat
  count : Nat
deriving DecidableEq, Repr

def rows : List Row := [
  ⟨7, 0, 85725735310020, 12843⟩,
  ⟨11, 22366802060646, 63749877071560, 12355⟩,
  ⟨13, 42735221179445, 43914480343120, 11688⟩,
  ⟨17, 56662654881863, 30691997063120, 10807⟩,
  ⟨19, 66242056560692, 22016810329160, 9677⟩,
  ⟨23, 75576653784509, 13918395762900, 8132⟩,
  ⟨29, 81151054810393, 9861610648970, 6235⟩,
  ⟨31, 85908515847562, 6842210779280, 4062⟩,
  ⟨37, 89888041646702, 4780636556950, 1665⟩]

def passed (r : Row) : Bool :=
  decide (r.early + r.excess + 800000000 * (r.count - 1) < 96000000000000)

theorem table : rows.all passed = true := by decide +kernel

/-- Comparison in units of 10^(-15). Every four extra millionths of initial
density pay for five more terms. -/
theorem convert (r : Row) (hr : r ∈ rows) (n bonus : Nat)
    (h : 96000000000000 + 800000000*bonus ≤ r.early + r.excess + 800000000*n) :
    r.count + bonus ≤ n := by
  have e := of_decide_eq_true (List.all_eq_true.mp table r hr)
  omega

noncomputable def suffixCount (t : List Step) (r : Row) :=
  ((labels t).filter (EP273.Support.among (fun p => r.cutoff < p))).length

/-- The numerical premises use the actual classes and a specified schedule. -/
theorem necessary (r : Row) (hr : r ∈ rows) (bonus : Nat)
    (a : Nat → Int) (head : List Nat) (L : Nat) (t : List Step)
    (pos : 0<L) (dv : ∀ m ∈ head, m ∣ L) (ok : legal L t)
    (cv : coversZ a (head ++ labels t))
    (init : (96000000000000 + 800000000*bonus) * L ≤
      10^15 * missed (fun m => (a m % (m : Int)).toNat) head L)
    (upper : 10^15 * totalLoss (fun m => (a m % (m : Int)).toNat) head L t ≤
      (r.early + r.excess + 800000000*suffixCount t r) * (L * scale t)) :
    r.count + bonus ≤ suffixCount t r := by
  unfold totalLoss at upper
  rw [coverLoss _ _ _ _ dv ok (restrictNat a _ cv)] at upper
  have j := Nat.mul_le_mul_right (scale t) init
  rw [Nat.mul_assoc,Nat.mul_assoc] at j
  exact convert r hr _ _ (Nat.le_of_mul_le_mul_right (Nat.le_trans j upper)
    (Nat.mul_pos pos (scalePos _ _ ok)))

end EP273.Distortion.Bands
