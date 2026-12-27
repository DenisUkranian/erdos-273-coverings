import ProfileDensity
import Budget
import Reserve

namespace EP273.Distortion
set_option autoImplicit false

/-- Compare the full distortion budget directly to any bound for the initial rows. -/
theorem budgetFromRows (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t)) (n d : Nat)
    (init : n * size b ≤ d * missed (fun m => (a m % (m : Int)).toNat) l (size b)) :
    n * (size b * scale t) ≤ d * budget (size b) t := by
  have z : 0 < size b := by unfold size; exact Nat.mul_pos (by decide) (Nat.mul_pos hb (by decide))
  have r := required _ _ _ _ z dv ok (restrictNat a _ cv)
  have h := Nat.mul_le_mul_right (scale t) init
  rw [Nat.mul_assoc, Nat.mul_assoc] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left d r)

theorem uniformBudget (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t)) :
    334745 * (size b * scale t) ≤ 10000000 * budget (size b) t :=
  budgetFromRows a l b hb dv t ok cv _ _ (RowProof.universal l _ nd eligibleHead b dv)

theorem outerBudget (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t)
    (cv : coversZ a (l ++ labels t))
    (hp : Profiles.profile (fun m => (a m % (m : Int)).toNat) ∈ Profiles.outer) :
    12 * (size b * scale t) ≤ 125 * budget (size b) t :=
  budgetFromRows a l b hb dv t ok cv _ _ (RowProof.outer l _ nd eligibleHead b dv hp)

/-- Only the external loss estimate starting at 71 is needed here. -/
theorem reserve71 (a : Nat → Int) (l : List Nat) (b : Nat) (hb : 0<b)
    (nd : l.Nodup) (eligibleHead : ∀ m ∈ l, eligible m ∧ smooth m)
    (dv : ∀ m ∈ l, m ∣ size b) (t : List Step) (ok : legal (size b) t) (e : List Nat)
    (finishE : ∀ m ∈ e, m ∣ finish (size b) t)
    (cv : coversZ a (l ++ (labels t ++ e)))
    (upper : 10^14*totalLoss (fun m => (a m % (m : Int)).toNat) l (size b) t ≤
      3141300706868*(size b*scale t)) :
    206149293132*(size b*scale t) ≤ 10^14*reserve (size b) t e := by
  have lp : 0 < size b := by unfold size; exact Nat.mul_pos (by decide) (Nat.mul_pos hb (by decide))
  have h := holdBackZ a l (size b) t e lp dv ok finishE cv
  dsimp only at h
  have lower := RowProof.universal l (fun m => (a m % (m : Int)).toNat) nd eligibleHead b dv
  have bound := Nat.mul_le_mul_right (scale t) lower
  rw [Nat.mul_assoc,Nat.mul_assoc 10000000] at bound
  omega

end EP273.Distortion
