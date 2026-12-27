import ProfilePrices

/-! Four forced intersections. Counts are per period of 5040. -/
namespace EP273.RowProof
set_option maxHeartbeats 7000000
set_option autoImplicit false

theorem save40via12 (a : RS) (h : Nat) (opp : a 6%2 ≠ a 4%2)
    (side : a 6%2 ≠ a 12%2) (diff : a 4%4 ≠ a 12%4) :
    (used a h 40).length + 42*h ≤ fee (5040*h) 40 := by
  let r := a 40%40
  by_cases e : r%2 = a 6%2
  · have v := save a h 40 6 2 3 42 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (e)
    omega
  by_cases f : r%4=a 4%4
  · have v := save a h 40 4 4 1 126 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (f)
    omega
  have v := save a h 40 12 4 3 42 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (opposite _ _ _ _ opp side (Ne.symm e) diff f)
  omega

theorem save112via12 (a : RS) (h : Nat) (opp : a 6%2 ≠ a 4%2)
    (side : a 6%2 ≠ a 12%2) (diff : a 4%4 ≠ a 12%4) :
    (used a h 112).length + 15*h ≤ fee (5040*h) 112 := by
  let r := a 112%112
  by_cases e : r%2 = a 6%2
  · have v := save a h 112 6 2 3 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (e)
    omega
  by_cases f : r%4=a 4%4
  · have v := save a h 112 4 4 1 45 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (f)
    omega
  have v := save a h 112 12 4 3 15 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (opposite _ _ _ _ opp side (Ne.symm e) diff f)
  omega

theorem save28via16 (a : RS) (h : Nat) (opp : a 6%2 ≠ a 4%2)
    (side : a 6%2 ≠ a 16%2) (diff : a 4%4 ≠ a 16%4) :
    (used a h 28).length + 45*h ≤ fee (5040*h) 28 := by
  let r := a 28%28
  by_cases e : r%2 = a 6%2
  · have v := save a h 28 6 2 3 60 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (e)
    omega
  by_cases f : r%4=a 4%4
  · have v := save a h 28 4 4 1 180 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (f)
    omega
  have v := save a h 28 16 4 4 45 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (opposite _ _ _ _ opp side (Ne.symm e) diff f)
  omega

theorem save112via10 (a : RS) (h : Nat)
    (side : a 6%2 ≠ a 10%2) :
    (used a h 112).length + 9*h ≤ fee (5040*h) 112 := by
  let r := a 112%112
  by_cases e : r%2 = a 6%2
  · have v := save a h 112 6 2 3 15 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (e)
    omega
  have v := save a h 112 10 2 5 9 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by omega)
  omega


def special := [28,40,70,112]

def rebate (a b c d : Bool) : Nat :=
  if a then 0 else if !d then 141 else if c then 24 else if b then 69 else 78

def credit (a : RS) := rebate (flag (a 6) (a 4) 2) (flag (a 6) (a 10) 2)
    (flag (a 6) (a 16) 2) (flag (a 6) (a 12) 2)

theorem guarantee (a : RS) : 1638 ≤ award (price a) + credit a := by
  have t : ∀ A B C D E : Bool, 1638 ≤ award (rates A B C D E) + rebate A B C D :=
    by decide +kernel
  apply t

theorem four (a : RS) (h : Nat) (p : a 4%4 ≠ a 12%4) (q : a 4%4 ≠ a 16%4) :
    credit a * h + wt special (fun m => (used a h m).length) ≤ wt special (fee (5040*h)) := by
  have b28 := basicCharge a h 28 (by decide) (by decide)
  have b40 := basicCharge a h 40 (by decide) (by decide)
  have b70 := basicCharge a h 70 (by decide) (by decide)
  have b112 := basicCharge a h 112 (by decide) (by decide)
  simp only [special,wt,credit,rebate,flag,decide_eq_true_eq]
  by_cases A : a 6%2 = a 4%2
  · simp only [if_pos A]
    omega
  have s70 := save70 a h A
  by_cases D : a 6%2 = a 12%2
  · simp only [if_neg A,decide_eq_true D,decide_true,Bool.not_true, Bool.false_eq_true,if_false]
    by_cases C : a 6%2 = a 16%2
    · simp only [if_pos C]
      omega
    have s28 := save28via16 a h A C q
    by_cases B : a 6%2 = a 10%2
    · simp only [if_neg C,if_pos B]
      omega
    have s112 := save112via10 a h B
    simp only [if_neg C,if_neg B]
    omega
  have s28 := save28 a h A D p
  have s40 := save40via12 a h A D p
  have s112 := save112via12 a h A D p
  simp only [if_neg A,decide_eq_false D,Bool.not_false,if_true]
  omega

end EP273.RowProof
