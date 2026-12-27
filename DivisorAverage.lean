import Reserve

/-! Averaging over the divisors of the rough part of a random integer. -/
namespace EP273.Distortion.DivisorAverage
set_option autoImplicit false

/-- The positive part of a weighted mean. Missing mass can be put at zero. -/
theorem average (s : List Nat) (w f : Nat → Nat) (t D : Nat) (h : wt s w ≤ D) :
    wt s (fun i => w i * f i) - D*t ≤ wt s (fun i => w i * (f i - t)) := by
  have a : wt s (fun i => w i*f i) ≤ wt s (fun i => w i*(f i-t)) + wt s w*t := by
    rw [wtTimes,←wtPlus]
    apply wtMono
    intro i _
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have b := Nat.mul_le_mul_right t h
  omega

/-- Sum over k divisors with the same exponent weights at each one. -/
theorem divisors (ds js : List Nat) (w : Nat → Nat) (N : Nat → Nat → Nat)
    (t D : Nat) (h : wt js w ≤ D) :
    ds.length * (wt ds (fun d => wt js (fun j => w j * N d j)) - D*t) ≤
      wt ds (fun d => wt js (fun j => w j * (ds.length * N d j - t))) := by
  let z := fun d => wt js (fun j => w j * N d j)
  let k := ds.length
  have a : wt ds (fun d => z d * k) = wt ds z * k := (wtTimes _ _ _).symm
  have b : wt ds (fun d => z d * k) ≤
      wt ds (fun d => wt js (fun j => w j * (k * N d j - t))) + ds.length * (D*t) := by
    rw [←sumConstant (s:=ds) (fun _ => D*t) _ (by simp),←wtPlus]
    apply wtMono
    intro d _
    have r := average js w (fun j => k * N d j) t D h
    dsimp only [z]
    rw [wtTimes]
    simp only [Nat.mul_assoc, Nat.mul_comm (N d _) k]
    exact Nat.sub_le_iff_le_add.mp r
  rw [a, Nat.mul_comm (wt ds z)] at b
  rw [Nat.mul_sub]
  exact Nat.sub_le_iff_le_add.mpr b

/-- Contribution required of moduli containing 11, 13 or 17 after the other
classes are processed. The two numerical estimates are explicit premises. -/
theorem firstReserve (a : Nat → Int) (l : List Nat) (L : Nat) (t : List Step) (e : List Nat)
    (lp : 0<L) (start : ∀ m ∈ l, m ∣ L) (ok : legal L t)
    (dv : ∀ m ∈ e, m ∣ finish L t) (cv : coversZ a (l ++ (labels t ++ e)))
    (lower : 12*L ≤ 125*missed (fun m => (a m % (m : Int)).toNat) l L)
    (upper : 10^15*totalLoss (fun m => (a m % (m : Int)).toNat) l L t ≤
      87943294453860*(L*scale t)) :
    8056705546140*(L*scale t) ≤ 10^15*reserve L t e := by
  have h := holdBackZ a l L t e lp start ok dv cv
  dsimp only at h
  have b := Nat.mul_le_mul_right (scale t) lower
  rw [Nat.mul_assoc,Nat.mul_assoc 125] at b
  omega

end EP273.Distortion.DivisorAverage
